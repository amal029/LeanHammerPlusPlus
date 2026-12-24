"""Set up the pinned local selector used by upstream LeanHammer."""

import hashlib
import json
import platform
import shutil
import socket
import subprocess
import time
import urllib.request
from contextlib import contextmanager
from pathlib import Path

MODEL = "premise-selector-v4.35.0.gguf"
ARCHIVES = {
    "macos-arm64": "bea366c1d886eb7f12457d5174378ce390d01e732f687be7641292061a545179",
    "macos-x64": "68c6d85a39aaac249ed453d1a26c9744f6c532d1055a910b2390636b49756b2c",
    "ubuntu-vulkan-arm64": "9711e9cda11ff152f9ae958c16a2a475a9b80201e44683ea4aabefca23ea8257",
    "ubuntu-vulkan-x64": "a0236456adf0b13a7ed6f9ef1a074b27b58edceef5c37bd70b35224566a39986",
}


def download(cache, url, digest):
    file = cache / url.split("/")[-1]
    if not file.exists():
        tmp = file.with_suffix(".partial")
        subprocess.run(["curl", "-fL", "--retry", "3", "-o", tmp, url], check=True)
        if hashlib.sha256(tmp.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch for {url}")
        tmp.replace(file)
    elif hashlib.sha256(file.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Checksum mismatch for {file}")
    return file


def health():
    with urllib.request.urlopen("http://127.0.0.1:8766/health", timeout=5) as ans:
        if json.load(ans)["status"] != "ok":
            raise RuntimeError("Premise selector unavailable")


@contextmanager
def server(cache):
    # Use our own copy of the index. The selector updates it during warm-up.
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 8766))
    cache.mkdir(parents=True, exist_ok=True)
    arch = "arm64" if platform.machine() in ("aarch64", "arm64") else "x64"
    system = {"Darwin": "macos", "Linux": "ubuntu-vulkan"}[platform.system()]
    key = f"{system}-{arch}"
    archive = download(
        cache,
        f"https://github.com/FrederickPu/llama.cpp/releases/download/premise-v14/llama-premise-v14-bin-{key}.tar.gz",
        ARCHIVES[key],
    )
    weights = download(
        cache,
        f"https://huggingface.co/chasenorman/premise-selector-v4.35.0/resolve/main/{MODEL}",
        "3a3c8369a9353d78cce84c0eb2f9b47bc57160a6164665a17c81734b56eca31a",
    )
    seed = download(
        cache,
        "https://github.com/chasenorman/PremiseSelection/releases/download/v4.36.0/lean.db",
        "7606040e4bbc0d507d662671d6656c924e2ef311191bb3ad60ef6d2ebeae0af9",
    )
    lib = Path.cwd() / ".lake/build/lib"
    folder = lib / "llama.cpp"
    folder.mkdir(parents=True)
    subprocess.run(
        ["tar", "-xf", archive, "-C", folder, "--strip-components=1"], check=True
    )
    (lib / MODEL).symlink_to(weights)
    shutil.copyfile(seed, lib / "premise.db")
    args = [
        folder / "llama-server",
        "--premise",
        "-m",
        lib / MODEL,
        "--host",
        "127.0.0.1",
        "--port",
        "8766",
        "--pooling",
        "mean",
        "--ctx-size",
        "512",
        "--index-db",
        lib / "premise.db",
        "-t",
        "2",
        "--n-gpu-layers",
        "0",
    ]
    with open("selector.log", "wb") as out:
        process = subprocess.Popen(
            args, cwd=folder, stdout=out, stderr=subprocess.STDOUT
        )
        try:
            for _ in range(120):
                if process.poll() is not None:
                    raise RuntimeError(
                        "Selector exited during startup. Inspect selector.log"
                    )
                try:
                    health()
                    break
                except (OSError, RuntimeError):
                    time.sleep(1)
            else:
                raise TimeoutError("Selector startup timed out")
            yield
        finally:
            process.terminate()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()
