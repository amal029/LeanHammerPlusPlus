#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
lake test
# Regression for nested tactic tasks with a single elaboration worker.
lake env lean -j1 Tests/Session.lean
# Reconstruct and check the entire imported environment.
lake env leanchecker --fresh -v Tests
