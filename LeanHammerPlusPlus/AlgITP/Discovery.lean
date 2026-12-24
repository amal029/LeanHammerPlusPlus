import LeanHammerPlusPlus.AlgITP.Tower
import LeanHammerPlusPlus.AlgITP.Equality
import LeanHammerPlusPlus.Unified

/- cvc5 is an untrusted proposal service. Only strings from a finite, locally
   constructed grammar can be mapped back to typed Lean expressions. -/
open Lean Meta
namespace LeanHammerPlusPlus.AlgITP.Discovery

/-- Plugin joins use the original typed slots. A request is not a law. -/
def rules : List Tower.Plugin := [
  ⟨⟨`abductFusion,[0,1,2,3]⟩, [⟨`fusion,[0,1,2]⟩,⟨`combines,[0,3]⟩,
      ⟨`binary,[3,4]⟩,⟨`fold,[1,4,5]⟩], [`abduct]⟩,
  ⟨⟨`stateDelta,[0,1,2,3,4,5]⟩, [⟨`state,[3,8]⟩,⟨`fold,[3,6,8]⟩,⟨`fold,[0,6,7]⟩,
      ⟨`feeds,[0,1]⟩,⟨`fold,[1,7,4]⟩,⟨`feeds,[0,2]⟩,⟨`fold,[2,7,7]⟩,
      ⟨`combines,[1,5]⟩,⟨`binary,[5,4]⟩], []⟩,
  ⟨⟨`synthFold,[0,1,2,3,4,5]⟩,[⟨`stateDelta,[0,1,2,3,4,5]⟩,
      ⟨`commutative_monoid,[5,6]⟩], [`sygus]⟩]

def active (service : String) : IO Bool := do
  if (← IO.getEnv "HAMMERPP_CVC5").isNone then return false
  let mode := (← IO.getEnv "HAMMERPP_DISCOVERY").getD "both"
  return mode == "both" || mode == service

def log (service state : String) (fields : List (String × Json)) : MetaM Unit := do
  logSearchEvent <| Json.mkObj [("phase",toJson ("solver." ++ service)), ("status",toJson state),
    ("gap",toJson ""),("detail",toJson (Json.mkObj fields).compress),("ms",toJson (← IO.monoMsNow))]

def requests (facts : Tower.Profile) (kind : Name) (service : String) : MetaM Tower.Profile := do
  unless ← active service do return #[]
  let xs := (Tower.close facts rules).filter (·.kind == kind)
  log service "eligible" [("kind",toJson kind.toString),("requests",← Tower.describe xs)]
  return xs

def compact (s : String) : String :=
  String.join ((s.splitToList Char.isWhitespace).filter (!·.isEmpty))

/-- An explicitly configured cvc5 may propose a law. The returned syntax
    is only used to construct candidates, never to assert a proposition. -/
def solve (service query : String) (args : List String) (stop : Nat) : MetaM (Option String) := do
  unless ← active service do return none
  let some bin ← IO.getEnv "HAMMERPP_CVC5" | return none
  let left := (← ProofGraph.Global.deadline stop) - (← IO.monoMsNow)
  if left < 120 then return none
  let lang := if service == "abduction" then "smt2" else "sygus2"
  try
    IO.FS.withTempFile fun h path => do
      h.putStr query
      h.flush
      let opts := #[s!"--lang={lang}", s!"--tlimit={min 1300 (left-50)}", "--seed=0", path.toString]
      log service "request" [("operators",toJson args)]
      let result ← IO.Process.output {cmd:=bin, args:=opts}
      let ok := result.exitCode == 0 && result.stdout.contains "(define-fun "
      log service (if ok then "answer" else "noAnswer") []
      return if ok then some result.stdout else none
  catch _ =>
    log service "unavailable" []
    return none

/-- Choose one sufficient link using only the two child induction hypotheses
    and the structurally observed result of the optimized branch. -/
def abduct (rhs : String) (operators : List String) (stop : Nat) : MetaM (Option Nat) := do
  let cs := ["(h x)","(h y)","(op (h x) (h y))","(op (h y) (h x))"]
  let grammar := cs.map fun t => s!"(= (h (join x y)) {t})"
  let script := "(set-logic QF_UF)\n(set-option :produce-abducts true)\n" ++
    "(declare-sort A 0)\n(declare-sort B 0)\n(declare-fun h (A) B)\n" ++
    "(declare-fun join (A A) A)\n(declare-fun op (B B) B)\n" ++
    "(declare-const x A)\n(declare-const y A)\n(declare-const l B)\n(declare-const r B)\n" ++
    "(assert (= (h x) l))\n(assert (= (h y) r))\n" ++
    s!"(get-abduct C (= (h (join x y)) {rhs}) ((S Bool)) ((S Bool ({String.intercalate " " grammar}))))\n"
  let some s ← solve "abduction" script operators stop | return none
  let k := grammar.findIdx? (fun t => compact s == compact s!"(define-fun C () Bool {t})")
  if k.isNone then log "abduction" "rejected" [("output",toJson s)]
  return k

structure Row where
  args : List Nat
  before : Nat
  after : Nat
  deriving BEq, ToJson

/-- Variables are scalar fields and the recursive results for this constructor. -/
structure Branch where
  vars : List String
  rows : List Row
  deriving Inhabited

inductive Piece where
  | zero | single (i : Nat) | add (i j : Nat)
  deriving Repr, Inhabited

def grammar (xs : List String) : List (String × Piece) := Id.run do
  let mut ps := [("0",Piece.zero)]
  for x in xs, i in [:xs.length] do ps := ps ++ [(x,.single i)]
  for x in xs, i in [:xs.length] do
    for y in xs, j in [:xs.length] do
      if i <= j then ps := ps ++ [(s!"(+ {x} {y})",.add i j)]
  return ps

def synth (bs : List Branch) (operators : List String) (stop : Nat) : MetaM (Option (List Piece)) := do
  let mut text := "(set-logic LIA)\n"
  let mut choices := []
  for b in bs, i in [:bs.length] do
    let binders := String.intercalate " " (b.vars.map fun v => s!"({v} Int)")
    let ps := grammar b.vars
    let atoms := String.intercalate " " (ps.map Prod.fst)
    text := text ++ s!"(synth-fun f{i} ({binders}) Int ((S Int)) ((S Int ({atoms}))))\n"
    choices := choices ++ [ps.map fun (x,p) => (compact s!"(define-fun f{i} ({binders}) Int {x})",p)]
  for b in bs, i in [:bs.length] do
    for r in b.rows do
      let call := if b.vars.isEmpty then s!"f{i}" else s!"(f{i} {String.intercalate " " (r.args.map toString)})"
      text := text ++ s!"(constraint (= {r.after} (+ {r.before} {call})))\n"
  let some s ← solve "sygus" (text ++ "(check-synth)\n") operators stop | return none
  let mut out := []
  let mut rest := (compact s).drop 1
  for ps in choices do
    let some (t,p) := ps.find? (fun (k,_) => rest.startsWith k) | do
      log "sygus" "rejected" [("output",toJson s)]
      return none
    rest := rest.drop t.length
    out := out ++ [p]
  if !(compact s).startsWith "(" || rest.toString != ")" then return none
  return some out
end LeanHammerPlusPlus.AlgITP.Discovery
