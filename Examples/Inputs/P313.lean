set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
namespace ScopeOpt6ec0ef6819ae3ade
inductive D0 where
  | c0 : D0
  | c1 : D0
inductive D1 where
  | c2 : D1
inductive D2 where
  | c3 : D2
  | c4 : D2 → D2
inductive D3 where
  | c5 : D1 → D3
  | c6 : D2 → D3 → D3
inductive D4 where
  | c7 : D1 → D4
  | c8 : D2 → D2 → D4 → D4
inductive D5 where
  | c9 : D2 → D2 → D5
def f0 : D2 → D2 → D2
  | D2.c3, vx => vx
  | (D2.c4 vx), vy => (D2.c4 (f0 vx vy))
def f1 : D4 → D4
  | (D4.c7 vtv8) => (D4.c7 D1.c2)
  | (D4.c8 vtv9 vtv10 vtv11) => (D4.c8 (f0 vtv9 (D2.c4 D2.c3)) vtv10 (f1 vtv11))
def f2 : D4 → D4
  | vtv6 => (f1 vtv6)
def f3 : D3 → D4
  | (D3.c5 vtv3) => (D4.c7 D1.c2)
  | (D3.c6 vtv4 vtv5) => (D4.c8 D2.c3 vtv4 (f2 (f3 vtv5)))
def f4 : D3 → D4
  | vtv1 => (f3 vtv1)
def f5 : D3 → D4
  | vtv0 => (f4 vtv0)
def f6 : D2 → D2 → D2
  | D2.c3, vx => D2.c3
  | (D2.c4 vx), vy => (f0 (f6 vx vy) vy)
def f7 : D4 → D2
  | (D4.c7 vtv15) => D2.c3
  | (D4.c8 vtv16 vtv17 vtv18) => (f0 (f6 vtv16 vtv17) (f7 vtv18))
def f8 : D4 → D2
  | vtv13 => (f7 vtv13)
def f9 : D4 → D2
  | vtv12 => (f8 vtv12)
def f10 : D3 → D2
  | vtv19 => (f9 (f5 vtv19))
def f11 : D5 → D2
  | (D5.c9 vx0 vx1) => vx0
def f12 : D5 → D2
  | (D5.c9 vx0 vx1) => vx1
def f13 : D3 → D5
  | (D3.c5 vtv23) => (D5.c9 D2.c3 D2.c3)
  | (D3.c6 vtv24 vtv25) => (D5.c9 (f11 (D5.c9 (f0 (f11 (f13 vtv25)) (f12 (f13 vtv25))) (f12 (f13 vtv25)))) (f0 (f12 (D5.c9 (f0 (f11 (f13 vtv25)) (f12 (f13 vtv25))) (f12 (f13 vtv25)))) vtv24))
def f14 : D3 → D5
  | vtv21 => (f13 vtv21)
def f15 : D3 → D5
  | vtv20 => (f14 vtv20)
def f16 : D3 → D2
  | vtv26 => (f11 (f15 vtv26))
end ScopeOpt6ec0ef6819ae3ade
