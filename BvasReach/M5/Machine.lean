import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Order.Basic

namespace BvasReach.M5

/-- M5.4: bottom-up integer offsets; configurations, but not offsets, must be nonnegative. -/
abbrev Row (d : ℕ) := Fin d → ℤ

structure ZSys (n d : ℕ) where
  leaves : List (Fin n × Row d)
  moves : List (Fin n × Row d × Fin n)
  joins : List (Fin n × Fin n × Fin n)
  checks : List (Fin n × Fin n)

structure Program where
  n : ℕ
  d : ℕ
  sys : ZSys n d
  root : Fin n
  goal : Row d

/-- M5.4–5, Lazić–Schmitz §3: data witnesses, so tree size is computational. -/
inductive ZTree {n d : ℕ} (T : ZSys n d) : Fin n → Row d → Type where
  | leaf {q x} : (q,x) ∈ T.leaves → 0 ≤ x → ZTree T q x
  | move {p u q x} : (p,u,q) ∈ T.moves → ZTree T p x →
      0 ≤ x + u → ZTree T q (x + u)
  | join {p r q x y} : (p,r,q) ∈ T.joins → ZTree T p x →
      ZTree T r y → ZTree T q (x + y)
  | check {p q} : (p,q) ∈ T.checks → ZTree T p 0 → ZTree T q 0

def Accept (P : Program) : Prop := Nonempty (ZTree P.sys P.root P.goal)

theorem ZTree.row_nonneg {n d} {T : ZSys n d} {q x} (t : ZTree T q x) :
    0 ≤ x := by sorry

end BvasReach.M5
