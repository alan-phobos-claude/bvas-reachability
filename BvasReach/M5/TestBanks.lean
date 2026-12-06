import BvasReach.M5.Machine
import Mathlib.Data.List.FinRange

namespace BvasReach.M5

/-- M5.4B, Lazić–Schmitz Lemma 3.3: row-major index for either states or data. -/
def blockIndex {h w : ℕ} (i : Fin h) (j : Fin w) : Fin (h*w) :=
  ⟨i.val*w+j.val, calc
    i.val*w+j.val < i.val*w+w := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*w := (Nat.succ_mul _ _).symm
    _ ≤ h*w := Nat.mul_le_mul_right w i.isLt⟩

def bankAt (P : Program) (i : Fin (P.n+1)) (x : Row P.d) : Row ((P.n+1)*P.d) :=
  fun j =>
    if j.val / P.d = i.val then
      if h : j.val % P.d < P.d then x ⟨j.val % P.d,h⟩ else 0
    else 0

def bankRead (P : Program) (i : Fin (P.n+1)) (z : Row ((P.n+1)*P.d)) : Row P.d :=
  fun j => z (blockIndex i j)

def banksIR (P : Program) : ZSys ((P.n+1)*P.n) ((P.n+1)*P.d) where
  leaves := (List.finRange (P.n+1)).flatMap fun i =>
    P.sys.leaves.map fun e => (blockIndex i e.1, bankAt P i e.2)
  moves :=
    ((List.finRange (P.n+1)).flatMap fun i =>
      P.sys.moves.map fun e => (blockIndex i e.1, bankAt P i e.2.1, blockIndex i e.2.2)) ++
    ((List.finRange P.n).flatMap fun i =>
      P.sys.checks.map fun e => (blockIndex i.succ e.1, 0, blockIndex i.castSucc e.2))
  joins := (List.finRange (P.n+1)).flatMap fun i =>
    P.sys.joins.map fun e => (blockIndex i e.1, blockIndex i e.2.1, blockIndex i e.2.2)
  checks := []

def banks (P : Program) : Program :=
  ⟨(P.n+1)*P.n, (P.n+1)*P.d, banksIR P, blockIndex (0 : Fin (P.n+1)) P.root,
    bankAt P 0 P.goal⟩

theorem banks_no_checks (P : Program) : (banks P).sys.checks = [] := rfl

theorem bankRead_bankAt (P : Program) (i j : Fin (P.n+1)) (x : Row P.d) :
    bankRead P j (bankAt P i x) = if j = i then x else 0 := by sorry

theorem banks_move_mem (P : Program) (a b : Fin (banks P).n) (u : Row (banks P).d) :
    (a,u,b) ∈ (banks P).sys.moves ↔
      (∃ (i : Fin (P.n+1)) (p : Fin P.n) (v : Row P.d) (q : Fin P.n), (p,v,q) ∈ P.sys.moves ∧
        a = blockIndex i p ∧ u = bankAt P i v ∧ b = blockIndex i q) ∨
      (∃ (i : Fin P.n) (p q : Fin P.n), (p,q) ∈ P.sys.checks ∧
        a = blockIndex i.succ p ∧ u = 0 ∧ b = blockIndex i.castSucc q) := by sorry

end BvasReach.M5
