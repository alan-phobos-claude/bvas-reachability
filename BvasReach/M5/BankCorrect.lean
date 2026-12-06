import BvasReach.M5.TestBanks
import BvasReach.M5.BankPath

namespace BvasReach.M5

/-- M5.5B: bounded lift and clean projection for the many-one construction of Lemma 3.3. -/
theorem bank_lift (P : Program) {q x} (t : ZTree P.sys q x)
    (i : Fin (P.n+1)) (h : i.val+t.maxTests ≤ P.n) :
    Nonempty (ZTree (banks P).sys (blockIndex i q) (bankAt P i x)) := by sorry

theorem banks_forward (P : Program) : Accept P → Accept (banks P) := by sorry

def BankClean (P : Program) (i : Fin (P.n+1)) (z : Row (banks P).d) : Prop :=
  ∀ j : Fin (P.n+1), j ≠ i → bankRead P j z = 0

def ZeroBelow (P : Program) (i : Fin (P.n+1)) (z : Row (banks P).d) : Prop :=
  ∀ j : Fin (P.n+1), j < i → bankRead P j z = 0

theorem bank_zero_below (P : Program) {i : Fin (P.n+1)} {q : Fin P.n} {z}
    (t : ZTree (banks P).sys (blockIndex i q) z) : ZeroBelow P i z := by sorry

theorem bank_at_clean (P : Program) (i : Fin (P.n+1)) (x : Row P.d) :
    BankClean P i (bankAt P i x) := by sorry

theorem clean_move_child (P : Program) {i : Fin (P.n+1)} {z : Row ((P.n+1)*P.d)} {u : Row P.d} :
    BankClean P i (z + bankAt P i u) → BankClean P i z := by sorry

theorem clean_join_children (P : Program) {i : Fin (P.n+1)} {z w : Row (banks P).d}
    (hz : 0 ≤ z) (hw : 0 ≤ w) :
    BankClean P i (z+w) → BankClean P i z ∧ BankClean P i w := by sorry

theorem clean_down_zero (P : Program) (i : Fin P.n) (z : Row (banks P).d) :
    ZeroBelow P i.succ z → BankClean P i.castSucc z → z = 0 := by sorry

theorem bank_project_clean (P : Program) {i : Fin (P.n+1)} {q : Fin P.n} {z}
    (t : ZTree (banks P).sys (blockIndex i q) z) (hc : BankClean P i z) :
    Nonempty (ZTree P.sys q (bankRead P i z)) := by sorry

theorem banks_backward (P : Program) : Accept (banks P) → Accept P := by sorry

end BvasReach.M5
