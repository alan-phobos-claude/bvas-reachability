import BvasReach.Ops.SearchSpec
import BvasReach.Ops.ShortWord

/-!
# M3.2c.5b: `SmallCounterexample` holds, so M3 is complete

`Auto.small_bad` proves the bound in coordinates. Here we translate between those coordinates and
the semantic objects (`evalLinear`, `linearDenote`, `denote`), prove `Search.SmallCounterexample`,
and obtain the concrete `InclShiftDecider`. With it, the formal-conjectures target follows from
Theorem 3.3 alone (`reachability_decidable_of_theorem33`).
-/

namespace BvasReach

open BranchingVAS SemilinearCode
open scoped BigOperators

namespace Search

theorem evalLinear_apply (d : ℕ) (l : LinearCode) (coef : Fin l.2.length → ℕ) (i : Fin d) :
    ((evalLinear d l coef i : ℕ) : ℤ) =
      (l.1.getD i 0 : ℤ) + ∑ k, ((l.2.get k).getD i 0 : ℤ) * coef k := by
  simp only [evalLinear, periodAt, vecOfListN, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem inLin_iff (d : ℕ) (l : LinearCode) (w : Fin d → ℕ) :
    Auto.InLin d l w ↔ w ∈ linearDenote d l := by
  rw [mem_linearDenote_iff_coefficients]
  refine exists_congr fun μ => ?_
  constructor
  · intro h
    funext i
    have := h i
    rw [← evalLinear_apply] at this
    exact_mod_cast this
  · rintro rfl i
    rw [evalLinear_apply]

theorem mem_denote_iff_inLin (d : ℕ) (b : Code) (w : Fin d → ℕ) :
    w ∈ denote d b ↔ ∃ j : Fin b.length, Auto.InLin d (b.get j) w := by
  constructor
  · rintro ⟨l', hl', hw⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hl'
    exact ⟨j, (inLin_iff _ _ _).2 hw⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, List.mem_iff_get.2 ⟨j, rfl⟩, (inLin_iff _ _ _).1 hj⟩

/-- **The small-counterexample theorem.** -/
theorem smallCounterexample : SmallCounterexample := by
  intro d r l b coef w hw hwb
  have hsrc : ∀ i : Fin d, Auto.srcConst r l i +
      ∑ k, ((l.2.get k).getD i 0 : ℤ) * (Sum.elim coef w) (.inl k) = (Sum.elim coef w) (.inr i) := by
    intro i
    have h := congrFun hw i
    change ((w i : ℕ) : ℤ) = ((evalLinear d l coef i : ℕ) : ℤ) + r.getD i 0 at h
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h, evalLinear_apply, Auto.srcConst]
    ring
  have hnot : ∀ j : Fin b.length, ¬ Auto.InLin d (b.get j) (fun i => Sum.elim coef w (.inr i)) :=
    fun j hj => hwb ((mem_denote_iff_inLin d b w).2 ⟨j, hj⟩)
  obtain ⟨x', h1, h2, h3⟩ := Auto.small_bad d r l b _ hsrc hnot
  refine ⟨fun k => x' (.inl k), fun i => x' (.inr i), ?_, ?_, fun k => h3 _, fun i => h3 _⟩
  · funext i
    change ((x' (.inr i) : ℕ) : ℤ) =
      ((evalLinear d l (fun k => x' (.inl k)) i : ℕ) : ℤ) + r.getD i 0
    rw [evalLinear_apply, ← h1 i, Auto.srcConst]
    ring
  · intro hmem
    obtain ⟨j, hj⟩ := (mem_denote_iff_inLin d b _).1 hmem
    exact h2 j hj

/-- **M3 is complete:** a computable, verified decision procedure for `inclShift`. -/
def inclShiftDecider : InclShiftDecider :=
  inclShiftDeciderOfSmall smallCounterexample

end Search

/-- **The formal-conjectures target from Theorem 3.3 alone** (M4 is all that remains). -/
theorem reachability_decidable_of_theorem33 (h : Theorem33) :
    ComputablePred fun p : Σ d : ℕ, Bvas d × (Fin d → ℤ) => p.2.1.Reachable p.2.2 :=
  reachability_decidable_of_small Search.smallCounterexample h

end BvasReach
