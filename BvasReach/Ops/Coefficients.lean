import BvasReach.Checker

/-!
# M3.2c.1: explicit coefficients for linear-set codes

This is the first module of the `InclShiftDecider` construction (docs/M3.2c-plan.md). That
construction is a bounded search, justified by a counterexample bound derived from automata.
This module links `linearDenote` to explicit coefficient vectors. It shows that a member `x`
always has coefficients bounded by `vmax x`, the largest coordinate of `x`, and hence that
`b`-bit members have `b`-bit coefficients.
-/

namespace BvasReach

open scoped BigOperators Pointwise

namespace SemilinearCode

/-- The `j`-th period of a linear code, decoded. -/
def periodAt (d : ℕ) (ps : List (List ℕ)) (j : Fin ps.length) : Fin d → ℕ :=
  vecOfListN d (ps.get j)

/-- The point of a linear set with coefficient vector `coef`. -/
def evalLinear (d : ℕ) (l : LinearCode) (coef : Fin l.2.length → ℕ) : Fin d → ℕ :=
  vecOfListN d l.1 + ∑ j : Fin l.2.length, coef j • periodAt d l.2 j

/-- The largest coordinate of a vector (`0` in dimension `0`). -/
def vmax {d : ℕ} (x : Fin d → ℕ) : ℕ :=
  Finset.univ.sup x

theorem le_vmax {d : ℕ} (x : Fin d → ℕ) (i : Fin d) : x i ≤ vmax x :=
  Finset.le_sup (f := x) (Finset.mem_univ i)

theorem periods_coe_eq_range (d : ℕ) (ps : List (List ℕ)) :
    (periods d ps : Set (Fin d → ℕ)) = Set.range (periodAt d ps) := by
  ext x
  simp only [periods, Finset.mem_coe, List.mem_toFinset, List.mem_map, Set.mem_range, periodAt]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, List.mem_iff_get.2 ⟨j, rfl⟩, rfl⟩

theorem mem_linearDenote_iff_coefficients (d : ℕ) (l : LinearCode) (x : Fin d → ℕ) :
    x ∈ linearDenote d l ↔ ∃ coef : Fin l.2.length → ℕ, evalLinear d l coef = x := by
  simp only [linearDenote, periods_coe_eq_range, Set.mem_vadd_set, vadd_eq_add, SetLike.mem_coe,
    AddSubmonoid.mem_closure_range_iff_of_fintype, evalLinear]
  constructor
  · rintro ⟨_, ⟨coef, rfl⟩, rfl⟩
    exact ⟨coef, rfl⟩
  · rintro ⟨coef, rfl⟩
    exact ⟨_, ⟨coef, rfl⟩, rfl⟩

/-- Dropping zero periods: coefficients of zero periods can be set to `0`. -/
def dropZero (d : ℕ) (l : LinearCode) (coef : Fin l.2.length → ℕ) : Fin l.2.length → ℕ :=
  fun j => if periodAt d l.2 j = 0 then 0 else coef j

theorem evalLinear_dropZero (d : ℕ) (l : LinearCode) (coef : Fin l.2.length → ℕ) :
    evalLinear d l (dropZero d l coef) = evalLinear d l coef := by
  simp only [evalLinear, dropZero]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h, smul_zero, smul_zero]
  · rfl

theorem mem_linearDenote_iff_bounded_coefficients (d : ℕ) (l : LinearCode) (x : Fin d → ℕ) :
    x ∈ linearDenote d l ↔
      ∃ coef : Fin l.2.length → ℕ, evalLinear d l coef = x ∧ ∀ j, coef j ≤ vmax x := by
  rw [mem_linearDenote_iff_coefficients]
  constructor
  · rintro ⟨coef, hx⟩
    refine ⟨dropZero d l coef, (evalLinear_dropZero d l coef).trans hx, fun j => ?_⟩
    unfold dropZero
    split_ifs with h0
    · exact Nat.zero_le _
    · obtain ⟨i, hi⟩ : ∃ i, periodAt d l.2 j i ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact h0 (funext hall)
      have hsum : coef j * periodAt d l.2 j i ≤
          ∑ k : Fin l.2.length, coef k * periodAt d l.2 k i :=
        Finset.single_le_sum (f := fun k => coef k * periodAt d l.2 k i)
          (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
      have hxi : x i = vecOfListN d l.1 i + ∑ k : Fin l.2.length, coef k * periodAt d l.2 k i := by
        rw [← hx]
        simp only [evalLinear, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc coef j ≤ coef j * periodAt d l.2 j i := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
        _ ≤ ∑ k : Fin l.2.length, coef k * periodAt d l.2 k i := hsum
        _ ≤ x i := by rw [hxi]; exact Nat.le_add_left _ _
        _ ≤ vmax x := le_vmax x i
  · rintro ⟨coef, hx, -⟩
    exact ⟨coef, hx⟩

/-- **Same-width witnesses.** A member whose coordinates have at most `t` bits has a coefficient
vector whose entries also have at most `t` bits. This is what lets the automata in M3.2c read
the coefficients on the same tracks as the vector. -/
theorem same_width_coefficients (d : ℕ) (l : LinearCode) (x : Fin d → ℕ) (t : ℕ)
    (hx : x ∈ linearDenote d l) (hwidth : ∀ i, x i < 2 ^ t) :
    ∃ coef : Fin l.2.length → ℕ, evalLinear d l coef = x ∧ ∀ j, coef j < 2 ^ t := by
  obtain ⟨coef, hcx, hb⟩ := (mem_linearDenote_iff_bounded_coefficients d l x).1 hx
  have hv : vmax x < 2 ^ t :=
    (Finset.sup_lt_iff (by simpa using Nat.two_pow_pos t)).2 fun i _ => hwidth i
  exact ⟨coef, hcx, fun j => lt_of_le_of_lt (hb j) hv⟩

end SemilinearCode

end BvasReach
