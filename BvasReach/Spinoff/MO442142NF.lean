import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MO442142

open scoped BigOperators Pointwise

private abbrev NFRow (n : ℕ) := (Fin n → ℤ) × ℤ

private def nfValue {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℕ) : ℤ :=
  ∑ i, a i * (x i : ℤ)

private def nfAgree {n : ℕ} (S : Finset (NFRow n)) (x y : Fin n → ℕ) : Prop :=
  ∀ r ∈ S, nfValue r.1 x ≤ r.2 ↔ nfValue r.1 y ≤ r.2

private def NFGood {n : ℕ} (p : (Fin n → ℕ) → Prop) : Prop :=
  ∃ (S : Finset (NFRow n)) (m : ℕ), 0 < m ∧
    ∀ x y, nfAgree S x y → (∀ i, Nat.ModEq m (x i) (y i)) → (p x ↔ p y)

-- Common refinement. This works for any Boolean combination of the
-- predicates, including an empty disjunction or an empty conjunction.
private theorem nfFamily {n : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → (Fin n → ℕ) → Prop) (q : (Fin n → ℕ) → Prop)
    (hp : ∀ j, NFGood (p j))
    (hq : ∀ x y, (∀ j, p j x ↔ p j y) → (q x ↔ q y)) :
    NFGood q := by
  classical
  unfold NFGood at hp
  choose S m hm H using hp
  refine ⟨Finset.univ.biUnion S, ∏ j, m j, Finset.prod_pos (fun j _ => hm j), ?_⟩
  intro x y hc hr
  apply hq x y
  intro j
  apply H j x y
  · intro r h
    exact hc r (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, h⟩)
  · intro i
    exact Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) (hr i)

private def nfQ {ι : Type*} : (ι → ℕ) →+ (ι → ℚ) where
  toFun x i := (x i : ℚ)
  map_zero' := by
    funext i
    exact Nat.cast_zero
  map_add' x y := by
    funext i
    exact Nat.cast_add _ _

private theorem nfQ_apply {ι : Type*} (x : ι → ℕ) (i : ι) :
    nfQ x i = (x i : ℚ) := rfl

private theorem nfQ_injective {ι : Type*} :
    Function.Injective (nfQ (ι := ι)) := by
  intro x y h
  funext i
  exact_mod_cast (show (x i : ℚ) = (y i : ℚ) from congrFun h i)

-- Turn a rational linear functional into one integer row by multiplying
-- by the product of the denominators of its values on the standard basis.
private theorem nfIntegerRow {n : ℕ} (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) :
    ∃ (d : ℕ) (a : Fin n → ℤ), 0 < d ∧
      ∀ x : Fin n → ℕ, (nfValue a x : ℚ) = (d : ℚ) * L (nfQ x) := by
  classical
  let r (i : Fin n) : ℚ := L (Pi.basisFun ℚ (Fin n) i)
  let d : ℕ := ∏ i, (r i).den
  have hd : 0 < d :=
    Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (r i).den_nz
  have factors (i : Fin n) : ∃ k : ℕ, d = (r i).den * k :=
    Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  choose k hk using factors
  let a (i : Fin n) : ℤ := (k i : ℤ) * (r i).num
  have ha (i : Fin n) : (a i : ℚ) = (d : ℚ) * r i := by
    calc
      (a i : ℚ) = (k i : ℚ) * (((r i).den : ℚ) * r i) := by
        simp only [a, Int.cast_mul, Int.cast_natCast, Rat.den_mul_eq_num]
      _ = (d : ℚ) * r i := by rw [hk i, Nat.cast_mul] <;> ring
  refine ⟨d, a, hd, ?_⟩
  intro x
  have hexp : (∑ i, (x i : ℚ) * r i) = L (nfQ x) := by
    have h := congrArg (fun v : Fin n → ℚ => L v)
      ((Pi.basisFun ℚ (Fin n)).sum_repr (nfQ x))
    simpa only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr, nfQ_apply, r] using h
  calc
    (nfValue a x : ℚ) = ∑ i, (a i : ℚ) * (x i : ℚ) := by
      simp only [nfValue, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    _ = (d : ℚ) * L (nfQ x) := by
      rw [← hexp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ha i] <;> ring

private theorem nfScaledNat {d : ℕ} {v : ℤ} {r : ℚ} (hd : 0 < d)
    (h : (v : ℚ) = (d : ℚ) * r) :
    (∃ k : ℕ, r = (k : ℚ)) ↔ 0 ≤ v ∧ (d : ℤ) ∣ v := by
  constructor
  · rintro ⟨k, rfl⟩
    have he : v = (d : ℤ) * (k : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      simpa only [Int.cast_mul, Int.cast_natCast] using h
    exact ⟨by rw [he]; positivity, ⟨(k : ℤ), he⟩⟩
  · rintro ⟨hv, k, hk⟩
    have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
    have hk' : 0 ≤ k := by
      by_contra! hneg
      rw [hk] at hv
      exact (not_lt_of_ge hv) (mul_neg_of_pos_of_neg hdZ hneg)
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have he : (d : ℚ) * r = (d : ℚ) * (k : ℚ) := by
      rw [← h, hk, Int.cast_mul, Int.cast_natCast]
    refine ⟨k.toNat, (mul_left_cancel₀ hdQ he).trans ?_⟩
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg hk').symm

-- Both tests on a centered rational functional have cell data.
-- On integers, the thresholds b and b-1 distinguish all three signs.
private theorem nfAtoms {n : ℕ} (c : Fin n → ℕ) (L : (Fin n → ℚ) →ₗ[ℚ] ℚ) :
    NFGood (fun x => L (nfQ x - nfQ c) = 0) ∧
    NFGood (fun x => ∃ k : ℕ, L (nfQ x - nfQ c) = (k : ℚ)) := by
  classical
  obtain ⟨d, a, hd, ha⟩ := nfIntegerRow L
  let b := nfValue a c
  let S : Finset (NFRow n) := {(a, b), (a, b - 1)}
  have scale (x : Fin n → ℕ) :
      ((nfValue a x - b : ℤ) : ℚ) = (d : ℚ) * L (nfQ x - nfQ c) := by
    simp only [b, Int.cast_sub, ha, map_sub, mul_sub]
  have zeroTest (x : Fin n → ℕ) :
      L (nfQ x - nfQ c) = 0 ↔ nfValue a x - b = 0 := by
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    constructor
    · intro he
      apply (Int.cast_eq_zero (α := ℚ)).mp
      rw [scale x, he, mul_zero]
    · intro he
      have hh := scale x
      rw [he, Int.cast_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left hdQ
  have signs (x y : Fin n → ℕ) (hc : nfAgree S x y) :
      (nfValue a x - b = 0 ↔ nfValue a y - b = 0) ∧
      (0 ≤ nfValue a x - b ↔ 0 ≤ nfValue a y - b) := by
    have h₁ : nfValue a x ≤ b ↔ nfValue a y ≤ b :=
      hc (a, b) (by simp [S])
    have h₂ : nfValue a x ≤ b - 1 ↔ nfValue a y ≤ b - 1 :=
      hc (a, b - 1) (by simp [S])
    have geTest (u : ℤ) : 0 ≤ u - b ↔ ¬ u ≤ b - 1 := by omega
    have eqTest (u : ℤ) : u - b = 0 ↔ u ≤ b ∧ 0 ≤ u - b := by omega
    have hg : 0 ≤ nfValue a x - b ↔ 0 ≤ nfValue a y - b :=
      (geTest _).trans ((not_congr h₂).trans (geTest _).symm)
    exact ⟨(eqTest _).trans ((and_congr h₁ hg).trans (eqTest _).symm), hg⟩
  constructor
  · refine ⟨S, d, hd, ?_⟩
    intro x y hc _
    exact (zeroTest x).trans ((signs x y hc).1.trans (zeroTest y).symm)
  · refine ⟨S, d, hd, ?_⟩
    intro x y hc hr
    have hm : Int.ModEq (d : ℤ) (nfValue a x) (nfValue a y) := by
      unfold nfValue
      -- CHECK: Int.ModEq.sum
      exact Int.ModEq.sum fun i _ =>
        Int.ModEq.mul_left (a i) (Int.natCast_modEq_iff.mpr (hr i))
    have hdiv : ((d : ℤ) ∣ nfValue a x - b) ↔ ((d : ℤ) ∣ nfValue a y - b) := by
      simp only [← Int.modEq_iff_dvd]
      exact ⟨fun h => h.trans hm, fun h => h.trans hm.symm⟩
    exact (nfScaledNat hd (scale x)).trans
      ((and_congr (signs x y hc).2 hdiv).trans (nfScaledNat hd (scale y)).symm)

-- An integer relation separates into two nonnegative combinations.
-- Passing from integers to rationals is then extension to the fraction field.
private theorem nfRatLI {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Fin n → ℕ)
    (hu : LinearIndependent ℕ u) :
    LinearIndependent ℚ (fun j => nfQ (u j)) := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  let p (j : ι) := (f j).toNat
  let m (j : ι) := (-f j).toNat
  have splitCoeff (j : ι) : (p j : ℤ) - (m j : ℤ) = f j :=
    (f j).toNat_sub_toNat_neg
  have splitTerm (j : ι) :
      p j • nfQ (u j) - m j • nfQ (u j) = f j • nfQ (u j) := by
    calc
      _ = ((p j : ℤ) - (m j : ℤ)) • nfQ (u j) := by
        simp only [sub_smul, natCast_zsmul]
      _ = _ := by rw [splitCoeff]
  have hn : (∑ j, p j • u j) = ∑ j, m j • u j := by
    apply nfQ_injective
    simp only [map_sum, map_nsmul]
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun j _ => splitTerm j).trans hf
  have hi := Fintype.linearIndependent_iffₛ.mp hu p m hn i
  rw [← splitCoeff i, hi, sub_self]

set_option maxHeartbeats 1000000 in
private theorem nfProper {n : ℕ} {X : Set (Fin n → ℕ)} (hX : IsProperLinearSet X) :
    NFGood (fun x => x ∈ X) := by
  classical
  obtain ⟨c, t, ht, hset⟩ := isProperLinearSet_iff.mp hX
  let u : ↥t → Fin n → ℕ := Subtype.val
  have hu : LinearIndependent ℕ u := ht
  let A : (↥t → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    Fintype.linearCombination ℚ (fun j => nfQ (u j))
  have hinj : Function.Injective A := by
    intro v w hvw
    apply funext
    apply Fintype.linearIndependent_iffₛ.mp (nfRatLI u hu) v w
    simpa only [A, Fintype.linearCombination_apply] using hvw
  obtain ⟨G, hG⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have leftInv (v : ↥t → ℚ) : G (A v) = v :=
    congrArg (fun F : (↥t → ℚ) →ₗ[ℚ] (↥t → ℚ) => F v) hG
  let z (x : Fin n → ℕ) := nfQ x - nfQ c
  let R : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := A.comp G - LinearMap.id
  have castSum (w : ↥t → ℕ) :
      A (nfQ w) = nfQ (∑ j, w j • u j) := by
    funext i
    simp only [A, Fintype.linearCombination_apply, nfQ_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  have witnesses (x : Fin n → ℕ) :
      x ∈ X ↔ ∃ w : ↥t → ℕ, z x = A (nfQ w) := by
    -- CHECK: AddSubmonoid.mem_closure_finset'
    simp only [hset, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add,
      AddSubmonoid.mem_closure_finset']
    constructor
    · rintro ⟨v, ⟨w, hv⟩, hx⟩
      change c + v = x at hx
      change v = ∑ j, w j • u j at hv
      refine ⟨w, ?_⟩
      change nfQ x - nfQ c = A (nfQ w)
      rw [← hx, hv, map_add, castSum w] <;> abel
    · rintro ⟨w, hw⟩
      refine ⟨∑ j, w j • u j, ⟨w, rfl⟩, ?_⟩
      apply nfQ_injective
      rw [map_add, ← castSum w, ← hw]
      change nfQ c + (nfQ x - nfQ c) = nfQ x
      abel
  -- R tests membership in the image of A. Within this image, G gives
  -- the unique coefficient vector, which must have natural entries.
  have criterion (x : Fin n → ℕ) :
      x ∈ X ↔ (∀ i, R (z x) i = 0) ∧
        (∀ j, ∃ k : ℕ, G (z x) j = (k : ℚ)) := by
    rw [witnesses x]
    constructor
    · rintro ⟨w, hw⟩
      have hg : G (z x) = nfQ w := (congrArg (fun s => G s) hw).trans (leftInv _)
      constructor
      · intro i
        change A (G (z x)) i - z x i = 0
        rw [hg, ← hw, sub_self]
      · intro j
        exact ⟨w j, congrFun hg j⟩
    · rintro ⟨h₀, hℕ⟩
      choose w hw using hℕ
      have hg : G (z x) = nfQ w := funext hw
      refine ⟨w, ?_⟩
      funext i
      have hi := h₀ i
      change A (G (z x)) i - z x i = 0 at hi
      rw [hg] at hi
      exact (sub_eq_zero.mp hi).symm
  let P : (Fin n ⊕ ↥t) → (Fin n → ℕ) → Prop :=
    Sum.elim (fun i x => R (z x) i = 0)
      (fun j x => ∃ k : ℕ, G (z x) j = (k : ℚ))
  refine nfFamily P (fun x => x ∈ X) ?_ ?_
  · intro j
    cases j with
    | inl i => exact (nfAtoms c ((LinearMap.proj i).comp R)).1
    | inr j => exact (nfAtoms c ((LinearMap.proj j).comp G)).2
  · intro x y h
    rw [criterion x, criterion y]
    constructor
    · rintro ⟨hl, hr⟩
      exact ⟨fun i => (h (.inl i)).mp (hl i), fun j => (h (.inr j)).mp (hr j)⟩
    · rintro ⟨hl, hr⟩
      exact ⟨fun i => (h (.inl i)).mpr (hl i), fun j => (h (.inr j)).mpr (hr j)⟩

theorem semilinear_cell_periodic {n : ℕ} {X : Set (Fin n → ℕ)} (hX : IsSemilinearSet X) :
    ∃ (k : ℕ) (f : Fin k → Fin n → ℤ) (b : Fin k → ℤ) (M : ℕ), 0 < M ∧
      ∀ x y : Fin n → ℕ,
        (∀ j, (∑ i, f j i * (x i : ℤ) ≤ b j ↔ ∑ i, f j i * (y i : ℤ) ≤ b j)) →
        (∀ i, x i % M = y i % M) →
        (x ∈ X ↔ y ∈ X) := by
  classical
  obtain ⟨T, hT, hU⟩ := isProperSemilinearSet_iff.mp hX.isProperSemilinearSet
  have good : NFGood (fun x => x ∈ X) := by
    refine nfFamily (fun (t : ↥T) x => x ∈ t.val) (fun x => x ∈ X)
      (fun t => nfProper (hT t.val t.property)) ?_
    intro x y h
    simp only [hU, Set.mem_sUnion, Finset.mem_coe]
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, (h ⟨t, ht⟩).mp hx⟩
    · rintro ⟨t, ht, hy⟩
      exact ⟨t, ht, (h ⟨t, ht⟩).mpr hy⟩
  obtain ⟨S, m, hm, H⟩ := good
  let e := Fintype.equivFin (↥S)
  refine ⟨Fintype.card (↥S), fun j => (e.symm j).val.1,
    fun j => (e.symm j).val.2, m, hm, ?_⟩
  intro x y hc hr
  refine H x y ?_ hr
  intro r h
  simpa only [Equiv.symm_apply_apply, nfValue] using hc (e ⟨r, h⟩)

end MO442142
