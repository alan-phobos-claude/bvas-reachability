import BvasReach.Spinoff.MO442142Stmt

-- Problem: mo-442142 (MathOverflow 442142, Are semilinear sets piecewise periodic?): a subset of N^n is
--   semilinear iff N^n splits into finitely many translated closed simplicial cones, on each of which the set
--   is periodic with its pattern in the half-open cell.
-- Credit: @alan-phobos-claude
-- Proof: (1) Presburger normal form: on each cell of finitely many integer half-spaces a semilinear set
--   depends only on x mod M. (2) The cells are refined by sign patterns, sliced along equations and peeled
--   into tight chains, which gives simplicial sectors with lattice rows and at most n independent rays.
--   (3) Scaling the rays by M makes each piece periodic; real and rational cone membership agree on the
--   lattice. The converse: each piece is a finite union of linear sets.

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


open OMA.S_mo_442142

namespace MO442142

noncomputable section

open scoped BigOperators Pointwise

abbrev NPoint (n : ℕ) := Fin n → ℕ
abbrev QPoint (n : ℕ) := Fin n → ℚ
abbrev ZRow (n : ℕ) := Fin n → ℤ

def asRat {n : ℕ} (x : NPoint n) : QPoint n := fun i => (x i : ℚ)

def offset {n : ℕ} (c x : NPoint n) : QPoint n := asRat x - asRat c

def evalN {n : ℕ} (a : ZRow n) (x : NPoint n) : ℤ :=
  ∑ i, a i * (x i : ℤ)

def evalQ {n : ℕ} (a : ZRow n) (y : QPoint n) : ℚ :=
  ∑ i, (a i : ℚ) * y i

structure Rows (n : ℕ) where
  count : ℕ
  normal : Fin count → ZRow n
  bound : Fin count → ℤ
  IsEquation : Fin count → Bool

def Rows.lattice {n : ℕ} (R : Rows n) : Set (NPoint n) :=
  {x | ∀ j, if R.IsEquation j = true then evalN (R.normal j) x = R.bound j
            else evalN (R.normal j) x ≤ R.bound j}

def Rows.cone {n : ℕ} (R : Rows n) : Set (QPoint n) :=
  {y | ∀ j, if R.IsEquation j = true then evalQ (R.normal j) y = 0
            else evalQ (R.normal j) y ≤ 0}

def Rows.atApex {n : ℕ} (R : Rows n) (c : NPoint n) : Set (NPoint n) :=
  offset c ⁻¹' R.cone

def negCoord {n : ℕ} (i : Fin n) : ZRow n :=
  fun h => if h = i then -1 else 0

-- Only the normal is required here. Slicing can change the bound and flag.
def Rows.HasOrthant {n : ℕ} (R : Rows n) : Prop :=
  ∀ i : Fin n, ∃ j : Fin R.count, R.normal j = negCoord i

def Rows.face {n : ℕ} (R : Rows n) (J : Finset (Fin R.count)) : Rows n where
  count := R.count
  normal := R.normal
  bound := fun _ => 0
  IsEquation := fun j => R.IsEquation j || decide (j ∈ J)

structure SimpleRays (n : ℕ) where
  count : ℕ
  le_dim : count ≤ n
  ray : Fin count → NPoint n
  independent : LinearIndependent ℚ (fun j => asRat (ray j))

def SimpleRays.hull {n : ℕ} (u : SimpleRays n) (A : Set ℚ) : Set (QPoint n) :=
  {y | ∃ t : Fin u.count → ℚ, (∀ j, t j ∈ A) ∧
    ∀ i, y i = ∑ j, t j * (u.ray j i : ℚ)}

def Partitions {α ι : Type*} (s : Set α) (D : ι → Set α) : Prop :=
  (∀ i, D i ⊆ s) ∧ ∀ x ∈ s, ∃! i, x ∈ D i

def StableOn {n : ℕ} (X : Set (NPoint n)) (M : ℕ) (s : Set (NPoint n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ i, x i % M = y i % M) → (x ∈ X ↔ y ∈ X)

def Fits {n : ℕ} (X : Set (NPoint n)) (P : ConePiece n) : Prop :=
  (∀ a ∈ P.pattern, a ∈ P.region (Set.Ico 0 1)) ∧
    X ∩ P.region (Set.Ici 0) = P.periodicSet

def HasPieces {n : ℕ} (X s : Set (NPoint n)) : Prop :=
  ∃ (m : ℕ) (P : Fin m → ConePiece n),
    Partitions s (fun i => (P i).region (Set.Ici 0)) ∧ ∀ i, Fits X (P i)

-- Reverse implication. This section does not use any of the forward lemmas.

def periodHom {n : ℕ} (P : ConePiece n) : (Fin P.numRays → ℕ) →+ NPoint n where
  toFun := fun k i => ∑ j, k j * P.ray j i
  map_zero' := by
    funext i
    change (∑ j, (0 : ℕ) * P.ray j i) = 0
    simp
  map_add' k l := by
    funext i
    change (∑ j, (k j + l j) * P.ray j i) =
      (∑ j, k j * P.ray j i) + ∑ j, l j * P.ray j i
    simp only [Nat.add_mul, Finset.sum_add_distrib]

def baseSet {n : ℕ} (P : ConePiece n) (a : NPoint n) : Set (NPoint n) :=
  a +ᵥ ((periodHom P) '' (Set.univ : Set (Fin P.numRays → ℕ)))

theorem periodic_isSemilinear {n : ℕ} (P : ConePiece n) :
    IsSemilinearSet P.periodicSet := by
  classical
  have h : P.periodicSet = ⋃ a ∈ P.pattern, baseSet P a := by
    apply Set.ext
    intro x
    simp only [Set.mem_iUnion, baseSet, Set.mem_vadd_set]
    constructor
    · rintro ⟨a, ha, k, hk⟩
      exact ⟨a, ha, periodHom P k, ⟨k, Set.mem_univ _, rfl⟩,
        funext fun i => (hk i).symm⟩
    · rintro ⟨a, ha, y, hy, hx⟩
      obtain ⟨k, _, rfl⟩ := hy
      exact ⟨a, ha, k, fun i => (congrFun hx i).symm⟩
  have hu : IsLinearSet (Set.univ : Set (Fin P.numRays → ℕ)) :=
    IsLinearSet.univ
  rw [h]
  -- CHECK: IsSemilinearSet.biUnion_finset
  apply IsSemilinearSet.biUnion_finset
  intro a _
  exact (IsLinearSet.vadd a (hu.image (periodHom P))).isSemilinearSet

theorem semilinear_of_regions {n m : ℕ} {X : Set (NPoint n)}
    (P : Fin m → ConePiece n)
    (hc : ∀ x : NPoint n, ∃! i : Fin m, x ∈ (P i).region (Set.Ici 0))
    (he : ∀ i, X ∩ (P i).region (Set.Ici 0) = (P i).periodicSet) :
    IsSemilinearSet X := by
  have h : X = ⋃ i, (P i).periodicSet := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi, _⟩ := hc x
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [← he i]
      exact ⟨hx, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      rw [← he i] at hi
      exact hi.1
  rw [h]
  exact IsSemilinearSet.iUnion (fun i => periodic_isSemilinear (P i))

-- BATCH 1: Boolean cells and finite partition bookkeeping (400 lines)

def signRows {n k : ℕ} (f : Fin k → ZRow n) (b : Fin k → ℤ)
    (σ : Fin k → Bool) : Rows n where
  count := k + n
  normal := Fin.append (fun j => if σ j = true then f j else fun i => -(f j i))
    (fun i : Fin n => negCoord i)
  bound := Fin.append (fun j => if σ j = true then b j else -(b j) - 1)
    (fun _ : Fin n => 0)
  IsEquation := fun _ => false

private theorem b1_evalN_neg {n : ℕ} (a : ZRow n) (x : NPoint n) :
    evalN (fun i => -(a i)) x = -evalN a x := by
  simp only [evalN, neg_mul, Finset.sum_neg_distrib]

private theorem b1_sign_mem {n k : ℕ} (f : Fin k → ZRow n) (b : Fin k → ℤ)
    (σ : Fin k → Bool) (x : NPoint n) :
    x ∈ (signRows f b σ).lattice ↔
      ∀ j, (evalN (f j) x ≤ b j ↔ σ j = true) := by
  have hleft (j : Fin k) :
      evalN ((signRows f b σ).normal (Fin.castAdd n j)) x ≤
          (signRows f b σ).bound (Fin.castAdd n j) ↔
        (evalN (f j) x ≤ b j ↔ σ j = true) := by
    simp only [signRows, Fin.append_left]
    by_cases hj : σ j = true
    · simp [hj]
    · simp [hj, b1_evalN_neg] <;> omega
  change (∀ l : Fin (k + n), evalN ((signRows f b σ).normal l) x ≤
    (signRows f b σ).bound l) ↔ _
  constructor
  · intro hx j
    exact (hleft j).mp (hx (Fin.castAdd n j))
  · intro hx l
    refine Fin.addCases (m := k) (n := n) (motive := fun t =>
      evalN ((signRows f b σ).normal t) x ≤ (signRows f b σ).bound t)
      (fun j => (hleft j).mpr (hx j)) ?_ l
    intro i
    simp only [signRows, Fin.append_right, evalN, negCoord, ite_mul,
      zero_mul, neg_one_mul, Fintype.sum_ite_eq'] <;> omega

theorem sign_cells_partition {n k : ℕ} (f : Fin k → ZRow n) (b : Fin k → ℤ) :
    Partitions Set.univ (fun σ : Fin k → Bool => (signRows f b σ).lattice) ∧
    ∀ σ : Fin k → Bool, (signRows f b σ).HasOrthant ∧
      ∀ x : NPoint n, x ∈ (signRows f b σ).lattice ↔
        ∀ j, (evalN (f j) x ≤ b j ↔ σ j = true) := by
  constructor
  · refine ⟨fun _ => Set.subset_univ _, ?_⟩
    intro x _
    let σ : Fin k → Bool := fun j => decide (evalN (f j) x ≤ b j)
    refine ⟨σ, (b1_sign_mem f b σ x).mpr ?_, ?_⟩
    · intro j
      simp [σ]
    · intro τ hτ
      funext j
      apply Bool.eq_iff_iff.mpr
      simpa [σ] using ((b1_sign_mem f b τ x).mp hτ j).symm
  · intro σ
    refine ⟨?_, b1_sign_mem f b σ⟩
    intro i
    exact ⟨Fin.natAdd k i, by simp only [signRows, Fin.append_right]⟩

theorem pull_partition {α β ι : Type*} {s : Set α} {D : ι → Set α}
    (f : β → α) (h : Partitions s D) :
    Partitions (f ⁻¹' s) (fun i => f ⁻¹' D i) := by
  constructor
  · intro i x hx
    exact h.1 i (show f x ∈ D i from hx)
  · intro x hx
    exact h.2 (f x) hx

private theorem b1_reindex {α ι κ : Type*} {s : Set α} {D : ι → Set α}
    (h : Partitions s D) (e : ι ≃ κ) :
    Partitions s (fun k => D (e.symm k)) := by
  constructor
  · intro k x hx
    exact h.1 (e.symm k) hx
  · intro x hx
    obtain ⟨i, hi, hu⟩ := h.2 x hx
    refine ⟨e i, ?_, ?_⟩
    · change x ∈ D (e.symm (e i))
      simpa only [Equiv.symm_apply_apply] using hi
    · intro k hk
      have hk' : e.symm k = i := hu (e.symm k) hk
      simpa only [Equiv.apply_symm_apply] using congrArg (fun t => e t) hk'

theorem join_pieces {n : ℕ} {ι : Type*} [Finite ι] {X s : Set (NPoint n)}
    {D : ι → Set (NPoint n)} (h : Partitions s D) (hd : ∀ i, HasPieces X (D i)) :
    HasPieces X s := by
  classical
  unfold HasPieces at hd
  choose m P hpart hfit using hd
  let Q : (Σ i : ι, Fin (m i)) → ConePiece n := fun p => P p.1 p.2
  have hp : Partitions s (fun p => (Q p).region (Set.Ici 0)) := by
    constructor
    · intro p x hx
      exact h.1 p.1 ((hpart p.1).1 p.2 hx)
    · intro x hx
      obtain ⟨i, hi, hui⟩ := h.2 x hx
      obtain ⟨j, hj, huj⟩ := (hpart i).2 x hi
      refine ⟨⟨i, j⟩, hj, ?_⟩
      rintro ⟨i', j'⟩ hj'
      have hi' : i' = i := hui i' ((hpart i').1 j' hj')
      subst i'
      rw [huj j' hj']
  letI : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin (Σ i : ι, Fin (m i))
  refine ⟨Fintype.card (Σ i : ι, Fin (m i)), fun k => Q (e.symm k),
    b1_reindex hp e, ?_⟩
  intro k
  exact hfit (e.symm k).1 (e.symm k).2

theorem one_piece {n : ℕ} {X : Set (NPoint n)} {P : ConePiece n} (h : Fits X P) :
    HasPieces X (P.region (Set.Ici 0)) := by
  refine ⟨1, fun _ => P, ?_, fun _ => h⟩
  constructor
  · intro i x hx
    exact hx
  · intro x hx
    exact ⟨0, hx, fun i _ => Subsingleton.elim i 0⟩

theorem stable_sub {n M : ℕ} {X s t : Set (NPoint n)} (hs : StableOn X M s)
    (ht : t ⊆ s) : StableOn X M t := by
  intro x hx y hy
  exact hs x (ht hx) y (ht hy)

-- BATCH 2: First failing row and iterated lattice slicing (950 lines)

def Rows.ineqCount {n : ℕ} (R : Rows n) : ℕ :=
  (Finset.univ.filter (fun j => R.IsEquation j = false)).card

def Rows.CutKey {n : ℕ} (R : Rows n) (c : NPoint n) :=
  Σ j : {i : Fin R.count // R.IsEquation i = false},
    Fin ((R.bound j.val - evalN (R.normal j.val) c).toNat)

def Rows.child {n : ℕ} (R : Rows n) (c : NPoint n) (p : R.CutKey c) : Rows n where
  count := R.count
  normal := R.normal
  IsEquation := fun l => R.IsEquation l || decide (l = p.1.val)
  bound := fun l =>
    if l = p.1.val then evalN (R.normal l) c + 1 + (p.2.val : ℤ)
    else if l < p.1.val ∧ R.IsEquation l = false then evalN (R.normal l) c
    else R.bound l

def Rows.blocks {n : ℕ} (R : Rows n) (c : NPoint n) :
    Option (R.CutKey c) → Set (NPoint n)
  | none => R.atApex c
  | some p => (R.child c p).lattice

private theorem b2_eval_offset {n : ℕ} (a : ZRow n) (c x : NPoint n) :
    evalQ a (offset c x) = (evalN a x : ℚ) - (evalN a c : ℚ) := by
  simp only [evalQ, offset, Pi.sub_apply, asRat, evalN, mul_sub,
    Finset.sum_sub_distrib, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

private theorem b2_apex_mem {n : ℕ} (R : Rows n) (c : NPoint n)
    (hc : c ∈ R.lattice) (x : NPoint n) :
    x ∈ R.atApex c ↔ x ∈ R.lattice ∧
      ∀ j, R.IsEquation j = false → evalN (R.normal j) x ≤ evalN (R.normal j) c := by
  have hform : x ∈ R.atApex c ↔
      ∀ j, if R.IsEquation j = true then evalN (R.normal j) x = evalN (R.normal j) c
           else evalN (R.normal j) x ≤ evalN (R.normal j) c := by
    change (∀ j, if R.IsEquation j = true then evalQ (R.normal j) (offset c x) = 0
                 else evalQ (R.normal j) (offset c x) ≤ 0) ↔ _
    apply forall_congr'
    intro j
    cases he : R.IsEquation j <;>
      simp [he, b2_eval_offset, sub_eq_zero, sub_nonpos]
  rw [hform]
  constructor
  · intro h
    constructor
    · intro j
      have hj := h j
      have hb := hc j
      cases he : R.IsEquation j <;> simp [he] at hj hb ⊢ <;> omega
    · intro j he
      simpa [he] using h j
  · rintro ⟨hx, hle⟩ j
    cases he : R.IsEquation j with
    | false => simpa [he] using hle j he
    | true =>
      have h₁ := hx j
      have h₂ := hc j
      simp [he] at h₁ h₂ ⊢ <;> omega

private theorem b2_child_mem {n : ℕ} (R : Rows n) (c : NPoint n)
    (hc : c ∈ R.lattice) (p : R.CutKey c) (x : NPoint n) :
    x ∈ (R.child c p).lattice ↔
      x ∈ R.lattice ∧
      evalN (R.normal p.1.val) x = evalN (R.normal p.1.val) c + 1 + (p.2.val : ℤ) ∧
      ∀ l, l < p.1.val → R.IsEquation l = false →
        evalN (R.normal l) x ≤ evalN (R.normal l) c := by
  have hj : R.IsEquation p.1.val = false := p.1.property
  have hcap : evalN (R.normal p.1.val) c + 1 + (p.2.val : ℤ) ≤ R.bound p.1.val := by
    have h : p.2.val < (R.bound p.1.val - evalN (R.normal p.1.val) c).toNat := p.2.isLt
    omega
  constructor
  · intro hx
    have ht : evalN (R.normal p.1.val) x =
        evalN (R.normal p.1.val) c + 1 + (p.2.val : ℤ) := by
      simpa [Rows.child] using hx p.1.val
    refine ⟨?_, ht, ?_⟩
    · intro l
      by_cases hl : l = p.1.val
      · subst l
        simpa [hj] using ht.trans_le hcap
      · have hlx := hx l
        by_cases he : l < p.1.val ∧ R.IsEquation l = false
        · have hb := hc l
          simp [Rows.child, hl, he.1, he.2] at hlx
          simp [he.2] at hb ⊢
          exact le_trans hlx hb
        · simpa [Rows.child, hl, he] using hlx
    · intro l hl he
      simpa [Rows.child, ne_of_lt hl, hl, he] using hx l
  · rintro ⟨hx, ht, hprev⟩ (l : Fin R.count)
    by_cases hl : l = p.1.val
    · subst l
      simpa [Rows.child] using ht
    · by_cases he : l < p.1.val ∧ R.IsEquation l = false
      · simpa [Rows.child, hl, he.1, he.2] using hprev l he.1 he.2
      · simpa [Rows.child, hl, he] using hx l

private theorem b2_find_child {n : ℕ} (R : Rows n) (c : NPoint n)
    (hc : c ∈ R.lattice) (x : NPoint n) (hx : x ∈ R.lattice)
    (ha : x ∉ R.atApex c) : ∃ p : R.CutKey c, x ∈ (R.child c p).lattice := by
  classical
  let F : Finset (Fin R.count) := Finset.univ.filter fun j =>
    R.IsEquation j = false ∧ evalN (R.normal j) c < evalN (R.normal j) x
  have hF : F.Nonempty := by
    by_contra hn
    apply ha
    refine (b2_apex_mem R c hc x).2 ⟨hx, ?_⟩
    intro l he
    by_contra hle
    have hl : l ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, lt_of_not_ge hle⟩
    exact hn ⟨l, hl⟩
  let j := F.min' hF
  -- CHECK: Finset.min'_mem
  have hjF : j ∈ F := Finset.min'_mem F hF
  have hj : R.IsEquation j = false ∧ evalN (R.normal j) c < evalN (R.normal j) x :=
    (Finset.mem_filter.mp hjF).2
  have hgt := hj.2
  have hb : evalN (R.normal j) x ≤ R.bound j := by simpa [hj.1] using hx j
  let d := (evalN (R.normal j) x - evalN (R.normal j) c - 1).toNat
  have hd : d < (R.bound j - evalN (R.normal j) c).toNat := by
    dsimp only [d]
    omega
  let p : R.CutKey c := ⟨⟨j, hj.1⟩, ⟨d, hd⟩⟩
  refine ⟨p, (b2_child_mem R c hc p x).2 ⟨hx, ?_, ?_⟩⟩
  · change evalN (R.normal j) x = evalN (R.normal j) c + 1 + (d : ℤ)
    dsimp only [d]
    omega
  · intro l hl he
    change l < j at hl
    by_contra hle
    have hmem : l ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, lt_of_not_ge hle⟩
    -- CHECK: Finset.min'_le
    exact (not_le_of_gt hl) (Finset.min'_le F l hmem)

private theorem b2_key_ext {n : ℕ} (R : Rows n) (c : NPoint n) (p q : R.CutKey c)
    (hj : p.1.val = q.1.val) (hd : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨⟨j, hj₁⟩, s⟩
  rcases q with ⟨⟨l, hj₂⟩, t⟩
  change j = l at hj
  subst l
  have hst : s = t := Fin.ext hd
  cases hst
  rfl

private theorem b2_child_unique {n : ℕ} (R : Rows n) (c : NPoint n)
    (hc : c ∈ R.lattice) (x : NPoint n) (p q : R.CutKey c)
    (hp : x ∈ (R.child c p).lattice) (hq : x ∈ (R.child c q).lattice) : p = q := by
  obtain ⟨_, vp, ep⟩ := (b2_child_mem R c hc p x).1 hp
  obtain ⟨_, vq, eqr⟩ := (b2_child_mem R c hc q x).1 hq
  have hj : p.1.val = q.1.val := by
    rcases lt_trichotomy p.1.val q.1.val with h | h | h
    · have hle := eqr p.1.val h p.1.property
      exfalso
      omega
    · exact h
    · have hle := ep q.1.val h q.1.property
      exfalso
      omega
  have hex : evalN (R.normal p.1.val) x = evalN (R.normal q.1.val) x :=
    congrArg (fun j => evalN (R.normal j) x) hj
  have hec : evalN (R.normal p.1.val) c = evalN (R.normal q.1.val) c :=
    congrArg (fun j => evalN (R.normal j) c) hj
  exact b2_key_ext R c p q hj (by omega)

private theorem b2_count_lt {n : ℕ} (R : Rows n) (c : NPoint n) (p : R.CutKey c) :
    (R.child c p).ineqCount < R.ineqCount := by
  change (Finset.univ.filter (fun j : Fin R.count =>
    (R.IsEquation j || decide (j = p.1.val)) = false)).card <
    (Finset.univ.filter (fun j : Fin R.count => R.IsEquation j = false)).card
  apply Finset.card_lt_card
  apply Finset.ssubset_def.mpr
  constructor
  · intro j hj
    have he : (R.IsEquation j || decide (j = p.1.val)) = false :=
      (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases h : R.IsEquation j with
    | false => rfl
    | true => simp [h] at he
  · intro h
    have hm : p.1.val ∈ Finset.univ.filter (fun j : Fin R.count => R.IsEquation j = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.property⟩
    have he : (R.IsEquation p.1.val || decide (p.1.val = p.1.val)) = false :=
      (Finset.mem_filter.mp (h hm)).2
    simp at he

theorem slice_step {n : ℕ} (R : Rows n) (c : NPoint n) (hc : c ∈ R.lattice) :
    Partitions R.lattice (R.blocks c) ∧
    ∀ p : R.CutKey c, (R.child c p).ineqCount < R.ineqCount ∧
      (R.child c p).cone = (R.face {p.1.val}).cone := by
  classical
  constructor
  · constructor
    · intro i x hx
      cases i with
      | none => exact ((b2_apex_mem R c hc x).1 hx).1
      | some p => exact ((b2_child_mem R c hc p x).1 hx).1
    · intro x hx
      by_cases ha : x ∈ R.atApex c
      · refine ⟨none, ha, ?_⟩
        intro i hi
        cases i with
        | none => rfl
        | some p =>
          have hle := ((b2_apex_mem R c hc x).1 ha).2 p.1.val p.1.property
          have ht := ((b2_child_mem R c hc p x).1 hi).2.1
          exfalso
          omega
      · obtain ⟨p, hp⟩ := b2_find_child R c hc x hx ha
        refine ⟨some p, hp, ?_⟩
        intro i hi
        cases i with
        | none => exact (ha hi).elim
        | some q => exact congrArg some (b2_child_unique R c hc x q p hi hp)
  · intro p
    refine ⟨b2_count_lt R c p, ?_⟩
    simp [Rows.cone, Rows.child, Rows.face]

-- The mask records all rows made tight along the path, in the original numbering.
private def b2_tiled {n : ℕ} (R : Rows n) (s : Set (NPoint n)) : Prop :=
  ∃ (m : ℕ) (c : Fin m → NPoint n) (J : Fin m → Finset (Fin R.count)),
    Partitions s (fun i => (R.face (J i)).atApex (c i))

private theorem b2_join {n : ℕ} (R : Rows n) {ι : Type*} [Fintype ι]
    {s : Set (NPoint n)} {D : ι → Set (NPoint n)}
    (hp : Partitions s D) (ht : ∀ i, b2_tiled R (D i)) : b2_tiled R s := by
  classical
  unfold b2_tiled at ht ⊢
  choose m c J h using ht
  let B : (Σ i : ι, Fin (m i)) → Set (NPoint n) :=
    fun u => (R.face (J u.1 u.2)).atApex (c u.1 u.2)
  have hB : Partitions s B := by
    constructor
    · intro u x hx
      exact hp.1 u.1 ((h u.1).1 u.2 hx)
    · intro x hx
      obtain ⟨i, hi, hui⟩ := hp.2 x hx
      obtain ⟨k, hk, huk⟩ := (h i).2 x hi
      refine ⟨⟨i, k⟩, hk, ?_⟩
      rintro ⟨j, l⟩ hl
      have he : j = i := hui j ((h j).1 l hl)
      subst j
      have hlk : l = k := huk l hl
      cases hlk
      rfl
  -- CHECK: Fintype.equivFin
  let e := Fintype.equivFin (Σ i : ι, Fin (m i))
  refine ⟨Fintype.card (Σ i : ι, Fin (m i)),
    fun k => c (e.symm k).1 (e.symm k).2,
    fun k => J (e.symm k).1 (e.symm k).2, ?_⟩
  change Partitions s (fun k => B (e.symm k))
  constructor
  · intro k
    exact hB.1 (e.symm k)
  · intro x hx
    obtain ⟨u, hu, huniq⟩ := hB.2 x hx
    refine ⟨e u, ?_, ?_⟩
    · change x ∈ B (e.symm (e u))
      simpa only [e.symm_apply_apply] using hu
    · intro k hk
      have he : e.symm k = u := huniq (e.symm k) hk
      simpa only [e.apply_symm_apply] using congrArg (fun v => e v) he

private theorem b2_child_mask {n : ℕ} (R : Rows n) (c : NPoint n) (p : R.CutKey c)
    (J : Finset (Fin R.count)) (d : NPoint n) :
    ((R.child c p).face J).atApex d = (R.face (insert p.1.val J)).atApex d := by
  let make (f : Fin R.count → Bool) : Rows n :=
    { count := R.count, normal := R.normal, bound := fun _ => 0, IsEquation := f }
  have he : ((R.child c p).face J).IsEquation = (R.face (insert p.1.val J)).IsEquation := by
    refine funext fun (l : Fin R.count) => ?_
    by_cases hl : l = p.1.val <;> by_cases hm : l ∈ J <;>
      simp [Rows.face, Rows.child, Finset.mem_insert, hl, hm]
  exact congrArg (fun f => (make f).atApex d) he

theorem slice_partition {n : ℕ} (R : Rows n) (ho : R.HasOrthant) :
    ∃ (m : ℕ) (c : Fin m → NPoint n) (J : Fin m → Finset (Fin R.count)),
      Partitions R.lattice (fun i => (R.face (J i)).atApex (c i)) := by
  classical
  suffices H : ∀ (k : ℕ) (S : Rows n), S.HasOrthant → S.ineqCount ≤ k →
      b2_tiled S S.lattice from H _ R ho le_rfl
  intro k
  induction k using Nat.strong_induction_on
  rename_i k ih
  intro S hs hk
  by_cases hn : S.lattice.Nonempty
  · obtain ⟨c, hc⟩ := hn
    obtain ⟨hb, hcut⟩ := slice_step S c hc
    letI : Fintype (S.CutKey c) := by
      unfold Rows.CutKey
      infer_instance
    refine b2_join S hb ?_
    intro o
    cases o with
    | none =>
      have he : (S.face ∅).atApex c = S.blocks c none := by
        simp [Rows.blocks, Rows.atApex, Rows.cone, Rows.face]
      refine ⟨1, fun _ => c, fun _ => ∅, ?_⟩
      change Partitions (S.blocks c none) (fun _ : Fin 1 => (S.face ∅).atApex c)
      rw [he]
      constructor
      · intro i x hx
        exact hx
      · intro x hx
        exact ⟨0, hx, fun i _ => Subsingleton.elim i 0⟩
    | some p =>
      have hlt : (S.child c p).ineqCount < k := lt_of_lt_of_le (hcut p).1 hk
      have hs' : (S.child c p).HasOrthant := hs
      obtain ⟨m, d, J, hJ⟩ := ih (S.child c p).ineqCount hlt (S.child c p) hs' le_rfl
      refine ⟨m, d, fun i => insert p.1.val (J i), ?_⟩
      have hfun : (fun i => ((S.child c p).face (J i)).atApex (d i)) =
          (fun i => (S.face (insert p.1.val (J i))).atApex (d i)) :=
        funext fun i => b2_child_mask S c p (J i) (d i)
      rw [hfun] at hJ
      exact hJ
  · refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    constructor
    · intro i
      exact Fin.elim0 i
    · intro x hx
      exact (hn ⟨x, hx⟩).elim

-- BATCH 3: Integral representatives and unique rational peeling (550 lines)

def Rows.tight {n : ℕ} (R : Rows n) (y : QPoint n) : Finset (Fin R.count) :=
  Finset.univ.filter (fun j => evalQ (R.normal j) y = 0)

def Rows.stratum {n : ℕ} (R : Rows n) (J : Finset (Fin R.count)) : Set (QPoint n) :=
  {y | y ∈ R.cone ∧ R.tight y = J}

def Rows.deeper {n : ℕ} (R : Rows n) (J : Finset (Fin R.count)) : Set (QPoint n) :=
  {z | z ∈ R.cone ∧ J < R.tight z}

private theorem b3_mem_tight {n : ℕ} (R : Rows n) (y : QPoint n) (j : Fin R.count) :
    j ∈ R.tight y ↔ evalQ (R.normal j) y = 0 := by
  simp [Rows.tight]

private theorem b3_eval_negCoord {n : ℕ} (i : Fin n) (y : QPoint n) :
    evalQ (negCoord i) y = -(y i) := by
  classical
  unfold evalQ
  calc
    _ = (negCoord i i : ℚ) * y i :=
      Finset.sum_eq_single_of_mem (f := fun j => (negCoord i j : ℚ) * y j)
        i (Finset.mem_univ i) (by
          intro j _ hj
          simp [negCoord, hj])
    _ = _ := by simp [negCoord]

theorem all_tight_stratum {n : ℕ} (R : Rows n) (ho : R.HasOrthant) :
    R.stratum Finset.univ = {0} := by
  classical
  apply Set.ext
  intro y
  change (y ∈ R.cone ∧ R.tight y = Finset.univ) ↔ y = 0
  constructor
  · intro hy
    funext i
    obtain ⟨j, hj⟩ := ho i
    have hm : j ∈ R.tight y := by
      simpa only [hy.2] using Finset.mem_univ j
    have hz := (b3_mem_tight R y j).mp hm
    rw [hj, b3_eval_negCoord] at hz
    change y i = 0
    linarith only [hz]
  · rintro rfl
    have hz (j : Fin R.count) : evalQ (R.normal j) 0 = 0 := by
      simp [evalQ]
    constructor
    · intro j
      by_cases he : R.IsEquation j = true <;> simp [he, hz]
    · apply Finset.ext
      intro j
      simp [b3_mem_tight, hz]

private theorem b3_eval_le {n : ℕ} {R : Rows n} {u : QPoint n}
    (hu : u ∈ R.cone) (j : Fin R.count) : evalQ (R.normal j) u ≤ 0 := by
  have h := hu j
  by_cases he : R.IsEquation j = true
  · rw [if_pos he] at h
    exact le_of_eq h
  · simpa only [if_neg he] using h

private theorem b3_zero_iff {n : ℕ} {R : Rows n} {J : Finset (Fin R.count)}
    {u : QPoint n} (hu : u ∈ R.stratum J) (j : Fin R.count) :
    evalQ (R.normal j) u = 0 ↔ j ∈ J := by
  simpa only [hu.2] using (b3_mem_tight R u j).symm

private theorem b3_strict {n : ℕ} {R : Rows n} {J : Finset (Fin R.count)}
    {u : QPoint n} (hu : u ∈ R.stratum J) {j : Fin R.count} (hj : j ∉ J) :
    evalQ (R.normal j) u < 0 :=
  lt_of_le_of_ne (b3_eval_le hu.1 j) (fun h => hj ((b3_zero_iff hu j).mp h))

private theorem b3_cone_of_signs {n : ℕ} {R : Rows n} {J : Finset (Fin R.count)}
    {u v : QPoint n} (hu : u ∈ R.stratum J)
    (ht : ∀ j ∈ J, evalQ (R.normal j) v = 0)
    (hl : ∀ j, j ∉ J → evalQ (R.normal j) v ≤ 0) : v ∈ R.cone := by
  intro j
  by_cases he : R.IsEquation j = true
  · rw [if_pos he]
    apply ht j
    apply (b3_zero_iff hu j).mp
    have h := hu.1 j
    simpa only [if_pos he] using h
  · rw [if_neg he]
    by_cases hj : j ∈ J
    · exact le_of_eq (ht j hj)
    · exact hl j hj

private theorem b3_stratum_of_signs {n : ℕ} {R : Rows n} {J : Finset (Fin R.count)}
    {u v : QPoint n} (hu : u ∈ R.stratum J)
    (ht : ∀ j ∈ J, evalQ (R.normal j) v = 0)
    (hl : ∀ j, j ∉ J → evalQ (R.normal j) v < 0) : v ∈ R.stratum J := by
  refine ⟨b3_cone_of_signs hu ht (fun j hj => (hl j hj).le), ?_⟩
  apply Finset.ext
  intro j
  rw [b3_mem_tight]
  constructor
  · intro h
    by_contra hj
    exact (hl j hj).ne h
  · exact ht j

private theorem b3_eval_smul {n : ℕ} (a : ZRow n) (s : ℚ) (u : QPoint n) :
    evalQ a (s • u) = s * evalQ a u := by
  unfold evalQ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (a i : ℚ) * (s * u i) = s * ((a i : ℚ) * u i)
  ring

private theorem b3_eval_sub {n : ℕ} (a : ZRow n) (u v : QPoint n) :
    evalQ a (u - v) = evalQ a u - evalQ a v := by
  simp only [evalQ, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem b3_eval_add {n : ℕ} (a : ZRow n) (u v : QPoint n) :
    evalQ a (u + v) = evalQ a u + evalQ a v := by
  simp only [evalQ, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem b3_clear_den {n : ℕ} (u : QPoint n) (hu : ∀ i, 0 ≤ u i) :
    ∃ (s : ℚ) (d : NPoint n), 0 < s ∧ asRat d = s • u := by
  classical
  let D : ℕ := ∏ i, (u i).den
  have hD : 0 < D := by
    unfold D
    exact Finset.prod_pos fun i _ => (u i).den_pos
  have aux (i : Fin n) : ∃ k : ℕ, (k : ℚ) = (D : ℚ) * u i := by
    have hdiv : (u i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j : Fin n => (u j).den) (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := hdiv
    -- CHECK: Rat.num_nonneg
    have hnum : 0 ≤ (u i).num := Rat.num_nonneg.mpr (hu i)
    have hcast : ((u i).num.toNat : ℚ) = ((u i).num : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg hnum)
    refine ⟨m * (u i).num.toNat, ?_⟩
    rw [hm]
    simp only [Nat.cast_mul]
    -- CHECK: Rat.den_mul_eq_num
    rw [hcast, ← Rat.den_mul_eq_num (u i)]
    ring
  choose d hd using aux
  exact ⟨(D : ℚ), d, by exact_mod_cast hD, funext fun i => hd i⟩

private theorem b3_integral {n : ℕ} (R : Rows n) (ho : R.HasOrthant)
    {J : Finset (Fin R.count)} {u : QPoint n} (hu : u ∈ R.stratum J) :
    ∃ d : NPoint n, asRat d ∈ R.stratum J := by
  have hn (i : Fin n) : 0 ≤ u i := by
    obtain ⟨j, hj⟩ := ho i
    have h := b3_eval_le hu.1 j
    rw [hj, b3_eval_negCoord] at h
    linarith only [h]
  obtain ⟨s, d, hs, hd⟩ := b3_clear_den u hn
  refine ⟨d, ?_⟩
  rw [hd]
  apply b3_stratum_of_signs hu
  · intro j hj
    rw [b3_eval_smul, (b3_zero_iff hu j).mpr hj, mul_zero]
  · intro j hj
    rw [b3_eval_smul]
    exact mul_neg_of_pos_of_neg hs (b3_strict hu hj)

private theorem b3_peel {n : ℕ} {R : Rows n} {J : Finset (Fin R.count)}
    (hJ : J ≠ Finset.univ) {v y : QPoint n}
    (hv : v ∈ R.stratum J) (hy : y ∈ R.stratum J) :
    ∃! s : ℚ, 0 < s ∧ y - s • v ∈ R.deeper J := by
  classical
  let K := Finset.univ.filter (fun j : Fin R.count => j ∉ J)
  have hK (j : Fin R.count) : j ∈ K ↔ j ∉ J := by simp [K]
  have hn : K.Nonempty := by
    have hlt : J < Finset.univ := lt_of_le_of_ne (Finset.subset_univ J) hJ
    -- CHECK: Finset.exists_of_ssubset
    obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hlt
    exact ⟨j, (hK j).mpr hj⟩
  let f (j : Fin R.count) := evalQ (R.normal j) y / evalQ (R.normal j) v
  have hz (t : ℚ) (j : Fin R.count) (hj : j ∈ J) :
      evalQ (R.normal j) (y - t • v) = 0 := by
    simp only [b3_eval_sub, b3_eval_smul, (b3_zero_iff hy j).mpr hj,
      (b3_zero_iff hv j).mpr hj, mul_zero, sub_zero]
  have hle (t : ℚ) (j : Fin R.count) (hj : j ∉ J) :
      evalQ (R.normal j) (y - t • v) ≤ 0 ↔ t ≤ f j := by
    rw [b3_eval_sub, b3_eval_smul, sub_nonpos]
    exact (le_div_iff_of_neg (b3_strict hv hj)).symm
  have heq (t : ℚ) (j : Fin R.count) (hj : j ∉ J) :
      evalQ (R.normal j) (y - t • v) = 0 ↔ t = f j := by
    simp only [f, b3_eval_sub, b3_eval_smul, sub_eq_zero,
      eq_div_iff (b3_strict hv hj).ne]
    exact eq_comm
  -- CHECK: Finset.exists_min_image
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image K f hn
  have hout : i ∉ J := (hK i).mp hi
  have hp : 0 < f i := div_pos_of_neg_of_neg (b3_strict hy hout) (b3_strict hv hout)
  refine ⟨f i, ⟨hp, ?_⟩, ?_⟩
  · constructor
    · exact b3_cone_of_signs hy (hz (f i)) (fun j hj =>
        (hle (f i) j hj).mpr (hmin j ((hK j).mpr hj)))
    · apply lt_of_le_not_ge
      · intro j hj
        exact (b3_mem_tight R _ j).mpr (hz (f i) j hj)
      · intro hback
        have hiZ : i ∈ R.tight (y - f i • v) :=
          (b3_mem_tight R _ i).mpr ((heq (f i) i hout).mpr rfl)
        exact hout (hback hiZ)
  · intro t ht
    have hc : y - t • v ∈ R.cone := ht.2.1
    have hlt : J < R.tight (y - t • v) := ht.2.2
    apply le_antisymm
    · exact (hle t i hout).mp (b3_eval_le hc i)
    · obtain ⟨j, hj, hj'⟩ := Finset.exists_of_ssubset hlt
      have htj : t = f j := (heq t j hj').mp ((b3_mem_tight R _ j).mp hj)
      exact (hmin j ((hK j).mpr hj')).trans (le_of_eq htj.symm)

theorem peel_stratum {n : ℕ} (R : Rows n) (ho : R.HasOrthant)
    (J : Finset (Fin R.count)) (hj : J ≠ Finset.univ) (hne : (R.stratum J).Nonempty) :
    ∃ d : NPoint n, asRat d ∈ R.stratum J ∧
      (∀ y ∈ R.stratum J, ∃! s : ℚ, 0 < s ∧ y - s • asRat d ∈ R.deeper J) ∧
      ∀ z ∈ R.deeper J, ∀ s : ℚ, 0 < s → s • asRat d + z ∈ R.stratum J := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨d, hd⟩ := b3_integral R ho hu
  refine ⟨d, hd, ?_, ?_⟩
  · intro y hy
    exact b3_peel hj hd hy
  · intro z hz s hs
    apply b3_stratum_of_signs hd
    · intro j hmem
      have hsub : J ≤ R.tight z := hz.2.le
      have hzj := (b3_mem_tight R z j).mp (hsub hmem)
      simp only [b3_eval_add, b3_eval_smul, (b3_zero_iff hd j).mpr hmem,
        hzj, mul_zero, add_zero]
    · intro j hnot
      rw [b3_eval_add, b3_eval_smul]
      exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hs (b3_strict hd hnot))
        (b3_eval_le hz.1 j)

-- BATCH 4: Finite tight chains and independent positive sectors (900 lines)

private def b4_split {n : ℕ} (S : Set (QPoint n))
    (P : SimpleRays n → Prop) : Prop :=
  ∃ (k : ℕ) (u : Fin k → SimpleRays n),
    Partitions S (fun i => (u i).hull (Set.Ioi 0)) ∧ ∀ i, P (u i)

private def b4_vanish {n : ℕ} (R : Rows n) (J : Finset (Fin R.count))
    (u : SimpleRays n) : Prop :=
  ∀ l ∈ J, ∀ b : Fin u.count, evalQ (R.normal l) (asRat (u.ray b)) = 0

private theorem b4_number {n : ℕ} {ι : Type*} [Fintype ι] {S : Set (QPoint n)}
    (P : SimpleRays n → Prop) (u : ι → SimpleRays n) (hu : ∀ i, P (u i))
    (h : Partitions S (fun i => (u i).hull (Set.Ioi 0))) : b4_split S P := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => u (e.symm j), ?_, fun j => hu (e.symm j)⟩
  constructor
  · intro j
    exact h.1 (e.symm j)
  · intro y hy
    obtain ⟨i, hi, huniq⟩ := h.2 y hy
    refine ⟨e i, ?_, ?_⟩
    · change y ∈ (u (e.symm (e i))).hull (Set.Ioi 0)
      rw [e.symm_apply_apply]
      exact hi
    · intro j hj
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact huniq (e.symm j) hj

private theorem b4_sigma {α ι : Type*} {κ : ι → Type*} {S : Set α}
    {A : ι → Set α} (B : (i : ι) → κ i → Set α) (hA : Partitions S A)
    (hB : ∀ i, Partitions (A i) (B i)) :
    Partitions S (fun p : Sigma κ => B p.1 p.2) := by
  constructor
  · intro p x hx
    exact hA.1 p.1 ((hB p.1).1 p.2 hx)
  · intro x hx
    obtain ⟨i, hi, hui⟩ := hA.2 x hx
    obtain ⟨j, hj, huj⟩ := (hB i).2 x hi
    refine ⟨⟨i, j⟩, hj, ?_⟩
    rintro ⟨i', j'⟩ hj'
    change x ∈ B i' j' at hj'
    have he : i' = i := hui i' ((hB i').1 j' hj')
    subst i'
    exact congrArg (fun t : κ i => (⟨i, t⟩ : Sigma κ)) (huj j' hj')

private def b4_row {n : ℕ} (a : ZRow n) : QPoint n →ₗ[ℚ] ℚ where
  toFun := evalQ a
  map_add' x y := by
    change (∑ i, (a i : ℚ) * (x i + y i)) =
      (∑ i, (a i : ℚ) * x i) + ∑ i, (a i : ℚ) * y i
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ i, (a i : ℚ) * (c * x i)) = c * ∑ i, (a i : ℚ) * x i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem b4_cons_formula {n m : ℕ} (d : NPoint n) (w : Fin m → NPoint n)
    (y : QPoint n) :
    (∃ t : Fin (m + 1) → ℚ, (∀ b, 0 < t b) ∧ ∀ i, y i =
      ∑ b, t b * (Fin.cons (α := fun _ => NPoint n) d w b i : ℚ)) ↔
    ∃ s : ℚ, 0 < s ∧ ∃ t : Fin m → ℚ, (∀ b, 0 < t b) ∧
      ∀ i, (y - s • asRat d) i = ∑ b, t b * (w b i : ℚ) := by
  constructor
  · rintro ⟨t, ht, he⟩
    refine ⟨t 0, ht 0, fun b => t b.succ, fun b => ht b.succ, ?_⟩
    intro i
    have hi := he i
    rw [Fin.sum_univ_succ] at hi
    simp only [Fin.cons_zero, Fin.cons_succ] at hi
    change y i - t 0 * (d i : ℚ) = ∑ b : Fin m, t b.succ * (w b i : ℚ)
    linarith only [hi]
  · rintro ⟨s, hs, t, ht, he⟩
    refine ⟨Fin.cons (α := fun _ => ℚ) s t, ?_, ?_⟩
    · intro b
      cases b using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hs
      | succ b => simpa only [Fin.cons_succ] using ht b
    · intro i
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hi := he i
      change y i - s * (d i : ℚ) = ∑ b, t b * (w b i : ℚ) at hi
      linarith only [hi]

private theorem b4_extend {n : ℕ} (R : Rows n) (J K : Finset (Fin R.count))
    (hJK : J < K) (d : NPoint n) (hd : R.tight (asRat d) = J)
    (u : SimpleRays n) (hu : b4_vanish R K u) :
    ∃ v : SimpleRays n, b4_vanish R J v ∧
      ∀ y, y ∈ v.hull (Set.Ioi 0) ↔
        ∃ s : ℚ, 0 < s ∧ y - s • asRat d ∈ u.hull (Set.Ioi 0) := by
  classical
  obtain ⟨l, hlK, hlJ⟩ := Finset.exists_of_ssubset hJK
  let F := b4_row (R.normal l)
  have hspan : Submodule.span ℚ (Set.range (fun b => asRat (u.ray b))) ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact hu l hlK b
  have hout : asRat d ∉ Submodule.span ℚ (Set.range (fun b => asRat (u.ray b))) := by
    intro hx
    have hz : asRat d ∈ F.ker := hspan hx
    change evalQ (R.normal l) (asRat d) = 0 at hz
    apply hlJ
    rw [← hd]
    simpa [Rows.tight] using hz
  let r : Fin (u.count + 1) → NPoint n := Fin.cons d u.ray
  have hr : (fun b => asRat (r b)) =
      Fin.cons (α := fun _ => QPoint n) (asRat d) (fun b => asRat (u.ray b)) := by
    funext b
    cases b using Fin.cases <;> simp only [r, Fin.cons_zero, Fin.cons_succ]
  have hind : LinearIndependent ℚ (fun b => asRat (r b)) := by
    rw [hr]
    -- CHECK: LinearIndependent.finCons
    exact u.independent.finCons hout
  have hdim : u.count + 1 ≤ n := by
    -- CHECK: LinearIndependent.fintype_card_le_finrank
    simpa only [QPoint, Module.finrank_pi, Fintype.card_fin] using
      hind.fintype_card_le_finrank
  let v : SimpleRays n := ⟨u.count + 1, hdim, r, hind⟩
  refine ⟨v, ?_, ?_⟩
  · intro j hj b
    change evalQ (R.normal j) (asRat (r b)) = 0
    cases b using Fin.cases with
    | zero =>
      have hm : j ∈ R.tight (asRat d) := by rwa [hd]
      simpa only [r, Fin.cons_zero] using
        (show evalQ (R.normal j) (asRat d) = 0 by simpa [Rows.tight] using hm)
    | succ b =>
      have hk : j ∈ K := (show J ⊆ K from hJK.le) hj
      simpa only [r, Fin.cons_succ] using hu j hk b
  · intro y
    exact b4_cons_formula d u.ray y

private theorem b4_full {n : ℕ} (R : Rows n) (ho : R.HasOrthant) :
    b4_split (R.stratum Finset.univ) (b4_vanish R Finset.univ) := by
  classical
  let u : SimpleRays n :=
    { count := 0
      le_dim := Nat.zero_le _
      ray := fun j => Fin.elim0 j
      independent := linearIndependent_empty_type }
  have hh : u.hull (Set.Ioi 0) = ({0} : Set (QPoint n)) := by
    apply Set.ext
    intro y
    constructor
    · rintro ⟨t, _, he⟩
      change y = 0
      funext i
      have hi := he i
      change y i = ∑ j : Fin 0, t j * (u.ray j i : ℚ) at hi
      change y i = 0
      simpa using hi
    · intro hy
      have he : y = 0 := hy
      subst y
      refine ⟨fun j : Fin 0 => (Fin.elim0 j : ℚ), fun j => Fin.elim0 j, ?_⟩
      intro i
      change (0 : ℚ) = ∑ j : Fin 0, (Fin.elim0 j : ℚ) * (u.ray j i : ℚ)
      simp
  refine ⟨1, fun _ => u, ?_, ?_⟩
  · change Partitions (R.stratum Finset.univ) (fun _ : Fin 1 => u.hull (Set.Ioi 0))
    rw [hh, all_tight_stratum R ho]
    constructor
    · intro _ x hx
      exact hx
    · intro x hx
      exact ⟨0, hx, fun i _ => Subsingleton.elim i 0⟩
  · intro _ _ _ j
    exact Fin.elim0 j

private theorem b4_step {n : ℕ} (R : Rows n) (ho : R.HasOrthant)
    (J : Finset (Fin R.count)) (hj : J ≠ Finset.univ) (hne : (R.stratum J).Nonempty)
    (ih : ∀ K, J < K → b4_split (R.stratum K) (b4_vanish R K)) :
    b4_split (R.stratum J) (b4_vanish R J) := by
  classical
  obtain ⟨d, hd, hpeel, hback⟩ := peel_stratum R ho J hj hne
  let L := {K : Finset (Fin R.count) // J < K}
  have hL : Partitions (R.deeper J) (fun K : L => R.stratum K.val) := by
    constructor
    · intro K z hz
      refine ⟨hz.1, ?_⟩
      rw [hz.2]
      exact K.property
    · intro z hz
      refine ⟨⟨R.tight z, hz.2⟩, ⟨hz.1, rfl⟩, ?_⟩
      intro K hK
      exact Subtype.ext hK.2.symm
  have hsmall (K : L) : b4_split (R.stratum K.val) (b4_vanish R K.val) :=
    ih K.val K.property
  unfold b4_split at hsmall
  choose k u hp hu using hsmall
  let I := (Σ K : L, Fin (k K))
  let w : I → SimpleRays n := fun p => u p.1 p.2
  have hw : Partitions (R.deeper J) (fun p => (w p).hull (Set.Ioi 0)) :=
    b4_sigma (κ := fun K : L => Fin (k K))
      (fun K b => (u K b).hull (Set.Ioi 0)) hL hp
  have hext (p : I) : ∃ v : SimpleRays n, b4_vanish R J v ∧
      ∀ y, y ∈ v.hull (Set.Ioi 0) ↔
        ∃ s : ℚ, 0 < s ∧ y - s • asRat d ∈ (w p).hull (Set.Ioi 0) :=
    b4_extend R J p.1.val p.1.property d hd.2 (w p) (hu p.1 p.2)
  choose v hv hex using hext
  refine b4_number (b4_vanish R J) v hv ?_
  constructor
  · intro p y hy
    obtain ⟨s, hs, hz⟩ := (hex p y).mp hy
    have hy' := hback _ (hw.1 p hz) s hs
    have he : s • asRat d + (y - s • asRat d) = y := by abel
    rw [he] at hy'
    exact hy'
  · intro y hy
    obtain ⟨s, hs, hus⟩ := hpeel y hy
    obtain ⟨p, hp', hup⟩ := hw.2 _ hs.2
    refine ⟨p, (hex p y).mpr ⟨s, hs.1, hp'⟩, ?_⟩
    intro q hq
    obtain ⟨t, ht, hq'⟩ := (hex q y).mp hq
    have hts : t = s := hus t ⟨ht, hw.1 q hq'⟩
    rw [hts] at hq'
    exact hup q hq'

private theorem b4_strata {n : ℕ} (R : Rows n) (ho : R.HasOrthant)
    (J : Finset (Fin R.count)) : b4_split (R.stratum J) (b4_vanish R J) := by
  classical
  have bound (K : Finset (Fin R.count)) :
      K.card ≤ (Finset.univ : Finset (Fin R.count)).card :=
    Finset.card_le_card (Finset.subset_univ K)
  -- CHECK: Finset.strongDownwardInductionOn
  refine Finset.strongDownwardInductionOn
    (p := fun K => b4_split (R.stratum K) (b4_vanish R K)) J ?_ (bound J)
  intro K ih _
  by_cases hall : K = Finset.univ
  · subst K
    exact b4_full R ho
  by_cases hne : (R.stratum K).Nonempty
  · exact b4_step R ho K hall hne (fun T hT => ih (bound T) hT)
  · refine ⟨0, fun i => Fin.elim0 i, ⟨?_, ?_⟩, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro y hy
      exact (hne ⟨y, hy⟩).elim
    · intro i
      exact Fin.elim0 i

theorem tight_chain_sectors {n : ℕ} (R : Rows n) (ho : R.HasOrthant) :
    ∃ (k : ℕ) (u : Fin k → SimpleRays n),
      Partitions R.cone (fun j => (u j).hull (Set.Ioi 0)) := by
  classical
  have hA : Partitions R.cone (fun J : Finset (Fin R.count) => R.stratum J) := by
    constructor
    · intro J y hy
      exact hy.1
    · intro y hy
      exact ⟨R.tight y, ⟨hy, rfl⟩, fun J hJ => hJ.2.symm⟩
  have h := b4_strata R ho
  unfold b4_split at h
  choose k u hp hu using h
  let I := (Σ J : Finset (Fin R.count), Fin (k J))
  let w : I → SimpleRays n := fun p => u p.1 p.2
  have hw : Partitions R.cone (fun p => (w p).hull (Set.Ioi 0)) :=
    b4_sigma (κ := fun J : Finset (Fin R.count) => Fin (k J))
      (fun J b => (u J b).hull (Set.Ioi 0)) hA hp
  obtain ⟨m, v, hv, _⟩ := b4_number (fun _ => True) w (fun _ => True.intro) hw
  exact ⟨m, v, hv⟩

-- BATCH 5: Dual coordinate rows and generators of sliced faces (850 lines)

private def b5_synth {n : ℕ} (u : SimpleRays n) :
    QPoint u.count →ₗ[ℚ] QPoint n where
  toFun t := ∑ j, t j • asRat (u.ray j)
  map_add' a b := by
    change (∑ j, (a j + b j) • asRat (u.ray j)) =
      (∑ j, a j • asRat (u.ray j)) + ∑ j, b j • asRat (u.ray j)
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' a b := by
    change (∑ j, (a * b j) • asRat (u.ray j)) =
      a • (∑ j, b j • asRat (u.ray j))
    simp only [Finset.smul_sum, smul_smul]

private theorem b5_synth_apply {n : ℕ} (u : SimpleRays n)
    (t : QPoint u.count) (i : Fin n) :
    b5_synth u t i = ∑ j, t j * (u.ray j i : ℚ) := by
  change (∑ j, t j • asRat (u.ray j)) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, asRat]

private theorem b5_integral_form {n : ℕ} (f : QPoint n →ₗ[ℚ] ℚ) :
    ∃ (a : ZRow n) (d : ℚ), 0 < d ∧ ∀ y, evalQ a y = d * f y := by
  classical
  let w (i : Fin n) : ℚ := f (fun k => if i = k then 1 else 0)
  have hf (y : QPoint n) : f y = ∑ i, y i * w i := by
    -- CHECK: LinearMap.pi_apply_eq_sum_univ
    simpa only [w, smul_eq_mul] using LinearMap.pi_apply_eq_sum_univ f y
  let D : ℕ := ∏ i : Fin n, (w i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (w i).pos
  have hw (i : Fin n) : ∃ z : ℤ, (z : ℚ) = (D : ℚ) * w i := by
    have hdiv : (w i).den ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨(k : ℤ) * (w i).num, ?_⟩
    rw [hk]
    push_cast
    calc
      _ = (k : ℚ) * (((w i).den : ℚ) * w i) := by rw [Rat.den_mul_eq_num]
      _ = _ := by ring
  choose a ha using hw
  refine ⟨a, (D : ℚ), by exact_mod_cast hD, ?_⟩
  intro y
  rw [hf y, Finset.mul_sum]
  unfold evalQ
  apply Finset.sum_congr rfl
  intro i _
  rw [ha i]
  ring

private theorem b5_offset_eval {n : ℕ} (a : ZRow n) (c x : NPoint n) :
    evalQ a (offset c x) = (evalN a x : ℚ) - (evalN a c : ℚ) := by
  simp [evalQ, evalN, offset, asRat, mul_sub, Finset.sum_sub_distrib]

private theorem b5_shift_lt {n : ℕ} (a : ZRow n) (x c : NPoint n) :
    evalN a x ≤ evalN a c - 1 ↔ evalQ a (offset c x) < 0 := by
  rw [b5_offset_eval, sub_neg]
  norm_cast <;> omega

private theorem b5_shift_eq {n : ℕ} (a : ZRow n) (x c : NPoint n) :
    evalN a x = evalN a c ↔ evalQ a (offset c x) = 0 := by
  rw [b5_offset_eval, sub_eq_zero]
  norm_cast

private theorem b5_negN {n : ℕ} (i : Fin n) (x : NPoint n) :
    evalN (negCoord i) x = -(x i : ℤ) := by
  classical
  unfold evalN
  rw [Finset.sum_eq_single i]
  · simp [negCoord]
  · intro j _ hji
    simp [negCoord, hji]
  · simp

private theorem b5_negQ {n : ℕ} (i : Fin n) (y : QPoint n) :
    evalQ (negCoord i) y = -y i := by
  classical
  unfold evalQ
  rw [Finset.sum_eq_single i]
  · simp [negCoord]
  · intro j _ hji
    simp [negCoord, hji]
  · simp

private theorem b5_enum_all {α β : Type*} (e : α ≃ β) (P : α → Prop) :
    (∀ j, P (e.symm j)) ↔ ∀ i, P i := by
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (e i)
  · intro h j
    exact h _

private theorem b5_pack {n p q : ℕ} (c : NPoint n)
    (a : Fin p → ZRow n) (b : Fin q → ZRow n) :
    ∃ T : Rows n, T.HasOrthant ∧
      (∀ x, x ∈ T.lattice ↔
        (∀ j, evalQ (a j) (offset c x) < 0) ∧
        ∀ i, evalQ (b i) (offset c x) = 0) ∧
      (∀ y, y ∈ T.cone ↔
        (∀ j, evalQ (a j) y ≤ 0) ∧
        (∀ i, evalQ (b i) y = 0) ∧ ∀ i, 0 ≤ y i) := by
  classical
  let E := Fintype.equivFin (Fin p ⊕ (Fin q ⊕ Fin n))
  let row : Fin p ⊕ (Fin q ⊕ Fin n) → ZRow n :=
    Sum.elim a (Sum.elim b negCoord)
  let bd : Fin p ⊕ (Fin q ⊕ Fin n) → ℤ :=
    Sum.elim (fun j => evalN (a j) c - 1)
      (Sum.elim (fun i => evalN (b i) c) (fun _ => 0))
  let flag : Fin p ⊕ (Fin q ⊕ Fin n) → Bool :=
    Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false))
  let T : Rows n := {
    count := Fintype.card (Fin p ⊕ (Fin q ⊕ Fin n))
    normal := fun j => row (E.symm j)
    bound := fun j => bd (E.symm j)
    IsEquation := fun j => flag (E.symm j) }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i
    refine ⟨E (Sum.inr (Sum.inr i)), ?_⟩
    change row (E.symm (E (Sum.inr (Sum.inr i)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · intro x
    let P (k : Fin p ⊕ (Fin q ⊕ Fin n)) : Prop :=
      if flag k = true then evalN (row k) x = bd k else evalN (row k) x ≤ bd k
    change (∀ j, P (E.symm j)) ↔ _
    rw [b5_enum_all E P]
    simp only [Sum.forall, P, flag, row, bd, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, ↓reduceIte, b5_shift_lt, b5_shift_eq, b5_negN] <;>
      simp [b5_shift_lt, b5_shift_eq, b5_negN]
  · intro y
    let P (k : Fin p ⊕ (Fin q ⊕ Fin n)) : Prop :=
      if flag k = true then evalQ (row k) y = 0 else evalQ (row k) y ≤ 0
    change (∀ j, P (E.symm j)) ↔ _
    rw [b5_enum_all E P]
    simp [Sum.forall, P, flag, row, b5_negQ]

theorem sector_lattice_rows {n : ℕ} (c : NPoint n) (u : SimpleRays n) :
    ∃ T : Rows n, T.HasOrthant ∧
      T.lattice = offset c ⁻¹' u.hull (Set.Ioi 0) ∧
      T.cone = u.hull (Set.Ici 0) := by
  classical
  let S := b5_synth u
  have hinj : Function.Injective S := by
    intro t s h
    -- CHECK: Fintype.linearIndependent_iffₛ
    exact funext ((Fintype.linearIndependent_iffₛ.mp u.independent) t s h)
  let G := S.leftInverse
  have hG (t : QPoint u.count) : G (S t) = t := by
    -- CHECK: LinearMap.leftInverse_apply_of_inj
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) t
  have hchar (A : Set ℚ) (y : QPoint n) :
      y ∈ u.hull A ↔ (∀ j, G y j ∈ A) ∧ ∀ i, y i = S (G y) i := by
    constructor
    · rintro ⟨t, ht, hy⟩
      have h : y = S t :=
        funext fun i => (hy i).trans (b5_synth_apply u t i).symm
      rw [h, hG]
      exact ⟨ht, fun _ => rfl⟩
    · rintro ⟨ht, hy⟩
      exact ⟨G y, ht, fun i => (hy i).trans (b5_synth_apply u (G y) i)⟩
  let F (j : Fin u.count) : QPoint n →ₗ[ℚ] ℚ :=
    -((LinearMap.proj j : QPoint u.count →ₗ[ℚ] ℚ).comp G)
  let H (i : Fin n) : QPoint n →ₗ[ℚ] ℚ :=
    (LinearMap.proj i : QPoint n →ₗ[ℚ] ℚ).comp (LinearMap.id - S.comp G)
  choose a d hd ha using fun j : Fin u.count => b5_integral_form (F j)
  choose b s hs hb using fun i : Fin n => b5_integral_form (H i)
  have hlt (j : Fin u.count) (y : QPoint n) :
      evalQ (a j) y < 0 ↔ 0 < G y j := by
    rw [ha j y]
    change d j * (-(G y j)) < 0 ↔ _
    simp [mul_neg, mul_pos_iff, hd j, not_lt_of_ge (hd j).le]
  have hle (j : Fin u.count) (y : QPoint n) :
      evalQ (a j) y ≤ 0 ↔ 0 ≤ G y j := by
    rw [ha j y]
    change d j * (-(G y j)) ≤ 0 ↔ _
    simp [mul_neg, mul_nonneg_iff_of_pos_left (hd j)]
  have heq (i : Fin n) (y : QPoint n) :
      evalQ (b i) y = 0 ↔ y i = S (G y) i := by
    rw [hb i y]
    change s i * (y i - S (G y) i) = 0 ↔ _
    simp [mul_eq_zero, ne_of_gt (hs i), sub_eq_zero]
  obtain ⟨T, ho, hl, hc⟩ := b5_pack c a b
  refine ⟨T, ho, ?_, ?_⟩
  · apply Set.ext
    intro x
    change x ∈ T.lattice ↔ offset c x ∈ u.hull (Set.Ioi 0)
    rw [hl x, hchar]
    simp only [hlt, heq, Set.mem_Ioi]
  · apply Set.ext
    intro y
    rw [hc y]
    constructor
    · rintro ⟨hp, hz, _⟩
      exact (hchar _ y).2 ⟨fun j => (hle j y).1 (hp j),
        fun i => (heq i y).1 (hz i)⟩
    · intro hy
      obtain ⟨hp, hz⟩ := (hchar _ y).1 hy
      refine ⟨fun j => (hle j y).2 (hp j), fun i => (heq i y).2 (hz i), ?_⟩
      obtain ⟨t, ht, h⟩ := hy
      intro i
      rw [h i]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (ht j) (Nat.cast_nonneg _)

private theorem b5_mem_face {n : ℕ} (R : Rows n) (J : Finset (Fin R.count))
    (y : QPoint n) :
    y ∈ (R.face J).cone ↔ y ∈ R.cone ∧ ∀ l ∈ J, evalQ (R.normal l) y = 0 := by
  classical
  constructor
  · intro h
    constructor
    · intro l
      have hl := h l
      cases he : R.IsEquation l <;> by_cases hj : l ∈ J <;>
        simp [Rows.face, he, hj] at hl ⊢ <;> linarith
    · intro l hl
      simpa [Rows.face, hl] using h l
  · rintro ⟨hc, hz⟩ (l : Fin R.count)
    have hcl := hc l
    change (if (R.IsEquation l || decide (l ∈ J)) = true then evalQ (R.normal l) y = 0
      else evalQ (R.normal l) y ≤ 0)
    split_ifs with h1
    · by_cases hl : l ∈ J
      · exact hz l hl
      · have he : R.IsEquation l = true := by simpa [hl] using h1
        rw [if_pos he] at hcl
        exact hcl
    · have he : ¬ R.IsEquation l = true := fun h => h1 (by simp [h])
      rw [if_neg he] at hcl
      exact hcl

private theorem b5_eval_combo {n : ℕ} (u : SimpleRays n) (t : QPoint u.count)
    {y : QPoint n} (hy : ∀ i, y i = ∑ j, t j * (u.ray j i : ℚ)) (a : ZRow n) :
    evalQ a y = ∑ j, t j * evalQ a (asRat (u.ray j)) := by
  unfold evalQ
  simp_rw [hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [asRat]
  ring

private theorem b5_combo_in_cone {n : ℕ} (R : Rows n) (u : SimpleRays n)
    (hr : ∀ j, asRat (u.ray j) ∈ R.cone) :
    u.hull (Set.Ici 0) ⊆ R.cone := by
  rintro y ⟨t, ht, hy⟩ l
  rw [b5_eval_combo u t hy (R.normal l)]
  by_cases he : R.IsEquation l = true
  · rw [if_pos he]
    apply Finset.sum_eq_zero
    intro j _
    have hj : evalQ (R.normal l) (asRat (u.ray j)) = 0 := by
      simpa only [if_pos he] using hr j l
    rw [hj, mul_zero]
  · rw [if_neg he]
    apply Finset.sum_nonpos
    intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (ht j)
    simpa only [if_neg he] using hr j l

theorem slice_preserves_simple_generators {n : ℕ} (R : Rows n)
    (J : Finset (Fin R.count)) (u : SimpleRays n) (hg : R.cone = u.hull (Set.Ici 0)) :
    ∃ (v : SimpleRays n) (e : Fin v.count ↪ Fin u.count),
      (∀ i, v.ray i = u.ray (e i)) ∧
      (∀ j, j ∈ Set.range e ↔ ∀ l ∈ J, evalQ (R.normal l) (asRat (u.ray j)) = 0) ∧
      (R.face J).cone = v.hull (Set.Ici 0) := by
  classical
  let good (j : Fin u.count) : Prop :=
    ∀ l ∈ J, evalQ (R.normal l) (asRat (u.ray j)) = 0
  let E := (Fintype.equivFin {j : Fin u.count // good j}).symm
  let e : Fin (Fintype.card {j : Fin u.count // good j}) ↪ Fin u.count :=
    ⟨fun i => (E i).val, Subtype.val_injective.comp E.injective⟩
  have hcard : Fintype.card {j : Fin u.count // good j} ≤ u.count := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  let v : SimpleRays n := {
    count := Fintype.card {j : Fin u.count // good j}
    le_dim := hcard.trans u.le_dim
    ray := fun i => u.ray (e i)
    independent := u.independent.comp e e.injective }
  have hrange (j : Fin u.count) : j ∈ Set.range e ↔ good j := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (E i).property
    · intro hj
      let k : {i : Fin u.count // good i} := ⟨j, hj⟩
      exact ⟨E.symm k, congrArg Subtype.val (E.apply_symm_apply k)⟩
  refine ⟨v, e, fun _ => rfl, hrange, ?_⟩
  have hray (j : Fin u.count) : asRat (u.ray j) ∈ R.cone := by
    rw [hg]
    refine ⟨fun k => if k = j then 1 else 0, ?_, ?_⟩
    · intro k
      change 0 ≤ (if k = j then (1 : ℚ) else 0)
      split_ifs <;> norm_num
    · intro i
      simp [asRat, ite_mul]
  have hle (j : Fin u.count) (l : Fin R.count) :
      evalQ (R.normal l) (asRat (u.ray j)) ≤ 0 := by
    by_cases he : R.IsEquation l = true
    · apply le_of_eq
      simpa only [if_pos he] using hray j l
    · simpa only [if_neg he] using hray j l
  apply Set.ext
  intro y
  constructor
  · intro hy
    obtain ⟨hc, hJ⟩ := (b5_mem_face R J y).1 hy
    rw [hg] at hc
    obtain ⟨t, ht, h⟩ := hc
    have hzero (j : Fin u.count) (hj : j ∉ Set.range e) : t j = 0 := by
      by_contra htj
      apply hj
      apply (hrange j).2
      intro l hl
      have hsum := (b5_eval_combo u t h (R.normal l)).symm.trans (hJ l hl)
      have hn : ∀ k ∈ (Finset.univ : Finset (Fin u.count)),
          t k * evalQ (R.normal l) (asRat (u.ray k)) ≤ 0 :=
        fun k _ => mul_nonpos_of_nonneg_of_nonpos (ht k) (hle k l)
      -- CHECK: Finset.sum_eq_zero_iff_of_nonpos
      have hz := (Finset.sum_eq_zero_iff_of_nonpos hn).1 hsum j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hz).resolve_left htj
    refine ⟨fun i => t (e i), fun i => ht (e i), ?_⟩
    intro k
    rw [h k]
    symm
    -- CHECK: Fintype.sum_of_injective
    refine Fintype.sum_of_injective e e.injective
      (fun i => t (e i) * (v.ray i k : ℚ))
      (fun j => t j * (u.ray j k : ℚ)) ?_ (fun _ => rfl)
    intro j hj
    rw [hzero j hj, zero_mul]
  · intro hy
    apply b5_combo_in_cone (R.face J) v _ hy
    intro i
    exact (b5_mem_face R J (asRat (u.ray (e i)))).2 ⟨hray (e i), (E i).property⟩

-- BATCH 6: Real region bridge, finite box, and scaled periods (650 lines)

def SimpleRays.piece {n : ℕ} (u : SimpleRays n) (c : NPoint n) (M : ℕ)
    (A : Finset (NPoint n)) : ConePiece n where
  apex := c
  numRays := u.count
  numRays_le := u.le_dim.trans (Nat.le_succ n)
  ray := fun j i => M * u.ray j i
  pattern := A

private theorem b6_ray_mem_hull {n : ℕ} (u : SimpleRays n) (j : Fin u.count) :
    asRat (u.ray j) ∈ u.hull (Set.Ici 0) := by
  classical
  refine ⟨fun k => if k = j then 1 else 0, ?_, ?_⟩
  · intro k
    by_cases h : k = j <;> simp [h]
  · intro i
    simp [asRat, ite_mul]

private theorem b6_eval_comb {n : ℕ} (u : SimpleRays n) (c x : NPoint n)
    (t : Fin u.count → ℝ)
    (h : ∀ i, (x i : ℝ) - (c i : ℝ) = ∑ j, t j * (u.ray j i : ℝ))
    (a : ZRow n) :
    (evalQ a (offset c x) : ℝ) =
      ∑ j, t j * (evalQ a (asRat (u.ray j)) : ℝ) := by
  -- CHECK: Rat.cast_sum
  simp only [evalQ, offset, Pi.sub_apply, asRat, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_intCast, Rat.cast_natCast, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem real_region_eq_trace {n : ℕ} (R : Rows n) (u : SimpleRays n)
    (hg : R.cone = u.hull (Set.Ici 0)) (c : NPoint n) (M : ℕ) (hM : 0 < M)
    (A : Finset (NPoint n)) :
    (u.piece c M A).region (Set.Ici 0) = R.atApex c := by
  classical
  apply Set.ext
  intro x
  change (∃ r : Fin u.count → ℝ, (∀ j, 0 ≤ r j) ∧
    ∀ i, (x i : ℝ) = (c i : ℝ) + ∑ j, r j * ((M * u.ray j i : ℕ) : ℝ)) ↔
      offset c x ∈ R.cone
  constructor
  · rintro ⟨r, hr, hx⟩
    have hgen (j : Fin u.count) : asRat (u.ray j) ∈ R.cone := by
      rw [hg]
      exact b6_ray_mem_hull u j
    have hc (i : Fin n) : (x i : ℝ) - (c i : ℝ) =
        ∑ j, (r j * (M : ℝ)) * (u.ray j i : ℝ) := by
      have hi := hx i
      simp only [Nat.cast_mul, ← mul_assoc] at hi
      linarith only [hi]
    intro l
    have he := b6_eval_comb u c x (fun j => r j * (M : ℝ)) hc (R.normal l)
    by_cases hl : R.IsEquation l = true
    · rw [if_pos hl]
      have hz (j : Fin u.count) : evalQ (R.normal l) (asRat (u.ray j)) = 0 := by
        simpa only [if_pos hl] using (hgen j l)
      have hreal : (evalQ (R.normal l) (offset c x) : ℝ) = 0 := by
        rw [he]
        simp [hz]
      exact_mod_cast hreal
    · rw [if_neg hl]
      have hn (j : Fin u.count) : evalQ (R.normal l) (asRat (u.ray j)) ≤ 0 := by
        simpa only [if_neg hl] using (hgen j l)
      have hreal : (evalQ (R.normal l) (offset c x) : ℝ) ≤ 0 := by
        rw [he]
        apply Finset.sum_nonpos
        intro j _
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hr j) (by positivity))
          (Rat.cast_nonpos.mpr (hn j))
      exact Rat.cast_nonpos.mp hreal
  · intro hy
    rw [hg] at hy
    obtain ⟨t, ht, hc⟩ := hy
    have hm : 0 < (M : ℝ) := by exact_mod_cast hM
    refine ⟨fun j => (t j : ℝ) / (M : ℝ), ?_, ?_⟩
    · intro j
      exact div_nonneg (Rat.cast_nonneg.mpr (ht j)) hm.le
    · intro i
      have hi := hc i
      change (x i : ℚ) - (c i : ℚ) = ∑ j, t j * (u.ray j i : ℚ) at hi
      have hi' := congrArg (fun q : ℚ => (q : ℝ)) hi
      simp only [Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast] at hi'
      have hterm (j : Fin u.count) :
          (t j : ℝ) / (M : ℝ) * ((M * u.ray j i : ℕ) : ℝ) =
            (t j : ℝ) * (u.ray j i : ℝ) := by
        rw [Nat.cast_mul]
        field_simp [hm.ne'] <;> ring
      simp only [hterm]
      linarith only [hi']

private theorem b6_finite_cell {n : ℕ} (P : ConePiece n) :
    (P.region (Set.Ico 0 1)).Finite := by
  classical
  let B : NPoint n := fun i => P.apex i + ∑ j, P.ray j i
  -- CHECK: Set.finite_Iic on NPoint n
  apply (Set.finite_Iic B).subset
  rintro x ⟨r, hr, hx⟩
  change ∀ i, x i ≤ P.apex i + ∑ j, P.ray j i
  intro i
  have hs : (∑ j, r j * (P.ray j i : ℝ)) ≤ ∑ j, (P.ray j i : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (hr j).2.le (show 0 ≤ (P.ray j i : ℝ) by positivity))
  have hi : (x i : ℝ) ≤ ((P.apex i + ∑ j, P.ray j i : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sum, hx i]
    exact add_le_add (le_refl _) hs
  exact_mod_cast hi

private theorem b6_cell_closed {n : ℕ} (P : ConePiece n) {a : NPoint n}
    (ha : a ∈ P.region (Set.Ico 0 1)) : a ∈ P.region (Set.Ici 0) := by
  obtain ⟨r, hr, hc⟩ := ha
  exact ⟨r, fun j => (hr j).1, hc⟩

private theorem b6_peel {n : ℕ} (P : ConePiece n) {x : NPoint n}
    (hx : x ∈ P.region (Set.Ici 0)) :
    ∃ a : NPoint n, a ∈ P.region (Set.Ico 0 1) ∧
      ∃ k : Fin P.numRays → ℕ, ∀ i, x i = a i + ∑ j, k j * P.ray j i := by
  obtain ⟨r, hr, hc⟩ := hx
  let k : Fin P.numRays → ℕ := fun j => Nat.floor (r j)
  let d : NPoint n := fun i => ∑ j, k j * P.ray j i
  have hd (i : Fin n) : (d i : ℝ) = ∑ j, (k j : ℝ) * (P.ray j i : ℝ) := by
    simp only [d, Nat.cast_sum, Nat.cast_mul]
  have hfloor (j : Fin P.numRays) : (k j : ℝ) ≤ r j := Nat.floor_le (hr j)
  have hle (i : Fin n) : d i ≤ x i := by
    have hs : (d i : ℝ) ≤ ∑ j, r j * (P.ray j i : ℝ) := by
      rw [hd i]
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (hfloor j) (by positivity)
    have h0 : 0 ≤ (P.apex i : ℝ) := by positivity
    have hi : (d i : ℝ) ≤ (x i : ℝ) := by linarith only [hs, hc i, h0]
    exact_mod_cast hi
  let a : NPoint n := fun i => x i - d i
  have ha (i : Fin n) : a i + d i = x i := Nat.sub_add_cancel (hle i)
  refine ⟨a, ⟨fun j => r j - (k j : ℝ), ?_, ?_⟩, k, fun i => (ha i).symm⟩
  · intro j
    -- CHECK: Nat.self_sub_floor_lt_one
    exact ⟨sub_nonneg.mpr (hfloor j), Nat.self_sub_floor_lt_one (r j)⟩
  · intro i
    have hi := congrArg (fun m : ℕ => (m : ℝ)) (ha i)
    simp only [Nat.cast_add, hd i] at hi
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith only [hi, hc i]

private theorem b6_extend {n : ℕ} (P : ConePiece n) {a x : NPoint n}
    (ha : a ∈ P.region (Set.Ici 0)) (k : Fin P.numRays → ℕ)
    (hx : ∀ i, x i = a i + ∑ j, k j * P.ray j i) :
    x ∈ P.region (Set.Ici 0) := by
  obtain ⟨r, hr, hc⟩ := ha
  refine ⟨fun j => r j + (k j : ℝ), ?_, ?_⟩
  · intro j
    have h0 : (0 : ℝ) ≤ r j := Set.mem_Ici.mp (hr j)
    exact Set.mem_Ici.mpr (add_nonneg h0 (Nat.cast_nonneg (k j)))
  · intro i
    have hi := congrArg (fun m : ℕ => (m : ℝ)) (hx i)
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hi
    simp only [add_mul, Finset.sum_add_distrib]
    linarith only [hi, hc i]

private theorem b6_residue {d : ℕ} (a M : ℕ) (k v : Fin d → ℕ) :
    (a + ∑ j, k j * (M * v j)) % M = a % M := by
  have h : (∑ j, k j * (M * v j)) = M * ∑ j, k j * v j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  rw [h, Nat.add_mul_mod_self_left]

theorem scaled_period_pattern {n : ℕ} {X : Set (NPoint n)} (u : SimpleRays n)
    (c : NPoint n) (M : ℕ) (hM : 0 < M)
    (hs : StableOn X M ((u.piece c M ∅).region (Set.Ici 0))) :
    ∃ A : Finset (NPoint n),
      (↑A : Set (NPoint n)) = X ∩ (u.piece c M ∅).region (Set.Ico 0 1) ∧
      Fits X (u.piece c M A) := by
  classical
  let P := u.piece c M ∅
  let S : Set (NPoint n) := X ∩ P.region (Set.Ico 0 1)
  have hf : S.Finite := by
    apply (b6_finite_cell P).subset
    intro x hx
    exact (show x ∈ X ∧ x ∈ P.region (Set.Ico 0 1) from hx).2
  let A := hf.toFinset
  have hmem (a : NPoint n) : a ∈ A ↔ a ∈ X ∧ a ∈ P.region (Set.Ico 0 1) :=
    hf.mem_toFinset
  have hres (a x : NPoint n) (k : Fin P.numRays → ℕ)
      (hk : ∀ i, x i = a i + ∑ j, k j * P.ray j i) :
      ∀ i, x i % M = a i % M := by
    intro i
    rw [hk i]
    exact b6_residue (a i) M k (fun j => u.ray j i)
  refine ⟨A, hf.coe_toFinset, ?_⟩
  constructor
  · intro a ha
    exact ((hmem a).mp ha).2
  · apply Set.ext
    intro x
    change (x ∈ X ∧ x ∈ P.region (Set.Ici 0)) ↔
      ∃ a ∈ A, ∃ k : Fin P.numRays → ℕ, ∀ i, x i = a i + ∑ j, k j * P.ray j i
    constructor
    · rintro ⟨hx, hreg⟩
      obtain ⟨a, ha, k, hk⟩ := b6_peel P hreg
      have haX := (hs x hreg a (b6_cell_closed P ha) (hres a x k hk)).mp hx
      exact ⟨a, (hmem a).mpr ⟨haX, ha⟩, k, hk⟩
    · rintro ⟨a, ha, k, hk⟩
      obtain ⟨haX, hacell⟩ := (hmem a).mp ha
      have hareg := b6_cell_closed P hacell
      have hxreg := b6_extend P (x := x) hareg k hk
      exact ⟨(hs x hxreg a hareg (hres a x k hk)).mpr haX, hxreg⟩

-- Assembly, starting at the leaves of the refinement.

theorem simple_trace_pieces {n : ℕ} {X : Set (NPoint n)} (R : Rows n) (u : SimpleRays n)
    (hg : R.cone = u.hull (Set.Ici 0)) (c : NPoint n) (M : ℕ) (hM : 0 < M)
    (hs : StableOn X M (R.atApex c)) : HasPieces X (R.atApex c) := by
  have he := real_region_eq_trace R u hg c M hM ∅
  obtain ⟨A, _, hfit⟩ := scaled_period_pattern (X := X) u c M hM (by
    rw [he]
    exact hs)
  have heA : (u.piece c M A).region (Set.Ici 0) = R.atApex c := he
  rw [← heA]
  exact one_piece hfit

theorem simple_rows_pieces {n : ℕ} {X : Set (NPoint n)} (R : Rows n)
    (ho : R.HasOrthant) (u : SimpleRays n) (hg : R.cone = u.hull (Set.Ici 0))
    (M : ℕ) (hM : 0 < M) (hs : StableOn X M R.lattice) : HasPieces X R.lattice := by
  obtain ⟨k, c, J, h⟩ := slice_partition R ho
  refine join_pieces h ?_
  intro i
  obtain ⟨v, _, _, _, hv⟩ := slice_preserves_simple_generators R (J i) u hg
  exact simple_trace_pieces (R.face (J i)) v hv (c i) M hM (stable_sub hs (h.1 i))

theorem row_trace_pieces {n : ℕ} {X : Set (NPoint n)} (R : Rows n)
    (ho : R.HasOrthant) (c : NPoint n) (M : ℕ) (hM : 0 < M)
    (hs : StableOn X M (R.atApex c)) : HasPieces X (R.atApex c) := by
  obtain ⟨k, u, hu⟩ := tight_chain_sectors R ho
  have hp := pull_partition (offset c) hu
  refine join_pieces hp ?_
  intro j
  change HasPieces X (offset c ⁻¹' (u j).hull (Set.Ioi 0))
  have hs' : StableOn X M (offset c ⁻¹' (u j).hull (Set.Ioi 0)) :=
    stable_sub hs (hp.1 j)
  obtain ⟨T, ht, hl, hg⟩ := sector_lattice_rows c (u j)
  rw [← hl] at hs' ⊢
  exact simple_rows_pieces T ht (u j) hg M hM hs'

theorem row_pieces {n : ℕ} {X : Set (NPoint n)} (R : Rows n)
    (ho : R.HasOrthant) (M : ℕ) (hM : 0 < M) (hs : StableOn X M R.lattice) :
    HasPieces X R.lattice := by
  obtain ⟨k, c, J, h⟩ := slice_partition R ho
  refine join_pieces h ?_
  intro i
  have ho' : (R.face (J i)).HasOrthant := ho
  exact row_trace_pieces (R.face (J i)) ho' (c i) M hM (stable_sub hs (h.1 i))

theorem forward_cover {n : ℕ} {X : Set (NPoint n)} (hX : IsSemilinearSet X) :
    HasPieces X Set.univ := by
  obtain ⟨k, f, b, M, hM, htest⟩ := semilinear_cell_periodic hX
  obtain ⟨h, hσ⟩ := sign_cells_partition f b
  refine join_pieces h ?_
  intro σ
  obtain ⟨ho, hh⟩ := hσ σ
  apply row_pieces (signRows f b σ) ho M hM
  intro x hx y hy hr
  exact htest x y (fun j => ((hh x).mp hx j).trans (((hh y).mp hy j).symm)) hr

end

end MO442142

theorem OMA.solution : type_of% @OMA.S_mo_442142.main := by
  intro n X
  constructor
  · intro hX
    obtain ⟨m, P, hp, hf⟩ := MO442142.forward_cover hX
    exact ⟨m, P, fun x => hp.2 x (Set.mem_univ _), hf⟩
  · rintro ⟨m, P, hp, hf⟩
    exact MO442142.semilinear_of_regions P hp (fun i => (hf i).2)
