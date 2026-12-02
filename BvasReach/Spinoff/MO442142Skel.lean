import BvasReach.Spinoff.MO442142Stmt
import BvasReach.Spinoff.MO442142NF
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Fin.Tuple.Basic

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

theorem tight_chain_sectors {n : ℕ} (R : Rows n) (ho : R.HasOrthant) :
    ∃ (k : ℕ) (u : Fin k → SimpleRays n),
      Partitions R.cone (fun j => (u j).hull (Set.Ioi 0)) := by
  sorry

-- BATCH 5: Dual coordinate rows and generators of sliced faces (850 lines)

theorem sector_lattice_rows {n : ℕ} (c : NPoint n) (u : SimpleRays n) :
    ∃ T : Rows n, T.HasOrthant ∧
      T.lattice = offset c ⁻¹' u.hull (Set.Ioi 0) ∧
      T.cone = u.hull (Set.Ici 0) := by
  sorry

theorem slice_preserves_simple_generators {n : ℕ} (R : Rows n)
    (J : Finset (Fin R.count)) (u : SimpleRays n) (hg : R.cone = u.hull (Set.Ici 0)) :
    ∃ (v : SimpleRays n) (e : Fin v.count ↪ Fin u.count),
      (∀ i, v.ray i = u.ray (e i)) ∧
      (∀ j, j ∈ Set.range e ↔ ∀ l ∈ J, evalQ (R.normal l) (asRat (u.ray j)) = 0) ∧
      (R.face J).cone = v.hull (Set.Ici 0) := by
  sorry

-- BATCH 6: Real region bridge, finite box, and scaled periods (650 lines)

def SimpleRays.piece {n : ℕ} (u : SimpleRays n) (c : NPoint n) (M : ℕ)
    (A : Finset (NPoint n)) : ConePiece n where
  apex := c
  numRays := u.count
  numRays_le := u.le_dim.trans (Nat.le_succ n)
  ray := fun j i => M * u.ray j i
  pattern := A

theorem real_region_eq_trace {n : ℕ} (R : Rows n) (u : SimpleRays n)
    (hg : R.cone = u.hull (Set.Ici 0)) (c : NPoint n) (M : ℕ) (hM : 0 < M)
    (A : Finset (NPoint n)) :
    (u.piece c M A).region (Set.Ici 0) = R.atApex c := by
  sorry

theorem scaled_period_pattern {n : ℕ} {X : Set (NPoint n)} (u : SimpleRays n)
    (c : NPoint n) (M : ℕ) (hM : 0 < M)
    (hs : StableOn X M ((u.piece c M ∅).region (Set.Ici 0))) :
    ∃ A : Finset (NPoint n),
      (↑A : Set (NPoint n)) = X ∩ (u.piece c M ∅).region (Set.Ico 0 1) ∧
      Fits X (u.piece c M A) := by
  sorry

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
