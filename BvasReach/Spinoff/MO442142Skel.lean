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

theorem slice_step {n : ℕ} (R : Rows n) (c : NPoint n) (hc : c ∈ R.lattice) :
    Partitions R.lattice (R.blocks c) ∧
    ∀ p : R.CutKey c, (R.child c p).ineqCount < R.ineqCount ∧
      (R.child c p).cone = (R.face {p.1.val}).cone := by
  sorry

-- The mask records all rows made tight along the path, in the original numbering.
theorem slice_partition {n : ℕ} (R : Rows n) (ho : R.HasOrthant) :
    ∃ (m : ℕ) (c : Fin m → NPoint n) (J : Fin m → Finset (Fin R.count)),
      Partitions R.lattice (fun i => (R.face (J i)).atApex (c i)) := by
  sorry

-- BATCH 3: Integral representatives and unique rational peeling (550 lines)

def Rows.tight {n : ℕ} (R : Rows n) (y : QPoint n) : Finset (Fin R.count) :=
  Finset.univ.filter (fun j => evalQ (R.normal j) y = 0)

def Rows.stratum {n : ℕ} (R : Rows n) (J : Finset (Fin R.count)) : Set (QPoint n) :=
  {y | y ∈ R.cone ∧ R.tight y = J}

def Rows.deeper {n : ℕ} (R : Rows n) (J : Finset (Fin R.count)) : Set (QPoint n) :=
  {z | z ∈ R.cone ∧ J < R.tight z}

theorem all_tight_stratum {n : ℕ} (R : Rows n) (ho : R.HasOrthant) :
    R.stratum Finset.univ = {0} := by
  sorry

theorem peel_stratum {n : ℕ} (R : Rows n) (ho : R.HasOrthant)
    (J : Finset (Fin R.count)) (hj : J ≠ Finset.univ) (hne : (R.stratum J).Nonempty) :
    ∃ d : NPoint n, asRat d ∈ R.stratum J ∧
      (∀ y ∈ R.stratum J, ∃! s : ℚ, 0 < s ∧ y - s • asRat d ∈ R.deeper J) ∧
      ∀ z ∈ R.deeper J, ∀ s : ℚ, 0 < s → s • asRat d + z ∈ R.stratum J := by
  sorry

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
