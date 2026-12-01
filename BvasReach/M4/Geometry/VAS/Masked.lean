import BvasReach.M4.Geometry.VAS.TransformerCone

/-! # A finite run decomposition inside a linear endpoint mask -/

noncomputable section

namespace BvasReach.M4.VAS

open scoped Pointwise

variable {d : ℕ} {A : List (ZVec d)}

def maskRuns (A : List (ZVec d)) (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) : Set (Run A) :=
  {r | PLe P b r.ends}

def MaskLE (P : AddSubmonoid (NVec (d + d))) (r s : Run A) : Prop :=
  RunLE r s ∧ PLe P r.ends s.ends

/-- Leroux 2012 Lemma 6.1, plan §4. Lift an entire sequence of admitted
runs to coefficients of the same ordered generator family. -/
theorem mask_sequence_lift (A : List (ZVec d)) (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (hP : P.FG)
    (s : ℕ → ↥(maskRuns A b P)) :
    ∃ (k : ℕ) (g : Fin k → NVec (d + d)) (a : ℕ → NVec k),
      (∀ i, g i ∈ P) ∧
      ∀ j, (s j).val.ends = b + linearCombination g (a j) := by
  obtain ⟨k, g, hg, hgen⟩ := fg_exists_fin_generators P hP
  have liftAt (j : ℕ) :
      ∃ u : NVec k, (s j).val.ends = b + linearCombination g u := by
    have hj : PLe P b (s j).val.ends := (s j).property
    obtain ⟨p, hp, he⟩ := hj
    obtain ⟨u, hu⟩ := (hgen p).mp hp
    exact ⟨u, he.trans (congrArg (fun x => b + x) hu.symm)⟩
  exact ⟨k, g, fun j => Classical.choose (liftAt j), hg,
    fun j => Classical.choose_spec (liftAt j)⟩

/-- Leroux 2012 Lemma 6.1, plan §4. A product comparison on runs and
coefficients descends to the required comparison on masked runs. -/
theorem maskLE_of_coefficients {k : ℕ} (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (g : Fin k → NVec (d + d))
    (hg : ∀ i, g i ∈ P) {r s : Run A} {u v : NVec k}
    (hr : r.ends = b + linearCombination g u)
    (hs : s.ends = b + linearCombination g v)
    (hrs : RunLE r s) (huv : u ≤ v) : MaskLE P r s := by
  let w : NVec k := fun i => v i - u i
  have hw : u + w = v := by
    funext i
    change u i + (v i - u i) = v i
    have hi : u i ≤ v i := huv i
    omega
  refine ⟨hrs, linearCombination g w, linearCombination_mem P g hg w, ?_⟩
  calc
    s.ends = b + linearCombination g v := hs
    _ = b + linearCombination g (u + w) := by rw [hw]
    _ = r.ends + linearCombination g w := by
      simp only [map_add, hr, add_assoc]

/-- Leroux 2012 Lemma 6.1, plan §4. Apply the product of the run WQO and
Dickson's coefficient WQO to the lifted sequence. -/
theorem maskRuns_wqo (A : List (ZVec d)) (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (hP : P.FG) :
    WQOOn (maskRuns A b P) (MaskLE P) := by
  intro s
  obtain ⟨k, g, a, hg, ha⟩ := mask_sequence_lift A b P hP s
  have hprod : WellQuasiOrdered (fun x y : NVec k × Run A =>
      x.1 ≤ y.1 ∧ RunLE x.2 y.2) :=
    -- CHECK: WellQuasiOrdered.prod takes the preorder instance on the first factor.
    WellQuasiOrdered.prod (nvec_wqo k) (runLE_wqo A)
  obtain ⟨i, j, hij, hc, hrun⟩ := hprod (fun n => (a n, (s n).val))
  exact ⟨i, j, hij, maskLE_of_coefficients b P g hg (ha i) (ha j) hrun hc⟩

/-- Leroux 2012 Lemma 6.1, plan §4. The basis consists of admitted runs
and covers all admitted runs by the strengthened comparison. -/
theorem maskRuns_basis (A : List (ZVec d)) (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (hP : P.FG) :
    ∃ B : Finset (Run A), (B : Set (Run A)) ⊆ maskRuns A b P ∧
      ∀ s ∈ maskRuns A b P, ∃ r ∈ B, MaskLE P r s :=
  wqoOn_finite_basis (maskRuns_wqo A b P hP) (fun _ h => h)

def maskedRelation (A : List (ZVec d)) (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) : Set (ZVec (d + d)) :=
  zImage (Run.ends '' maskRuns A b P)

def maskPeriod (r : Run A) (P : AddSubmonoid (NVec (d + d))) :
    AddSubmonoid (ZVec (d + d)) :=
  r.period ⊓ P.map natToInt

/-- Leroux 2012 Lemma 6.1, plan §4. The period translate based at `r`
describes exactly the directions of its mask-compatible extensions. -/
theorem mask_translate_eq (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (r : Run A) (hr : r ∈ maskRuns A b P) :
    ({natToInt r.ends} + (maskPeriod r P : Set (ZVec (d + d)))) =
      zImage (Run.ends '' {s : Run A | s ∈ maskRuns A b P ∧ MaskLE P r s}) := by
  apply Set.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, q, hq, hxq⟩ := Set.mem_add.mp hz
    rw [Set.mem_singleton_iff.mp hx] at hxq
    change q ∈ r.period ∧ q ∈ P.map natToInt at hq
    obtain ⟨s, hrs, he⟩ := (mem_runPeriod_iff_extension r q).1 hq.1
    obtain ⟨p, hp, hpq⟩ := hq.2
    have hn : s.ends = r.ends + p := by
      apply natToInt_injective
      calc
        natToInt s.ends = natToInt r.ends + q := he
        _ = natToInt (r.ends + p) := by rw [natToInt_add, hpq]
    have hle : PLe P r.ends s.ends := ⟨p, hp, hn⟩
    have hs : s ∈ maskRuns A b P :=
      PLe.trans (show PLe P b r.ends from hr) hle
    exact ⟨s.ends, ⟨s, ⟨hs, hrs, hle⟩, rfl⟩, he.trans hxq⟩
  · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
    change s ∈ maskRuns A b P ∧ MaskLE P r s at hs
    obtain ⟨p, hp, he⟩ := hs.2.2
    have hz : natToInt s.ends = natToInt r.ends + natToInt p := by
      rw [he, natToInt_add]
    have hper : natToInt p ∈ r.period :=
      (mem_runPeriod_iff_extension r _).2 ⟨s, hs.2.1, hz⟩
    refine Set.mem_add.mpr ⟨natToInt r.ends, rfl, natToInt p, ?_, hz.symm⟩
    exact ⟨hper, p, hp, rfl⟩

/-- Leroux 2012 Lemma 6.1, plan §4. A finite covering basis gives the
masked decomposition in the space of endpoint pairs. -/
theorem masked_decomposition (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (B : Finset (Run A))
    (hB : (B : Set (Run A)) ⊆ maskRuns A b P)
    (hc : ∀ s ∈ maskRuns A b P, ∃ r ∈ B, MaskLE P r s) :
    maskedRelation A b P = ⋃ r : ↥B,
      ({natToInt r.val.ends} + (maskPeriod r.val P : Set (ZVec (d + d)))) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨r, hr, hrs⟩ := hc s hs
    refine Set.mem_iUnion.mpr ⟨⟨r, hr⟩, ?_⟩
    change natToInt s.ends ∈ {natToInt r.ends} + (maskPeriod r P : Set (ZVec (d + d)))
    rw [mask_translate_eq b P r (hB hr)]
    exact ⟨s.ends, ⟨s, ⟨hs, hrs⟩, rfl⟩, rfl⟩
  · intro hz
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hz
    rw [mask_translate_eq b P r.val (hB r.property)] at hr
    obtain ⟨y, ⟨s, hs, rfl⟩, rfl⟩ := hr
    change s ∈ maskRuns A b P ∧ MaskLE P r.val s at hs
    exact ⟨s.ends, ⟨s, hs.1, rfl⟩, rfl⟩

/-- Leroux 2012 Lemma 6.2, plan §4. The embedded finitely generated mask
monoid has a finite rational half-space presentation of its cone. -/
theorem embedded_fg_definable {n : ℕ} (P : AddSubmonoid (NVec n))
    (hP : P.FG) : AsymptoticallyDefinable (P.map natToInt) := by
  classical
  obtain ⟨k, g, hg, hmem⟩ := fg_exists_fin_generators P hP
  -- The first endpoint of the empty-action transformer ranges over
  -- all natural coefficient vectors, witnessed by the diagonal pairs.
  let D := Transformer ([] : List (ZVec k)) (0 : NVec k)
  let leftZ : ZVec (k + k) →+ ZVec k :=
    { toFun := fun z i => z (Fin.castAdd k i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let f := (generatorMap (fun i => natToInt (g i))).comp leftZ
  have hf (u v : NVec k) :
      f (natToInt (Fin.append u v)) = natToInt (linearCombination g u) := by
    change generatorMap (fun i => natToInt (g i))
      (fun i => natToInt (Fin.append u v) (Fin.castAdd k i)) =
        natToInt (linearCombination g u)
    -- CHECK: Nat.cast_smul_eq_nsmul
    simp only [generatorMap_apply, linearCombination_apply, natToInt_apply,
      Fin.append_left, map_sum, map_nsmul, Nat.cast_smul_eq_nsmul ℤ]
  have hmap : D.map f = P.map natToInt := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change w ∈ offsetPairs ([] : List (ZVec k)) (0 : NVec k) at hw
      obtain ⟨u, v, rfl, _⟩ := hw
      exact ⟨linearCombination g u, linearCombination_mem P g hg u, (hf u v).symm⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨u, hu⟩ := (hmem p).1 hp
      refine ⟨natToInt (Fin.append u u), ?_, by rw [hf u u, hu]⟩
      exact ⟨u, u, rfl, Relation.ReflTransGen.refl⟩
  rw [← hmap]
  exact asymptoticallyDefinable_map
    (transformer_asymptoticallyDefinable ([] : List (ZVec k)) (0 : NVec k)) f

/-- Leroux 2012 Lemma 6.2, plan §4. Apply the project's cone intersection
lemma to the two period monoids while both endpoints are still present. -/
theorem maskPeriod_definable (r : Run A) (P : AddSubmonoid (NVec (d + d)))
    (hP : P.FG) : AsymptoticallyDefinable (maskPeriod r P) :=
  asymptoticallyDefinable_inf (runPeriod_asymptoticallyDefinable r)
    (embedded_fg_definable P hP)

/-- Leroux 2012 Lemma 6.1, plan §4. Reindex finite translates by `Fin`,
including a family with no indices. -/
theorem finite_translates {ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → ZVec n) (P : ι → AddSubmonoid (ZVec n))
    (hP : ∀ i, AsymptoticallyDefinable (P i)) :
    AlmostSemilinear (⋃ i, ({a i} + (P i : Set (ZVec n)))) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j => a (e.symm j), fun j => P (e.symm j),
    fun j => hP (e.symm j), ?_⟩
  apply Set.ext
  intro z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    refine Set.mem_iUnion.mpr ⟨e i, ?_⟩
    simpa only [e.symm_apply_apply] using hi
  · intro hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨e.symm j, hj⟩

/-- Leroux 2012 Lemmas 6.1–6.2, plan §4. Geometry for one linear mask
on arbitrary pairs of endpoints. -/
theorem maskedRelation_almostSemilinear (A : List (ZVec d)) (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (hP : P.FG) :
    AlmostSemilinear (maskedRelation A b P) := by
  obtain ⟨B, hB, hc⟩ := maskRuns_basis A b P hP
  rw [masked_decomposition b P B hB hc]
  exact finite_translates _ _ (fun r => maskPeriod_definable r.val P hP)

def outputInclusion (d : ℕ) : NVec d →+ NVec (d + d) where
  toFun v := Fin.append (0 : NVec d) v
  map_zero' := by
    funext j
    refine Fin.addCases ?_ ?_ j <;> intro i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
  map_add' := by
    intro x y
    funext j
    refine Fin.addCases ?_ ?_ j <;> intro i <;>
      simp only [Pi.add_apply, Fin.append_left, Fin.append_right,
        Pi.zero_apply, add_zero]

def outputProjection (d : ℕ) : ZVec (d + d) →+ ZVec d where
  toFun z j := z (Fin.natAdd d j)
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def postComponent (A : List (ZVec d)) (x b : NVec d)
    (P : AddSubmonoid (NVec d)) : Set (ZVec d) :=
  zImage {y | CanReach A x y ∧ PLe P b y}

/-- Leroux 2012 Corollary 6.3, plan §4. The upstairs period monoid for
one initial configuration and one linear component is finitely generated. -/
theorem outputMask_fg (P : AddSubmonoid (NVec d)) (hP : P.FG) :
    (P.map (outputInclusion d)).FG := by
  sorry

/-- Leroux 2012 Corollary 6.3, plan §4. Project the relation already
restricted to `{x} × (b + P)`. -/
theorem postComponent_eq_image (A : List (ZVec d)) (x b : NVec d)
    (P : AddSubmonoid (NVec d)) :
    postComponent A x b P = outputProjection d ''
      maskedRelation A (Fin.append x b) (P.map (outputInclusion d)) := by
  sorry

/-- Leroux 2012 Corollary 6.3, plan §4. One fixed start and one linear
component follow by the existing image theorem. -/
theorem postComponent_almostSemilinear (A : List (ZVec d)) (x b : NVec d)
    (P : AddSubmonoid (NVec d)) (hP : P.FG) :
    AlmostSemilinear (postComponent A x b P) := by
  rw [postComponent_eq_image]
  exact (maskedRelation_almostSemilinear A _ _ (outputMask_fg P hP)).image_addMonoidHom
    (outputProjection d)

/-- Leroux 2012 §6, plan §4. Present Mathlib's semilinear set as finitely
many translates in the natural configuration space. -/
theorem mask_components (T : Set (NVec d)) (hT : IsSemilinearSet T) :
    ∃ (k : ℕ) (b : Fin k → NVec d) (P : Fin k → AddSubmonoid (NVec d)),
      (∀ j, (P j).FG) ∧ ∀ y, y ∈ T ↔ ∃ j, PLe (P j) (b j) y := by
  sorry

/-- Leroux 2012 Corollary 6.3, plan §4. Finite unions flatten by a
finite dependent sum of the component index types. -/
theorem finite_union_almostSemilinear {ι : Type*} [Fintype ι] {n : ℕ}
    (S : ι → Set (ZVec n)) (hS : ∀ i, AlmostSemilinear (S i)) :
    AlmostSemilinear (⋃ i, S i) := by
  sorry

/-- Leroux 2012 Corollary 6.3, plan §4. The two union indices are an
initial-list position and a mask-component index. Either may be empty. -/
theorem initialized_mask_union (V : VAS d) (T : Set (NVec d)) {k : ℕ}
    (b : Fin k → NVec d) (P : Fin k → AddSubmonoid (NVec d))
    (hT : ∀ y, y ∈ T ↔ ∃ j, PLe (P j) (b j) y) :
    zImage (V.ReachSet ∩ T) = ⋃ i : Fin V.init.length, ⋃ j : Fin k,
      postComponent V.actions (V.init.get i) (b j) (P j) := by
  sorry

end BvasReach.M4.VAS
