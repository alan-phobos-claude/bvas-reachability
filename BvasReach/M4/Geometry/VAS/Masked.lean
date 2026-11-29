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
  sorry

/-- Leroux 2012 Lemma 6.1, plan §4. A product comparison on runs and
coefficients descends to the required comparison on masked runs. -/
theorem maskLE_of_coefficients {k : ℕ} (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (g : Fin k → NVec (d + d))
    (hg : ∀ i, g i ∈ P) {r s : Run A} {u v : NVec k}
    (hr : r.ends = b + linearCombination g u)
    (hs : s.ends = b + linearCombination g v)
    (hrs : RunLE r s) (huv : u ≤ v) : MaskLE P r s := by
  sorry

/-- Leroux 2012 Lemma 6.1, plan §4. Apply the product of the run WQO and
Dickson's coefficient WQO to the lifted sequence. -/
theorem maskRuns_wqo (A : List (ZVec d)) (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (hP : P.FG) :
    WQOOn (maskRuns A b P) (MaskLE P) := by
  sorry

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
  sorry

/-- Leroux 2012 Lemma 6.1, plan §4. A finite covering basis gives the
masked decomposition in the space of endpoint pairs. -/
theorem masked_decomposition (b : NVec (d + d))
    (P : AddSubmonoid (NVec (d + d))) (B : Finset (Run A))
    (hB : (B : Set (Run A)) ⊆ maskRuns A b P)
    (hc : ∀ s ∈ maskRuns A b P, ∃ r ∈ B, MaskLE P r s) :
    maskedRelation A b P = ⋃ r : ↥B,
      ({natToInt r.val.ends} + (maskPeriod r.val P : Set (ZVec (d + d)))) := by
  sorry

/-- Leroux 2012 Lemma 6.2, plan §4. The embedded finitely generated mask
monoid has a finite rational half-space presentation of its cone. -/
theorem embedded_fg_definable {n : ℕ} (P : AddSubmonoid (NVec n))
    (hP : P.FG) : AsymptoticallyDefinable (P.map natToInt) := by
  sorry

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
  sorry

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
