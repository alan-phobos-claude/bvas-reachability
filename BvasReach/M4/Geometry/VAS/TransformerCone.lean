import BvasReach.M4.Geometry.VAS.Circulation
import BvasReach.M4.Asymptotic

/-! # Rational certificates for capacity and run transformers -/

noncomputable section

namespace BvasReach.M4.VAS

variable {d : ℕ} {A : List (ZVec d)}

/-- Edge variables come first, as required by `hasConeFormula_project`. -/
def liftedRegion {k : ℕ} (D : ProductionDescription d)
    (idx : EdgeIndex D.graph ≃ Fin k) : Set (QVec (k + (d + d))) :=
  {w | FlowWitness D
    (fun i => w (Fin.natAdd k (Fin.castAdd d i)))
    (fun j => w (Fin.natAdd k (Fin.natAdd d j)))
    (fun e => w (Fin.castAdd (d + d) (idx e)))}

/-- Leroux 2012 §5.3 and Corollary 5.16, plan §4. Support tests,
positivity, balance and displacement are finite homogeneous row tests. -/
theorem liftedRegion_formula {k : ℕ} (D : ProductionDescription d)
    (idx : EdgeIndex D.graph ≃ Fin k) : HasConeFormula (liftedRegion D idx) := by
  sorry

/-- Leroux 2012 Corollary 5.16, plan §4. Enumerate the edge set and
identify a region with the projection that forgets its flow variables. -/
theorem region_projection (D : ProductionDescription d) :
    ∃ (k : ℕ) (idx : EdgeIndex D.graph ≃ Fin k),
      region D = {z : QVec (d + d) |
        ∃ t : QVec k, Fin.append t z ∈ liftedRegion D idx} := by
  sorry

/-- Leroux 2012 Corollary 5.16, plan §4. Eliminate the edge variables. -/
theorem region_formula (D : ProductionDescription d) : HasConeFormula (region D) := by
  obtain ⟨k, idx, h⟩ := region_projection D
  rw [h]
  exact hasConeFormula_project (liftedRegion_formula D idx)

/-- Leroux 2012 Corollary 5.16, plan §4. Each piece is stable under
strictly positive scaling, including pieces with empty supports. -/
theorem region_smul_pos (D : ProductionDescription d) {z : QVec (d + d)}
    (hz : z ∈ region D) {t : ℚ} (ht : 0 < t) : t • z ∈ region D := by
  sorry

/-- Leroux 2012 Corollary 5.16, plan §4. `mem_coneOf_iff` converts each
cone point to a scaled triple, and `region_realized` supplies the reverse
inclusion. The zero triple at `c` also participates in this equality. -/
theorem transformerCone_eq_regions (A : List (ZVec d)) (c : NVec d) :
    (coneOf (Transformer A c) : Set (QVec (d + d))) =
      {z | ∃ D ∈ descriptions A c, z ∈ region D} := by
  sorry

/-- Leroux 2012 Corollary 5.16, plan §4. Finite disjunction, with the
empty disjunction represented by a false homogeneous formula. -/
theorem finite_regions_formula {ι : Type*} {n : ℕ} (F : Set ι)
    (hF : F.Finite) (U : ι → Set (QVec n))
    (hU : ∀ i ∈ F, HasConeFormula (U i)) :
    HasConeFormula {z | ∃ i ∈ F, z ∈ U i} := by
  sorry

/-- Leroux 2012 Corollary 5.16, plan §4. Finite rational-cone certificate
at a fixed capacity. -/
theorem transformerCone_has_certificate (A : List (ZVec d)) (c : NVec d) :
    RatDefinableCone (coneOf (Transformer A c)) := by
  change HasConeFormula (coneOf (Transformer A c) : Set (QVec (d + d)))
  rw [transformerCone_eq_regions]
  exact finite_regions_formula _ (productionDescriptions_finite A c) region
    (fun D _ => region_formula D)

/-- Leroux 2012 Corollary 5.16, plan §4. Public capacity transformer interface. -/
theorem transformer_asymptoticallyDefinable (A : List (ZVec d)) (c : NVec d) :
    AsymptoticallyDefinable (Transformer A c) :=
  transformerCone_has_certificate A c

/-- Leroux 2012 Lemma 5.1, plan §4. A common denominator for both relations
and their shared middle vector commutes rationalization with composition. -/
theorem coneOf_relComp (R S : AddSubmonoid (ZVec (d + d))) (z : QVec (d + d)) :
    z ∈ coneOf (relComp R S) ↔ ∃ x y t : QVec d, z = Fin.append x t ∧
      Fin.append x y ∈ coneOf R ∧ Fin.append y t ∈ coneOf S := by
  sorry

/-- Leroux 2012 Lemma 5.1, plan §4. Existentially project the middle
vector from the conjunction of the two relation formulas. -/
theorem relComp_asymptoticallyDefinable {R S : AddSubmonoid (ZVec (d + d))}
    (hR : AsymptoticallyDefinable R) (hS : AsymptoticallyDefinable S) :
    AsymptoticallyDefinable (relComp R S) := by
  sorry

/-- Leroux 2012 Lemma 5.1 and Corollary 5.16, plan §4. Fold composition
over the configurations visited by a single run. -/
theorem runPeriod_asymptoticallyDefinable (r : Run A) :
    AsymptoticallyDefinable r.period := by
  sorry

end BvasReach.M4.VAS
