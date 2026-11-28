import BvasReach.M4.MinkowskiWeyl
import Mathlib.Data.Fin.Tuple.Basic

namespace BvasReach.M4

open scoped BigOperators Pointwise

variable {d e : ℕ}

def zImage (S : Set (NVec d)) : Set (ZVec d) :=
  natToInt '' S

/-- Homogeneous formulas over the ordered rational vector space. Negation
allows open half-spaces. The zero normal represents the constant true. -/
inductive ConeFormula (d : ℕ) where
  | half (a : QVec d)
  | neg (p : ConeFormula d)
  | conj (p q : ConeFormula d)

def ConeFormula.Holds : ConeFormula d → QVec d → Prop
  | .half a, x => 0 ≤ dotQ a x
  | .neg p, x => ¬ p.Holds x
  | .conj p q, x => p.Holds x ∧ q.Holds x

def HasConeFormula (S : Set (QVec d)) : Prop :=
  ∃ p : ConeFormula d, ∀ x, x ∈ S ↔ p.Holds x

def RatDefinableCone (C : RatCone d) : Prop :=
  HasConeFormula (C : Set (QVec d))

def AsymptoticallyDefinable (P : AddSubmonoid (ZVec d)) : Prop :=
  RatDefinableCone (coneOf P)

def AlmostSemilinear (S : Set (ZVec d)) : Prop :=
  ∃ (k : ℕ) (a : Fin k → ZVec d)
    (P : Fin k → AddSubmonoid (ZVec d)),
    (∀ i, AsymptoticallyDefinable (P i)) ∧
    S = ⋃ i, ({a i} + (P i : Set (ZVec d)))

/-- Lemma 4.3, M4.5, risks 5.6–5.7. Rational elimination must also
handle strict inequalities and inconsistent conjunctions. -/
theorem hasConeFormula_project {S : Set (QVec (d + e))}
    (h : HasConeFormula S) :
    HasConeFormula {y : QVec e | ∃ x : QVec d, Fin.append x y ∈ S} := by
  sorry

/-- Lemma 4.3, M4.5. Extension of an integer homomorphism to rational
coordinates and the exact image formula missing from M4.4. -/
theorem coneOf_map_image (f : ZVec d →+ ZVec e) :
    ∃ L : QVec d →ₗ[ℚ] QVec e,
      (∀ z, L (zToQ z) = zToQ (f z)) ∧
      ∀ P : AddSubmonoid (ZVec d),
        (coneOf (P.map f) : Set (QVec e)) = L '' (coneOf P : Set (QVec d)) := by
  sorry

/-- Lemma 4.3, M4.5. Intersection uses the finished `coneOf_inf`. -/
theorem asymptoticallyDefinable_inf {P Q : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (hQ : AsymptoticallyDefinable Q) :
    AsymptoticallyDefinable (P ⊓ Q) := by
  sorry

/-- Lemma 4.3, M4.5. Supremum of two period monoids is their sum. -/
theorem asymptoticallyDefinable_sup {P Q : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (hQ : AsymptoticallyDefinable Q) :
    AsymptoticallyDefinable (P ⊔ Q) := by
  sorry

/-- Lemma 4.3, M4.5. Includes projections and coordinate permutations. -/
theorem asymptoticallyDefinable_map {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) (f : ZVec d →+ ZVec e) :
    AsymptoticallyDefinable (P.map f) := by
  sorry

/-- Lemma 4.3, M4.5. Common-denominator elimination for the image of
a period monoid under a flattened periodic relation. -/
theorem asymptoticallyDefinable_relImage
    (P : AddSubmonoid (ZVec d)) (R : AddSubmonoid (ZVec (d + e)))
    (T : AddSubmonoid (ZVec e))
    (hP : AsymptoticallyDefinable P) (hR : AsymptoticallyDefinable R)
    (hT : ∀ y, y ∈ T ↔ ∃ x ∈ P, Fin.append x y ∈ R) :
    AsymptoticallyDefinable T := by
  sorry

/-- Lemma 3.12 via Lemma 4.3, M4.5. Restriction before closure also
retains the geometry on boundary faces. -/
theorem asymptoticallyDefinable_restrict {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) {C : RatCone d} (hC : C.FG) :
    AsymptoticallyDefinable (P ⊓ C.toAddSubmonoid.comap zToQ) := by
  sorry

/-- Lemma 4.4, M4.5, risk 5.6. Closure is taken inside `QVec d`. -/
theorem definableCone_closure_fg {C : RatCone d} (hC : RatDefinableCone C) :
    C.topologicalClosure.FG := by
  sorry

/-- Lemma 4.4, M4.5. Intersect the closed cone with the actual group hull. -/
theorem closedLin_fg {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P) : (closedLin P).FG := by
  sorry

/-- Lemma 4.5, M4.5, risk 5.2. A positive rational multiple of a
fixed base plus a direction of its component describes a cone piece. -/
theorem coneOf_periodic_union {k : ℕ} (P : AddSubmonoid (ZVec d))
    (a : Fin k → ZVec d) (D : Fin k → AddSubmonoid (ZVec d))
    (h : (P : Set (ZVec d)) = ⋃ i, ({a i} + (D i : Set (ZVec d)))) :
    ∀ x, x ∈ coneOf P ↔ x = 0 ∨
      ∃ (i : Fin k) (t : ℚ) (v : QVec d),
        0 < t ∧ v ∈ coneOf (D i) ∧ x = t • zToQ (a i) + v := by
  sorry

/-- Lemma 4.5, M4.5, risk 5.2. Apply elimination to the cone pieces. -/
theorem almostSemilinear_periodic_asymptoticallyDefinable
    (P : AddSubmonoid (ZVec d)) (h : AlmostSemilinear (P : Set (ZVec d))) :
    AsymptoticallyDefinable P := by
  sorry

/-- Lemma 4.6 transfer, M4.5. Images act separately on bases and periods. -/
theorem AlmostSemilinear.image_addMonoidHom {S : Set (ZVec d)}
    (h : AlmostSemilinear S) (f : ZVec d →+ ZVec e) :
    AlmostSemilinear (f '' S) := by
  sorry

/-- Lemma 4.10 transfer, M4.5. Bases may be translated by signed vectors. -/
theorem AlmostSemilinear.translate {S : Set (ZVec d)}
    (h : AlmostSemilinear S) (a : ZVec d) :
    AlmostSemilinear ((fun x => a + x) '' S) := by
  sorry

def Center (P : AddSubmonoid (ZVec d)) : Set (ZVec d) :=
  {v | ∀ g ∈ groupHull P, ∃ r : ℕ, ∀ n : ℕ, g + (r + n) • v ∈ P}

def PositiveSpanningCombinations (P : AddSubmonoid (ZVec d)) : Set (ZVec d) :=
  {v | v ∈ groupHull P ∧
    ∃ (k : ℕ) (p : Fin k → ZVec d) (a : Fin k → ℚ),
      (∀ i, p i ∈ P) ∧ (∀ i, 0 < a i) ∧
      Submodule.span ℚ (Set.range (fun i => zToQ (p i))) = (coneOf P).span ∧
      zToQ v = ∑ i, a i • zToQ (p i)}

/-- Lemma 4.8, M4.5. Empty spanning families are allowed in rank zero. -/
theorem center_eq_positive_spanning (P : AddSubmonoid (ZVec d)) :
    Center P = PositiveSpanningCombinations P := by
  sorry

/-- Lemma 4.9, M4.5, risk 5.6. A positive spanning presentation absorbs
small perturbations in its span, even with redundant columns. -/
theorem positive_coefficients_open_in_span {k : ℕ} (p : Fin k → QVec d)
    (a : Fin k → ℚ) (ha : ∀ i, 0 < a i) :
    ∃ U : Set (QVec d), IsOpen U ∧ (∑ i, a i • p i) ∈ U ∧
      ∀ x ∈ U, x ∈ Submodule.span ℚ (Set.range p) →
        ∃ c : Fin k → ℚ, (∀ i, 0 < c i) ∧ x = ∑ i, c i • p i := by
  sorry

/-- Lemma 4.9, M4.5. The center is stable under closed linearization. -/
theorem center_add_closedLin (P : AddSubmonoid (ZVec d)) :
    Center P + (closedLin P : Set (ZVec d)) = Center P := by
  sorry

/-- Lemma 4.7, M4.5. One shift works for every lattice offset and
every direction in the translated closed linearization. -/
theorem exists_center_translate (P : AddSubmonoid (ZVec d)) :
    ∃ p ∈ P, ∀ g ∈ groupHull P,
      ∀ x ∈ ({p} + (closedLin P : Set (ZVec d))),
        ∃ r : ℕ, ∀ n : ℕ, g + (r + n) • x ∈ P := by
  sorry

/-- Lemma 3.13, M4.5. A translated inclusion induces an unshifted
inclusion only after passing to closed linearizations. -/
theorem closedLin_le_of_translate {P Q : AddSubmonoid (ZVec d)}
    {a : ZVec d} (h : {a} + (P : Set (ZVec d)) ⊆ Q) :
    closedLin P ≤ closedLin Q := by
  sorry

end BvasReach.M4
