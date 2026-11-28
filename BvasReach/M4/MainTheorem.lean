import BvasReach.M4.Witness
import BvasReach.M4.SafeLin
import BvasReach.M4.FaceStrip

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ} {b : Bvas d} {Φ : Set (NVec d)}

/-- Lemma 7.2, M4.12. Graft at the designated occurrence and keep the
resulting subrun as the edge witness. -/
theorem witness_successors_cover (s : SafetyWitness b Φ) {u : DirectedIRun b}
    (hu : u ∈ s.nodes) :
    ReachOne b (directedTargets u) (Initial b) ⊆
      s.attractor ∪ {x | ∃ v ∈ s.nodes, DirectedEdge u v ∧ x ∈ directedTargets v} := by
  sorry

/-- Lemma 7.3, M4.12. A common period translates both ends of the
initialized one-hole context. -/
theorem attractor_touches_successor {A : Set (NVec d)} {Q : AddSubmonoid (NVec d)}
    {u v : DirectedIRun b} (hA : Attractor b A) (hc : Cylindric Q A)
    (he : DirectedEdge u v) (hu : linearPeriodsNat u = Q)
    (hv : linearPeriodsNat v = Q) (ht : (A ∩ linearEnvelope u).Nonempty) :
    (A ∩ linearEnvelope v).Nonempty := by
  sorry

def bottomSafeSet (s : SafetyWitness b Φ) (Γ : Finset (DirectedIRun b)) :
    Set (NVec d) :=
  s.attractor ∪ (sccEnvelope Γ ∩ Φ)

/-- First half of Lemma 7.1, M4.12. These are the three safe-set
premises at the exact `I`, `T` and node used in Lemma 5.1. -/
theorem bottom_safe_bounds (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) {Γ : Finset (DirectedIRun b)}
    (hΓ : IsBottomSCC s.nodes Γ) {w : DirectedIRun b} (hw : w ∈ Γ) :
    IsSemilinearSet (bottomSafeSet s Γ) ∧
    ReachOne b (directedTargets w) (s.attractor ∪ ReachSet b) ⊆ bottomSafeSet s Γ ∧
    bottomSafeSet s Γ ⊆ (s.attractor ∪ ReachSet b) + (sccPeriods Γ : Set (NVec d)) := by
  sorry

def bottomReach (s : SafetyWitness b Φ) (w : DirectedIRun b) (p : NVec d) :
    Set (NVec d) :=
  ReachMany b ({w.base.tgt + p} + (linearPeriodsNat w : Set (NVec d)))
    (s.attractor ∪ ReachSet b)

/-- Lemmas 5.1 and 7.1, M4.12. Choose the safe shift from the actual
restricted run periods. -/
theorem bottom_safe_shift (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) {Γ : Finset (DirectedIRun b)}
    (hΓ : IsBottomSCC s.nodes Γ) {w : DirectedIRun b} (hw : w ∈ Γ) :
    ∃ p : NVec d, natToInt p ∈ w.periods ∧ bottomReach s w p ⊆ bottomSafeSet s Γ := by
  sorry

structure BottomExpansion (s : SafetyWitness b Φ) (Γ : Finset (DirectedIRun b)) where
  X : Set (NVec d)
  finitary : FinitaryCylindric (sccPeriods Γ) X
  subset_envelope : X ⊆ sccEnvelope Γ
  expanded_attractor : Attractor b (s.attractor ∪ X)
  safe : X ⊆ Φ
  cofinal : zImage (sccEnvelope Γ) ⊆ zImage X - (sccPeriodsZ Γ : Set (ZVec d))
  no_escape : ∀ x ∈ X, ∀ y ∈ sccEnvelope Γ \ X, ¬ ContextReach b x y

/-- Lemma 7.1, M4.12. Propagate contact around the component using the
cylindric attractor `bottomReach`, then intersect with the envelope. -/
theorem bottom_shift_cofinal (s : SafetyWitness b Φ) {Γ : Finset (DirectedIRun b)}
    (hΓ : IsBottomSCC s.nodes Γ) {w : DirectedIRun b} (hw : w ∈ Γ)
    {p : NVec d} (hp : natToInt p ∈ w.periods) :
    zImage (sccEnvelope Γ) ⊆
      zImage (bottomReach s w p ∩ sccEnvelope Γ) - (sccPeriodsZ Γ : Set (ZVec d)) := by
  sorry

/-- Lemma 7.1, M4.12. Expansion uses the standing §7 safety hypotheses. -/
theorem expand_bottom_scc (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) {Γ : Finset (DirectedIRun b)}
    (hΓ : IsBottomSCC s.nodes Γ) : Nonempty (BottomExpansion s Γ) := by
  sorry

/-- Integer lift of the one-hole relation. Both endpoints have natural
representatives. -/
def integerContext (b : Bvas d) (x y : ZVec d) : Prop :=
  ∃ a c : NVec d, natToInt a = x ∧ natToInt c = y ∧ ContextReach b a c

/-- Lemmas 6.3 and 7.5, M4.12. Only nonnegative periods translate
integer context witnesses. -/
theorem integerContext_diagonal (Q : AddSubmonoid (ZVec d))
    (hQ : ∀ q ∈ Q, 0 ≤ q) : Diagonal Q (integerContext b) := by
  sorry

def residualRuns (Γ : Finset (DirectedIRun b)) (S : Set (ZVec d)) : Set (IRun b) :=
  {r | (∃ w ∈ Γ, r ∈ w.concretization) ∧ toZ r.tgt ∈ S}

def stripRunLE (D : AddSubmonoid (ZVec d)) (r t : IRun b) : Prop :=
  IRunEmb r t ∧ PLe D (toZ r.tgt) (toZ t.tgt)

/-- Lemma 7.1, M4.12, risk 5.14. A finite basis internal to the strip
for the simultaneous order. Minimality is stated up to equivalence. -/
theorem residual_run_basis (Γ : Finset (DirectedIRun b)) (S : Set (ZVec d))
    (D : AddSubmonoid (ZVec d)) (hD : D.FG) (hS : FinitaryCylindric D S) :
    ∃ B : Finset (IRun b), (B : Set (IRun b)) ⊆ residualRuns Γ S ∧
      (∀ r ∈ residualRuns Γ S, ∃ t ∈ B, stripRunLE D t r) ∧
      ∀ t ∈ B, ∀ r ∈ residualRuns Γ S, stripRunLE D r t → stripRunLE D t r := by
  sorry

structure StripRefinement (Γ : Finset (DirectedIRun b))
    (fs : FaceEnumeration (coneOf (sccPeriodsZ Γ)))
    (S : Fin fs.length → Set (ZVec d)) where
  nodes : Fin fs.length → Finset (DirectedIRun b)
  origins : ∀ i, ∀ u ∈ nodes i, u.base ∈ residualRuns Γ (S i) ∧ u.cone = fs.face i
  basis : ∀ i, ∀ r ∈ residualRuns Γ (S i), ∃ u ∈ nodes i,
    stripRunLE (facePeriods (sccPeriodsZ Γ) (fs.face i)) u.base r

noncomputable def StripRefinement.allNodes {Γ : Finset (DirectedIRun b)}
    {fs : FaceEnumeration (coneOf (sccPeriodsZ Γ))}
    {S : Fin fs.length → Set (ZVec d)} (f : StripRefinement Γ fs S) :
    Finset (DirectedIRun b) := by
  classical
  exact Finset.univ.biUnion f.nodes

section Replacement

variable {s : SafetyWitness b Φ} {Γ : Finset (DirectedIRun b)}
variable {fs : FaceEnumeration (coneOf (sccPeriodsZ Γ))}
variable {S : Fin fs.length → Set (ZVec d)}

/-- Lemma 7.1, M4.12. Transfer both finitary sets to integers using
the common period monoid, and strip their difference. -/
theorem bottom_stripping (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (fs : FaceEnumeration (coneOf (sccPeriodsZ Γ))) :
    FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs
      (strips (sccPeriodsZ Γ) fs (zImage e.X) (zImage (sccEnvelope Γ))) := by
  sorry

/-- Lemma 7.1, M4.12. Package the finite product-order bases as nodes
whose cones are exactly the assigned faces. -/
theorem exists_stripRefinement (hΓ : IsBottomSCC s.nodes Γ)
    (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S) :
    Nonempty (StripRefinement Γ fs S) := by
  sorry

/-- Lemmas 7.4–7.5, M4.12, risk 5.14. Refinement stays inside a single
old concretization, and each embedded target difference is in the face monoid. -/
theorem refined_run_control (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {i : Fin fs.length} {u : DirectedIRun b}
    (hu : u ∈ f.nodes i) :
    (∃ w ∈ Γ, u.concretization ⊆ w.concretization) ∧
    ∀ r ∈ u.concretization, IRunEmb u.base r ∧
      toZ r.tgt - toZ u.base.tgt ∈ facePeriods (sccPeriodsZ Γ) (fs.face i) := by
  sorry

/-- Lemma 7.5, M4.12. Every target represented by a refined node
stays in its own strip. -/
theorem refined_targets_in_strip (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {i : Fin fs.length}
    (hc : Cylindric (facePeriods (sccPeriodsZ Γ) (fs.face i)) (S i))
    {u : DirectedIRun b} (hu : u ∈ f.nodes i) :
    zImage (directedTargets u) ⊆ S i := by
  sorry

/-- Lemma 7.5, M4.12. An outgoing edge to an old survivor would give
an outgoing edge from the old bottom component. -/
theorem refined_no_old_edge (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {u v : DirectedIRun b}
    (hu : u ∈ f.allNodes) (hv : v ∈ s.nodes) (hout : v ∉ Γ) :
    ¬ DirectedEdge u v := by
  sorry

/-- Lemma 7.5, M4.12, risks 5.13–5.14. No backward edge between strips. -/
theorem refined_edge_index (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) {i j : Fin fs.length} {u v : DirectedIRun b}
    (hu : u ∈ f.nodes i) (hv : v ∈ f.nodes j) (he : DirectedEdge u v) : i ≤ j := by
  sorry

/-- Lemma 7.5, M4.12, risk 5.14. Mutual paths in the replacement
graph force equal strip indices for their refined endpoints. -/
theorem refined_scc_index (W : Finset (DirectedIRun b)) (f : StripRefinement Γ fs S)
    (hclosed : ∀ u ∈ f.allNodes, ∀ v ∈ W, DirectedEdge u v → v ∈ f.allNodes)
    (horder : ∀ i j, ∀ u ∈ f.nodes i, ∀ v ∈ f.nodes j, DirectedEdge u v → i ≤ j)
    {i j : Fin fs.length} {u v : DirectedIRun b}
    (hu : u ∈ f.nodes i) (hv : v ∈ f.nodes j)
    (hp : NodePath W u v) (hq : NodePath W v u) : i = j := by
  sorry

/-- Lemma 7.1, M4.12, risk 5.14. Cofinality removes the whole-cone
strip. The second dimension comparison is only weak. -/
theorem refined_dimension (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) {u : DirectedIRun b} (hu : u ∈ f.allNodes) :
    u.cone.dim < (coneOf (sccPeriodsZ Γ)).dim ∧
    ∀ w ∈ Γ, (coneOf (sccPeriodsZ Γ)).dim ≤ w.cone.dim := by
  sorry

/-- Lemma 7.1, M4.12, risk 5.14. In dimension zero cofinality exhausts
the envelope, so there are no residual runs to cover. -/
theorem bottom_zero_residual (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hz : (coneOf (sccPeriodsZ Γ)).dim = 0) :
    e.X = sccEnvelope Γ := by
  sorry

/-- Lemma 7.1, M4.12. Coverage of old runs uses both comparisons in
the basis property to enter the new concretization. -/
theorem replacement_covers (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) :
    ∀ r : IRun b, r.tgt ∈ s.attractor ∪ e.X ∨
      ∃ w ∈ replaceNodes s.nodes Γ f.allNodes, r ∈ w.concretization := by
  sorry

/-- Lemma 7.1, M4.12. The specified expansion and replacement give
a smaller witness with the expanded attractor. -/
theorem replace_bottom_scc (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ) :
    ∃ t : SafetyWitness b Φ, t.attractor = s.attractor ∪ e.X ∧
      WitnessLT t.nodes s.nodes := by
  sorry

end Replacement

/-- Lemma 7.1, M4.12. One strict witness reduction at fixed `Φ`. -/
theorem safetyWitness_step (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) (hne : s.nodes.Nonempty) :
    ∃ t : SafetyWitness b Φ, WitnessLT t.nodes s.nodes := by
  sorry

end BvasReach.M4
