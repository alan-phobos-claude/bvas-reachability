import BvasReach.M4.Geometry.Interface
import BvasReach.M4.Amalgamation

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ}

def ContextRel (b : Bvas d) : Set (NVec (d + d)) :=
  {v | ∃ x y : NVec d, v = Fin.append x y ∧ ContextReach b x y}

def markerPair {α : Type*} (a t : α) : Fin 2 → α :=
  fun j => if j = 0 then a else t

def doubleVec {α : Type*} (a t : α) (x y : Fin d → α) :
    Fin (2 + (d + d)) → α :=
  Fin.append (markerPair a t) (Fin.append x y)

def double (b : Bvas d) : Bvas (2 + (d + d)) :=
  let lift := fun r : ZVec d => doubleVec 0 0 0 r
  let generators := fun a t : ℤ => List.ofFn fun i : Fin d =>
    let u : ZVec d := fun j => if j = i then 1 else 0
    doubleVec a t u u
  { axioms := [doubleVec 1 0 (0 : ZVec d) 0, doubleVec 0 1 (0 : ZVec d) 0]
        ++ b.axioms.map lift
    unaryRules := b.unaryRules.map lift ++ generators (-1) 1 ++ generators 1 (-1)
    binaryRules := b.binaryRules.map lift }

def markerLift (R : Set (NVec (d + d))) : Set (NVec (2 + (d + d))) :=
  (fun v => Fin.append (markerPair (1 : ℕ) 0) v) '' R

def projectXY {α : Type*} (v : Fin (2 + (d + d)) → α) : Fin (d + d) → α :=
  fun i => v (Fin.natAdd 2 i)

/-- Lemma 4.6, M4.6.1/M4.7, risk 5.8. A mass-zero run has only
ordinary initial leaves and cannot execute a counter generator. -/
theorem double_reach_zero (b : Bvas d) (x y : NVec d) :
    doubleVec 0 0 x y ∈ ReachSet (double b) ↔ x = 0 ∧ y ∈ ReachSet b := by
  sorry

/-- Lemma 4.6, M4.6.1/M4.7, risk 5.8. In the converse, collect the
generator increments on the unique marked branch at its source. -/
theorem double_reach_one (b : Bvas d) (a t : ℕ) (hm : a + t = 1)
    (x y : NVec d) :
    doubleVec a t x y ∈ ReachSet (double b) ↔ ContextReach b x y := by
  sorry

/-- Lemma 4.6, M4.7, risk 5.8. Fix the marker and retain the supplied mask. -/
theorem markerLift_semilinear {R : Set (NVec (d + d))}
    (hR : IsSemilinearSet R) : IsSemilinearSet (markerLift R) := by
  sorry

/-- Lemma 4.6, M4.7, risk 5.8. Semantic projection before any use of geometry. -/
theorem double_mask_projection (b : Bvas d) (R : Set (NVec (d + d))) :
    projectXY '' (ReachSet (double b) ∩ markerLift R) = ContextRel b ∩ R := by
  sorry

/-- Lemma 4.6, M4.7, risk 5.8. The only geometry premise concerns the
doubled system. Its mask in the proof is `markerLift R`. -/
theorem contextRel_inter_of_double_geometry (b : Bvas d)
    (h : ReachIntersectionGeometry (double b))
    (R : Set (NVec (d + d))) (hR : IsSemilinearSet R) :
    AlmostSemilinear (zImage (ContextRel b ∩ R)) := by
  sorry

/-- Lemma 4.6, M4.7. Discharge the doubled-system premise using M4.6. -/
theorem contextRel_inter_almostSemilinear (b : Bvas d)
    (R : Set (NVec (d + d))) (hR : IsSemilinearSet R) :
    AlmostSemilinear (zImage (ContextRel b ∩ R)) := by
  sorry

def transformerPairs (b : Bvas d) (c : NVec d) : Set (ZVec (d + d)) :=
  {v | ∃ x y : NVec d, v = Fin.append (natToInt x) (natToInt y) ∧
    ContextReach b (c + x) (c + y)}

/-- Lemma 4.10, M4.7. Composition of two translated one-hole contexts. -/
theorem transformerPairs_add (b : Bvas d) (c : NVec d)
    {u v : ZVec (d + d)} (hu : u ∈ transformerPairs b c)
    (hv : v ∈ transformerPairs b c) : u + v ∈ transformerPairs b c := by
  sorry

/-- Lemma 4.10, M4.7. The identity context gives the zero pair. -/
theorem transformerPairs_zero (b : Bvas d) (c : NVec d) :
    0 ∈ transformerPairs b c := by
  sorry

def Transformer (b : Bvas d) (c : NVec d) : AddSubmonoid (ZVec (d + d)) where
  carrier := transformerPairs b c
  zero_mem' := transformerPairs_zero b c
  add_mem' := transformerPairs_add b c

/-- Lemma 4.10, M4.7. Translate the restricted relation in integers. -/
theorem transformer_mask (b : Bvas d) (c : NVec d) :
    (Transformer b c : Set (ZVec (d + d))) =
      (fun z => z - natToInt (Fin.append c c)) ''
        zImage (ContextRel b ∩ {v | Fin.append c c ≤ v}) := by
  sorry

/-- Lemma 4.10, M4.7, risks 5.2 and 5.8. -/
theorem transformer_asymptoticallyDefinable (b : Bvas d) (c : NVec d) :
    AsymptoticallyDefinable (Transformer b c) := by
  sorry

variable {b : Bvas d}

def embeddingDeltas (r : Run b) : Set (ZVec d) :=
  {z | ∃ s : IRun b, RunEmb r s.val ∧ z = toZ s.tgt - toZ r.tgt}

/-- Lemma 3.10 applied in Lemma 4.11, M4.7. Amalgamation realizes
the sum as a single embedding increment. -/
theorem embeddingDeltas_add (r : IRun b) {x y : ZVec d}
    (hx : x ∈ embeddingDeltas r.val) (hy : y ∈ embeddingDeltas r.val) :
    x + y ∈ embeddingDeltas r.val := by
  sorry

def runPeriods (r : IRun b) : AddSubmonoid (ZVec d) where
  carrier := embeddingDeltas r.val
  zero_mem' := ⟨r, irunEmb_refl r, (sub_self _).symm⟩
  add_mem' := embeddingDeltas_add r

def transformerImage (b : Bvas d) (c : NVec d) (S : Set (ZVec d)) :
    Set (ZVec d) :=
  {y | ∃ x ∈ S, Fin.append x y ∈ Transformer b c}

/-- Lemma 4.11, M4.7. The nullary sum is the singleton zero. -/
theorem embeddingDeltas_leaf (c : NVec d) (hc : c ∈ Initial b) :
    embeddingDeltas (⟨c, .leaf c⟩ : Run b) = transformerImage b c {0} := by
  sorry

/-- Lemma 4.11, M4.7, risk 5.4. Root matching retains the unary action. -/
theorem embeddingDeltas_unary {x y : NVec d} (r : ZVec d)
    (hr : r ∈ b.unaryRules) (p : Derivation b x)
    (hp : LeavesIn (Initial b) p.src) (hy : toZ y = toZ x + r) :
    embeddingDeltas (⟨y, .unary r hr p hy⟩ : Run b) =
      transformerImage b y (embeddingDeltas ⟨x, p⟩) := by
  sorry

/-- Lemma 4.11, M4.7, risks 5.4–5.5. Sum the increments of the
two matched children before applying the root transformer. -/
theorem embeddingDeltas_binary {x y z : NVec d} (r : ZVec d)
    (hr : r ∈ b.binaryRules) (p : Derivation b x) (q : Derivation b y)
    (hp : LeavesIn (Initial b) p.src) (hq : LeavesIn (Initial b) q.src)
    (hz : toZ z = toZ x + toZ y + r) :
    embeddingDeltas (⟨z, .binary r hr p q hz⟩ : Run b) =
      transformerImage b z (embeddingDeltas ⟨x, p⟩ + embeddingDeltas ⟨y, q⟩) := by
  sorry

/-- Lemma 4.11, M4.7. Structural induction with the three root equations. -/
theorem runPeriods_asymptoticallyDefinable (r : IRun b) :
    AsymptoticallyDefinable (runPeriods r) := by
  sorry

structure DirectedIRun (b : Bvas d) where
  base : IRun b
  cone : RatCone d
  cone_fg : cone.FG
  cone_nonneg : ∀ x ∈ cone, 0 ≤ x

def DirectedIRun.concretization (w : DirectedIRun b) : Set (IRun b) :=
  {r | IRunEmb w.base r ∧ zToQ (toZ r.tgt - toZ w.base.tgt) ∈ w.cone}

def DirectedIRun.periods (w : DirectedIRun b) : AddSubmonoid (ZVec d) :=
  runPeriods w.base ⊓ w.cone.toAddSubmonoid.comap zToQ

def DirectedIRun.linearPeriods (w : DirectedIRun b) : AddSubmonoid (ZVec d) :=
  closedLin w.periods

def linearPeriodsNat (w : DirectedIRun b) : AddSubmonoid (NVec d) :=
  w.linearPeriods.comap natToInt

def directedTargets (w : DirectedIRun b) : Set (NVec d) :=
  IRun.tgt '' w.concretization

def linearEnvelope (w : DirectedIRun b) : Set (NVec d) :=
  {w.base.tgt} + (linearPeriodsNat w : Set (NVec d))

def DirectedEdge (u v : DirectedIRun b) : Prop :=
  ∃ α ∈ u.concretization, ∃ β ∈ v.concretization, Subrun α.val β.val

def rebase (w : DirectedIRun b) (r : IRun b) : DirectedIRun b :=
  { w with base := r }

/-- Lemma 3.12 and §4.2, M4.7. Exact targets with their original periods. -/
theorem directedTargets_eq (w : DirectedIRun b) :
    directedTargets w = {w.base.tgt} + (w.periods.comap natToInt : Set (NVec d)) := by
  sorry

/-- Lemma 3.12, M4.7. The restricted monoid supplies the almost-linear
input to safe linearization. -/
theorem directed_periods_asymptoticallyDefinable (w : DirectedIRun b) :
    AsymptoticallyDefinable w.periods := by
  sorry

/-- Lemma 3.12, M4.7. The integer and natural presentations have the
same periods, including after closure. -/
theorem directed_periods_transport (w : DirectedIRun b) :
    (w.periods.comap natToInt).map natToInt = w.periods ∧
    (linearPeriodsNat w).map natToInt = w.linearPeriods := by
  sorry

/-- Lemma 3.12, M4.7. Closed linear periods are finitely generated. -/
theorem directed_linearPeriods_fg (w : DirectedIRun b) : w.linearPeriods.FG := by
  sorry

/-- Lemma 3.13, M4.7, risk 5.5. Retain the shift arising from the
actual larger occurrence before taking the closed linearization. -/
theorem directed_edge_shift {u v : DirectedIRun b} (h : DirectedEdge u v)
    (hC : u.cone ≤ v.cone) :
    ∃ z ∈ v.periods, {z} + (u.periods : Set (ZVec d)) ⊆ v.periods := by
  sorry

/-- Lemma 3.13, M4.7. Monotonicity along a cone-compatible edge. -/
theorem directed_linearPeriods_mono {u v : DirectedIRun b}
    (h : DirectedEdge u v) (hC : u.cone ≤ v.cone) :
    u.linearPeriods ≤ v.linearPeriods := by
  sorry

/-- Lemma 7.4, M4.7. Both containment of runs and control of the
rebased increments are needed when a node receives a smaller face. -/
theorem directed_rebase {w : DirectedIRun b} {r : IRun b}
    (hr : r ∈ w.concretization) :
    (rebase w r).concretization ⊆ w.concretization ∧
    (rebase w r).periods ≤ w.linearPeriods := by
  sorry

end BvasReach.M4
