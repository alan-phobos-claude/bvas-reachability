import BvasReach.M4.Geometry.Section.Depth
import BvasReach.M4.Geometry.Section.VASS

/-!
# Bounded-depth initialized reachability is a VAS section

arXiv:2609.15869, Lemma 5.1. See `docs/M4.6-plan.md` §2, step 3,
and §4, structural reduction.
-/

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ}

namespace BoundedDepth

/-- Enumerate only nonnegative axioms. In particular a negative entry
cannot become an initial zero through integer-to-natural truncation. -/
noncomputable def seeds (b : Bvas d) : List (NVec d) :=
  (initial_finite b).toFinset.toList

/-- One state, initialized leaves, and precisely the original unary rules. -/
noncomputable def base (b : Bvas d) : VASS Unit (d + 0) :=
  { states := inferInstance
    init := (seeds b).map fun x => ((), x)
    edges := b.unaryRules.map fun r => ⟨(), r, ()⟩ }

/-- arXiv:2609.15869, Lemma 5.1, base case, plan §2. At depth zero
all initialized runs are unary chains, including the empty chain. -/
theorem base_slice (b : Bvas d) :
    DepthReach b 0 = (base b).slice (d := d) (e := 0) () := by
  sorry

/-- A seed for the last unary chain at positive depth. -/
def SucSeed (b : Bvas d) (k : ℕ) (y : NVec d) : Prop :=
  y ∈ Initial b ∨
    ∃ r ∈ b.binaryRules, ∃ u ∈ DepthReach b k, ∃ v ∈ DepthReach b k,
      natToInt y = natToInt u + natToInt v + r

/-- arXiv:2609.15869, Lemma 5.1, successor case, plan §§2, 4.
Strip the maximal unary chain above the first leaf or binary root.
Conversely, replay its guarded steps above the seed run. -/
theorem depthReach_succ_iff (b : Bvas d) (k : ℕ) (x : NVec d) :
    x ∈ DepthReach b (k + 1) ↔
      ∃ y : NVec d, SucSeed b k y ∧ VAS.CanReach b.unaryRules y x := by
  sorry

abbrev SucState (b : Bvas d) (Q : Type) :=
  Option (Fin b.binaryRules.length × VASS.DeltaState Q)

/-- One private binary product per binary rule occurrence. Nullary rules
enter the common output directly. Unary rules act only at that output. -/
noncomputable def succNet {e : ℕ} {Q : Type}
    (b : Bvas d) (V : VASS Q (d + e)) (out : Q) :
    VASS (SucState b Q) (d + VASS.CopySpace d e) := by
  letI : Fintype Q := V.states
  exact VASS.joinAtOutput
    (fun i : Fin b.binaryRules.length =>
      VASS.binaryDelta V out (b.binaryRules.get i))
    (fun _ => VASS.deltaOut Q) (seeds b) b.unaryRules

/-- arXiv:2609.15869, Lemma 5.1, Proof 5.2, plan §§2, 4.
The common output implements exactly the successor recurrence.
`none` is reached either directly from a seed or from one tagged product. -/
theorem succNet_slice {e : ℕ} {Q : Type}
    (b : Bvas d) (k : ℕ) (V : VASS Q (d + e)) (out : Q)
    (hV : DepthReach b k = V.slice out) :
    DepthReach b (k + 1) =
      (succNet b V out).slice (d := d) (e := VASS.CopySpace d e) none := by
  sorry

end BoundedDepth

/-- arXiv:2609.15869, Lemma 5.1, plan §2, step 3. Induct on the
depth bound while retaining the finite-control witness for the next product. -/
theorem bounded_depth_isVASSSection (b : Bvas d) (k : ℕ) :
    IsVASSSection (DepthReach b k) := by
  induction k with
  | zero =>
    exact ⟨0, Unit, BoundedDepth.base b, (), BoundedDepth.base_slice b⟩
  | succ k ih =>
    obtain ⟨e, Q, V, out, hV⟩ := ih
    exact ⟨VASS.CopySpace d e, BoundedDepth.SucState b Q,
      BoundedDepth.succNet b V out, none, BoundedDepth.succNet_slice b k V out hV⟩

/-- arXiv:2609.15869, Lemma 5.1 with the plan §4 finite-control encoding.
Bounded-depth reachability has an exact VAS section. -/
theorem bounded_depth_isVASSection (b : Bvas d) (k : ℕ) :
    IsVASSection (DepthReach b k) :=
  vassSection_isVASSection (bounded_depth_isVASSSection b k)

end BvasReach.M4
