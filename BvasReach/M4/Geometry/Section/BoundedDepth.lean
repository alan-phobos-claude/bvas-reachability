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

private theorem bdB1_tree_iff {b : Bvas d} {k : ℕ} {x : NVec d} :
    x ∈ DepthReach b k ↔
      ∃ p : Derivation b x, LeavesIn (Initial b) p.src ∧ p.branchDepth ≤ k := by
  constructor
  · rintro ⟨⟨⟨w, p⟩, hi⟩, ht, hd⟩
    change w = x at ht
    subst x
    exact ⟨p, hi, hd⟩
  · rintro ⟨p, hi, hd⟩
    exact ⟨⟨⟨x, p⟩, hi⟩, rfl, hd⟩

private theorem bdB1_leaf_depth {b : Bvas d} {k : ℕ} {x : NVec d}
    (hx : x ∈ Initial b) : x ∈ DepthReach b k := by
  exact bdB1_tree_iff.mpr
    ⟨.leaf x, (leavesIn_singleton (Initial b) x).mpr hx, Nat.zero_le k⟩

private theorem bdB1_replay {b : Bvas d} {k : ℕ} {y x : NVec d}
    (hy : y ∈ DepthReach b k) (h : VAS.CanReach b.unaryRules y x) :
    x ∈ DepthReach b k := by
  change Relation.ReflTransGen (VAS.Step b.unaryRules) y x at h
  induction h with
  | refl => exact hy
  | tail _ hstep ih =>
    obtain ⟨r, hr, hw⟩ := hstep
    obtain ⟨p, hi, hd⟩ := bdB1_tree_iff.mp ih
    exact bdB1_tree_iff.mpr ⟨.unary r hr p hw, hi, hd⟩

private theorem bdB1_base_init {b : Bvas d} {s : Unit × NVec d} :
    s ∈ (base b).init ↔ ∃ y ∈ Initial b, ((), y) = s := by
  classical
  change s ∈ (seeds b).map (fun y => ((), y)) ↔ _
  simp only [List.mem_map, seeds, Finset.mem_toList, Set.Finite.mem_toFinset]

private theorem bdB1_base_edge {b : Bvas d} {a : VASSEdge Unit d} :
    a ∈ (base b).edges ↔
      ∃ r ∈ b.unaryRules, (⟨(), r, ()⟩ : VASSEdge Unit d) = a := by
  change a ∈ b.unaryRules.map (fun r => (⟨(), r, ()⟩ : VASSEdge Unit d)) ↔ _
  exact List.mem_map

private theorem bdB1_base_of_tree {b : Bvas d} {x : NVec d}
    (p : Derivation b x) :
    LeavesIn (Initial b) p.src → p.branchDepth ≤ 0 →
      ((), x) ∈ (base b).ReachSet := by
  induction p with
  | leaf c =>
    intro hi _
    have hc := (leavesIn_singleton (Initial b) c).mp hi
    exact ⟨((), c), bdB1_base_init.mpr ⟨c, hc, rfl⟩, Relation.ReflTransGen.refl⟩
  | unary r hr p hw ih =>
    intro hi hd
    obtain ⟨s, hs, hpath⟩ := ih hi hd
    refine ⟨s, hs, Relation.ReflTransGen.tail hpath ?_⟩
    exact ⟨⟨(), r, ()⟩, bdB1_base_edge.mpr ⟨r, hr, rfl⟩, rfl, rfl, hw⟩
  | binary r hr p q hw ihp ihq =>
    intro _ hd
    change (max p.branchDepth q.branchDepth).succ ≤ 0 at hd
    omega

private theorem bdB1_project_base_path {b : Bvas d} {s t : Unit × NVec d}
    (h : (base b).CanReach s t) : VAS.CanReach b.unaryRules s.2 t.2 := by
  change Relation.ReflTransGen (base b).Step s t at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨a, ha, _, _, hw⟩ := hstep
    obtain ⟨r, hr, rfl⟩ := bdB1_base_edge.mp ha
    exact Relation.ReflTransGen.tail ih ⟨r, hr, hw⟩

/-- arXiv:2609.15869, Lemma 5.1, base case, plan §2. At depth zero
all initialized runs are unary chains, including the empty chain. -/
theorem base_slice (b : Bvas d) :
    DepthReach b 0 = (base b).slice (d := d) (e := 0) () := by
  apply Set.ext
  intro x
  change x ∈ DepthReach b 0 ↔
    ((), Fin.append x (0 : NVec 0)) ∈ (base b).ReachSet
  have hpad : Fin.append x (0 : NVec 0) = x := by
    funext i
    exact Fin.append_left x (0 : NVec 0) i
  rw [hpad]
  constructor
  · intro hx
    obtain ⟨p, hi, hd⟩ := bdB1_tree_iff.mp hx
    exact bdB1_base_of_tree p hi hd
  · rintro ⟨s, hs, hpath⟩
    obtain ⟨y, hy, rfl⟩ := bdB1_base_init.mp hs
    exact bdB1_replay (bdB1_leaf_depth hy) (bdB1_project_base_path hpath)

/-- A seed for the last unary chain at positive depth. -/
def SucSeed (b : Bvas d) (k : ℕ) (y : NVec d) : Prop :=
  y ∈ Initial b ∨
    ∃ r ∈ b.binaryRules, ∃ u ∈ DepthReach b k, ∃ v ∈ DepthReach b k,
      natToInt y = natToInt u + natToInt v + r

private theorem bdB1_strip_succ {b : Bvas d} (k : ℕ) {x : NVec d}
    (p : Derivation b x) :
    LeavesIn (Initial b) p.src → p.branchDepth ≤ k + 1 →
      ∃ y : NVec d, SucSeed b k y ∧ VAS.CanReach b.unaryRules y x := by
  induction p with
  | leaf c =>
    intro hi _
    exact ⟨c, Or.inl ((leavesIn_singleton (Initial b) c).mp hi),
      Relation.ReflTransGen.refl⟩
  | unary r hr p hw ih =>
    intro hi hd
    obtain ⟨y, hy, hpath⟩ := ih hi hd
    exact ⟨y, hy, Relation.ReflTransGen.tail hpath ⟨r, hr, hw⟩⟩
  | @binary u v w r hr p q hw _ _ =>
    intro hi hd
    obtain ⟨hp, hq⟩ := (leavesIn_append (Initial b) p.src q.src).mp hi
    have hm : max p.branchDepth q.branchDepth ≤ k :=
      Nat.le_of_succ_le_succ hd
    have hu : u ∈ DepthReach b k :=
      bdB1_tree_iff.mpr ⟨p, hp, le_trans (le_max_left _ _) hm⟩
    have hv : v ∈ DepthReach b k :=
      bdB1_tree_iff.mpr ⟨q, hq, le_trans (le_max_right _ _) hm⟩
    exact ⟨w, Or.inr ⟨r, hr, u, hu, v, hv, hw⟩, Relation.ReflTransGen.refl⟩

/-- arXiv:2609.15869, Lemma 5.1, successor case, plan §§2, 4.
Strip the maximal unary chain above the first leaf or binary root.
Conversely, replay its guarded steps above the seed run. -/
theorem depthReach_succ_iff (b : Bvas d) (k : ℕ) (x : NVec d) :
    x ∈ DepthReach b (k + 1) ↔
      ∃ y : NVec d, SucSeed b k y ∧ VAS.CanReach b.unaryRules y x := by
  constructor
  · intro hx
    obtain ⟨p, hi, hd⟩ := bdB1_tree_iff.mp hx
    exact bdB1_strip_succ k p hi hd
  · rintro ⟨y, hy, hpath⟩
    refine bdB1_replay ?_ hpath
    rcases hy with hi | ⟨r, hr, u, hu, v, hv, hw⟩
    · exact bdB1_leaf_depth hi
    · obtain ⟨p, hp, hdp⟩ := bdB1_tree_iff.mp hu
      obtain ⟨q, hq, hdq⟩ := bdB1_tree_iff.mp hv
      exact bdB1_tree_iff.mpr
        ⟨.binary r hr p q hw,
          (leavesIn_append (Initial b) p.src q.src).mpr ⟨hp, hq⟩,
          Nat.succ_le_succ (max_le hdp hdq)⟩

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
  classical
  letI : Fintype Q := V.states
  let component (i : Fin b.binaryRules.length) :=
    VASS.binaryDelta V out (b.binaryRules.get i)
  have hseed (y : NVec d) :
      SucSeed b k y ↔
        y ∈ seeds b ∨ ∃ i, y ∈ (component i).slice
          (d := d) (e := VASS.CopySpace d e) (VASS.deltaOut Q) := by
    unfold SucSeed
    rw [hV]
    apply or_congr
    · simp [seeds]
    · simp only [component, VASS.binaryDelta_slice_iff]
      constructor
      · rintro ⟨r, hr, hchildren⟩
        obtain ⟨i, hi⟩ := List.get_of_mem hr
        exact ⟨i, by simpa only [hi] using hchildren⟩
      · rintro ⟨i, hchildren⟩
        exact ⟨b.binaryRules.get i, List.get_mem b.binaryRules i, hchildren⟩
  apply Set.ext
  intro x
  simp only [depthReach_succ_iff b k x, hseed]
  exact (VASS.joinAtOutput_slice_iff (d := d) (e := VASS.CopySpace d e)
    component (fun _ => VASS.deltaOut Q) (seeds b) b.unaryRules x).symm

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
