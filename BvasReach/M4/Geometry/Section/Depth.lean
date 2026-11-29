import BvasReach.M4.Geometry.Section.Extend
import BvasReach.M4.Amalgamation

/-!
# Bounded branching depth after extension

arXiv:2609.15869, Lemma 4.1 and Claim 3. See `docs/M4.6-plan.md`
§2, step 2, and §4, structural reduction.
-/

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ} {b : Bvas d}

def Derivation.branchDepth :
    {x : NVec d} → Derivation b x → ℕ
  | _, .leaf _ => 0
  | _, .unary _ _ p _ => p.branchDepth
  | _, .binary _ _ p q _ => (max p.branchDepth q.branchDepth).succ

def IRun.branchDepth (α : IRun b) : ℕ :=
  α.val.2.branchDepth

def DepthReach (b : Bvas d) (k : ℕ) : Set (NVec d) :=
  {x | ∃ α : IRun b, α.tgt = x ∧ α.branchDepth ≤ k}

/-- arXiv:2609.15869, Proof 5.4, plan §2. Forget the depth bound. -/
theorem depthReach_subset_reachSet (b : Bvas d) (k : ℕ) :
    DepthReach b k ⊆ ReachSet b :=
  fun _ ⟨α, ht, _⟩ => mem_reachSet_iff_irun.mpr ⟨α, ht⟩

namespace DepthReduction

def SameTargetSize (α β : IRun b) : Prop :=
  α.tgt = β.tgt ∧ α.size = β.size

/-- Ordered child occurrences with their inherited initialization proofs. -/
def childrenOf :
    {x : NVec d} → (p : Derivation b x) →
      LeavesIn (Initial b) p.src → List (IRun b)
  | _, .leaf _, _ => []
  | _, .unary _ _ p _, h => [⟨⟨_, p⟩, h⟩]
  | _, .binary _ _ p q _, h =>
      let hs := (leavesIn_append (Initial b) p.src q.src).mp h
      [⟨⟨_, p⟩, hs.1⟩, ⟨⟨_, q⟩, hs.2⟩]

def children (α : IRun b) : List (IRun b) :=
  childrenOf α.val.2 α.property

abbrev Slot (α : IRun b) := Fin (children α).length

def child (α : IRun b) (i : Slot α) : IRun b :=
  (children α).get i

noncomputable def outsideCount (F : Finset (NVec d)) (α : IRun b) : ℕ := by
  classical
  exact ((children α).filter fun β => decide (β.tgt ∉ F)).length

def MinimalOutside (F : Finset (NVec d)) (α : IRun b) : Prop :=
  ∀ β : IRun b, SameTargetSize α β → outsideCount F α ≤ outsideCount F β

/-- The paper's `R(α)`. The subrun is taken in an arbitrary representative
of the target-and-size class. -/
noncomputable def support (S : Finset (IRun b)) (α : IRun b) :
    Finset (IRun b) := by
  classical
  exact S.filter fun σ =>
    ∃ β τ : IRun b,
      SameTargetSize α β ∧ Subrun τ.val β.val ∧ IRunEmb σ τ

/-- Claim 3's induction conclusion. The strict bound matters at a binary root. -/
def HasRepresentative (S : Finset (IRun b)) (α : IRun b) : Prop :=
  ∃ η : IRun (extendByReachable b (basisTargets S)),
    η.tgt = α.tgt ∧ η.branchDepth < (support S α).card

/-- arXiv:2609.15869, Lemma 4.1, plan §2. Support depends only on
the target and the number of nodes. -/
theorem support_congr (S : Finset (IRun b)) {α β : IRun b}
    (h : SameTargetSize α β) : support S α = support S β := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, plan §2. A basis element below the
whole run witnesses nonempty support. -/
theorem support_nonempty {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) : (support S α).Nonempty := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, plan §2. Plug an equivalent
representative into the context witnessing the subrun. -/
theorem support_subset_of_subrun (S : Finset (IRun b)) {α β : IRun b}
    (h : Subrun α.val β.val) : support S α ⊆ support S β := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, plan §2. Every indexed
child is an actual subrun and lies within the strong induction hypothesis. -/
theorem child_subrun_size (α : IRun b) (i : Slot α) :
    Subrun (child α i).val α.val ∧ (child α i).size < α.size := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, plan §2. Choose a representative
minimizing the number of outside child occurrences. -/
theorem exists_minimal_outside (F : Finset (NVec d)) (α : IRun b) :
    ∃ β : IRun b, SameTargetSize α β ∧ MinimalOutside F β := by
  sorry

/-- arXiv:2609.15869, Lemmas 3.4 and 4.1, Figure 4, plan §2.
Amalgamate at the witnessed occurrence in the representative of child `i`
and replace child `j` by `σ`. The balances preserve the whole target and size. -/
theorem transfer_to_sibling {S : Finset (IRun b)} (α : IRun b)
    (i j : Slot α) (hne : i ≠ j)
    (hi : (child α i).tgt ∉ basisTargets S)
    (hj : (child α j).tgt ∉ basisTargets S)
    {σ : IRun b} (hemb : IRunEmb σ (child α j))
    (hsupp : σ ∈ support S (child α i)) :
    ∃ β : IRun b, SameTargetSize α β ∧
      outsideCount (basisTargets S) β < outsideCount (basisTargets S) α := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, plan §2. A basis element
below the other child witnesses strict inclusion at a minimizing binary root. -/
theorem child_support_strict {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) (hm : MinimalOutside (basisTargets S) α)
    (htwo : 2 ≤ outsideCount (basisTargets S) α) (i : Slot α) :
    support S (child α i) ⊂ support S α := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, first case, plan §2.
Cut all children in `F` and use the representative of the sole survivor
if there is one. This also handles leaves and fully cut roots. -/
theorem cut_at_most_one {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) (hcount : outsideCount (basisTargets S) α ≤ 1)
    (ih : ∀ i : Slot α, (child α i).tgt ∉ basisTargets S →
      HasRepresentative S (child α i)) :
    HasRepresentative S α := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, second case, plan §2.
Strict support decrease at both children pays for the binary root. -/
theorem keep_two {S : Finset (IRun b)} (α : IRun b)
    (htwo : 2 ≤ outsideCount (basisTargets S) α)
    (hstrict : ∀ i : Slot α, support S (child α i) ⊂ support S α)
    (ih : ∀ i : Slot α, HasRepresentative S (child α i)) :
    HasRepresentative S α := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, Claim 3, plan §2. Strong induction
on size after choosing the minimizing representative at the current size. -/
theorem representative_lt_support {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) : HasRepresentative S α := by
  sorry

/-- arXiv:2609.15869, Lemma 4.1, plan §2. The cardinal bound is local
to the basis argument. If the basis is empty, `IsRunBasis` excludes `α`. -/
theorem basis_depth_bound {S : Finset (IRun b)} (hS : IsRunBasis S)
    (α : IRun b) :
    α.tgt ∈ DepthReach (extendByReachable b (basisTargets S)) (S.card - 1) := by
  sorry

end DepthReduction

/-- arXiv:2609.15869, Lemma 4.1 and Proof 5.4, plan §§2, 4.
An existential depth bound for a reachability-preserving extension. -/
theorem exists_bounded_depth_extension (b : Bvas d) :
    ∃ F : Finset (NVec d), ∃ k : ℕ,
      (↑F : Set (NVec d)) ⊆ ReachSet b ∧
      ReachSet b = DepthReach (extendByReachable b F) k := by
  sorry

end BvasReach.M4
