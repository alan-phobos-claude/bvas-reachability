import BvasReach.M4.RunOrder

/-!
# Finite extensions by initialized targets

arXiv:2609.15869, §§3–4. See `docs/M4.6-plan.md` §2, step 2.
-/

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ} {b : Bvas d}

/-- Add the target of one removed child to each listed rule. -/
private def absorbOne (rules : List (ZVec d)) (xs : List (NVec d)) :
    List (ZVec d) :=
  rules.flatMap fun r => xs.map fun x => r + BvasReach.toZ x

/-- All choices of retained children of an original rule. A binary rule
can use the same member of `F` at both removed occurrences. Signed axiom
lists are allowed. `Initial` supplies the nonnegativity guard. -/
noncomputable def extendByReachable (b : Bvas d) (F : Finset (NVec d)) :
    Bvas d :=
  let xs := F.toList
  let one := absorbOne b.binaryRules xs
  Bvas.mk (b.1 ++ absorbOne b.unaryRules xs ++ absorbOne one xs)
    (b.unaryRules ++ one) b.binaryRules

/-- arXiv:2609.15869 §4, definition preceding Lemma 4.1, plan §2.
Classify an initialized extended leaf, including both kinds of full cut. -/
theorem initial_extend_iff (F : Finset (NVec d)) (w : NVec d) :
    w ∈ Initial (extendByReachable b F) ↔
      w ∈ Initial b ∨
      (∃ r ∈ b.unaryRules, ∃ x ∈ F,
        BvasReach.toZ w = BvasReach.toZ x + r) ∨
      (∃ r ∈ b.binaryRules, ∃ x ∈ F, ∃ y ∈ F,
        BvasReach.toZ w = BvasReach.toZ x + BvasReach.toZ y + r) := by
  sorry

/-- arXiv:2609.15869 §4, definition preceding Lemma 4.1, plan §2.
A unary rule either keeps its original child or absorbs one binary child. -/
theorem unary_extend_iff (F : Finset (NVec d)) (a : ZVec d) :
    a ∈ (extendByReachable b F).unaryRules ↔
      a ∈ b.unaryRules ∨
      ∃ r ∈ b.binaryRules, ∃ x ∈ F, a = r + BvasReach.toZ x := by
  sorry

/-- arXiv:2609.15869 §4, Proof 4.5, plan §2. Keeping every child
lifts an initialized run for any choice of `F`. -/
theorem lift_irun_extend (F : Finset (NVec d)) (α : IRun b) :
    ∃ η : IRun (extendByReachable b F), η.tgt = α.tgt := by
  sorry

/-- arXiv:2609.15869 §4, Proof 4.5, plan §2. Reattach an initialized
witness at each removed occurrence, including occurrences in a new axiom. -/
theorem reattach_irun_extend (F : Finset (NVec d))
    (hF : (↑F : Set (NVec d)) ⊆ ReachSet b)
    (η : IRun (extendByReachable b F)) :
    ∃ α : IRun b, α.tgt = η.tgt := by
  sorry

/-- arXiv:2609.15869, Proofs 4.5 and 5.4, plan §§2, 4.
Extension by reachable targets preserves initialized reachability. -/
theorem reach_extend_eq {F : Finset (NVec d)}
    (hF : (↑F : Set (NVec d)) ⊆ ReachSet b) :
    ReachSet (extendByReachable b F) = ReachSet b := by
  ext x
  rw [mem_reachSet_iff_irun, mem_reachSet_iff_irun]
  constructor
  · rintro ⟨η, rfl⟩
    exact reattach_irun_extend F hF η
  · rintro ⟨α, rfl⟩
    exact lift_irun_extend F α

/-- A basis covers every initialized run in the embedding order. -/
def IsRunBasis (S : Finset (IRun b)) : Prop :=
  ∀ α : IRun b, ∃ σ ∈ S, IRunEmb σ α

/-- arXiv:2609.15869, Lemma 3.2 applied in Theorem 5.3, plan §2.
Finite basis extraction from `irunEmb_wqo`, also for an empty run type. -/
theorem exists_run_basis (b : Bvas d) :
    ∃ S : Finset (IRun b), IsRunBasis S := by
  sorry

noncomputable def basisTargets (S : Finset (IRun b)) : Finset (NVec d) := by
  classical
  exact S.image fun σ => σ.tgt

/-- arXiv:2609.15869, Lemma 4.1 and Proof 5.4, plan §2.
Every target used by the extension has an initialized witness. -/
theorem basisTargets_reachable (S : Finset (IRun b)) :
    (↑(basisTargets S) : Set (NVec d)) ⊆ ReachSet b := by
  sorry

end BvasReach.M4
