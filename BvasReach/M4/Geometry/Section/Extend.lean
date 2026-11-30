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

private theorem extendE1_mem_absorbOne
    (rules : List (ZVec d)) (F : Finset (NVec d)) (a : ZVec d) :
    a ∈ absorbOne rules F.toList ↔
      ∃ r ∈ rules, ∃ x ∈ F, a = r + BvasReach.toZ x := by
  simp only [absorbOne, List.mem_flatMap, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨r, hr, x, hx, h⟩
    exact ⟨r, hr, x, hx, h.symm⟩
  · rintro ⟨r, hr, x, hx, h⟩
    exact ⟨r, hr, x, hx, h.symm⟩

/-- arXiv:2609.15869 §4, definition preceding Lemma 4.1, plan §2.
Classify an initialized extended leaf, including both kinds of full cut. -/
theorem initial_extend_iff (F : Finset (NVec d)) (w : NVec d) :
    w ∈ Initial (extendByReachable b F) ↔
      w ∈ Initial b ∨
      (∃ r ∈ b.unaryRules, ∃ x ∈ F,
        BvasReach.toZ w = BvasReach.toZ x + r) ∨
      (∃ r ∈ b.binaryRules, ∃ x ∈ F, ∃ y ∈ F,
        BvasReach.toZ w = BvasReach.toZ x + BvasReach.toZ y + r) := by
  change BvasReach.toZ w ∈
    (b.1 ++ absorbOne b.unaryRules F.toList ++
      absorbOne (absorbOne b.binaryRules F.toList) F.toList) ↔ _
  simp only [List.mem_append, or_assoc, extendE1_mem_absorbOne]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · constructor
    · rintro ⟨r, hr, x, hx, hw⟩
      exact ⟨r, hr, x, hx, hw.trans (add_comm _ _)⟩
    · rintro ⟨r, hr, x, hx, hw⟩
      exact ⟨r, hr, x, hx, hw.trans (add_comm _ _)⟩
  · constructor
    · rintro ⟨s, ⟨r, hr, x, hx, hs⟩, y, hy, hw⟩
      refine ⟨r, hr, x, hx, y, hy, hw.trans ?_⟩
      rw [hs]
      ac_rfl
    · rintro ⟨r, hr, x, hx, y, hy, hw⟩
      refine ⟨r + BvasReach.toZ x, ⟨r, hr, x, hx, rfl⟩,
        y, hy, hw.trans ?_⟩
      ac_rfl

/-- arXiv:2609.15869 §4, definition preceding Lemma 4.1, plan §2.
A unary rule either keeps its original child or absorbs one binary child. -/
theorem unary_extend_iff (F : Finset (NVec d)) (a : ZVec d) :
    a ∈ (extendByReachable b F).unaryRules ↔
      a ∈ b.unaryRules ∨
      ∃ r ∈ b.binaryRules, ∃ x ∈ F, a = r + BvasReach.toZ x := by
  change a ∈ (b.unaryRules ++ absorbOne b.binaryRules F.toList) ↔ _
  rw [List.mem_append, extendE1_mem_absorbOne]

private theorem extendE1_irun_of_inductive_reach {c : Bvas d}
    (h : BvasReach.IsInductive b (ReachSet c)) (ρ : IRun b) :
    ∃ σ : IRun c, σ.tgt = ρ.tgt := by
  have hρ : ρ.tgt ∈ ReachSet b :=
    (mem_reachSet_iff_irun (b := b) (x := ρ.tgt)).mpr ⟨ρ, rfl⟩
  exact (mem_reachSet_iff_irun (b := c) (x := ρ.tgt)).mp
    (reachSet_subset_of_inductive h hρ)

/-- arXiv:2609.15869 §4, Proof 4.5, plan §2. Keeping every child
lifts an initialized run for any choice of `F`. -/
theorem lift_irun_extend (F : Finset (NVec d)) (α : IRun b) :
    ∃ η : IRun (extendByReachable b F), η.tgt = α.tgt := by
  refine extendE1_irun_of_inductive_reach (c := extendByReachable b F) ?_ α
  have hclosed := reachSet_inductive (extendByReachable b F)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha w hw
    have hi : w ∈ Initial b := by
      change BvasReach.toZ w ∈ b.1
      rwa [hw]
    exact initial_subset_reachSet
      ((initial_extend_iff (b := b) F w).mpr (Or.inl hi))
  · intro v hv r hr w hw
    exact hclosed.2.1 v hv r
      ((unary_extend_iff (b := b) F r).mpr (Or.inl hr)) w hw
  · exact hclosed.2.2

/-- arXiv:2609.15869 §4, Proof 4.5, plan §2. Reattach an initialized
witness at each removed occurrence, including occurrences in a new axiom. -/
theorem reattach_irun_extend (F : Finset (NVec d))
    (hF : (↑F : Set (NVec d)) ⊆ ReachSet b)
    (η : IRun (extendByReachable b F)) :
    ∃ α : IRun b, α.tgt = η.tgt := by
  refine extendE1_irun_of_inductive_reach (c := b) ?_ η
  have hclosed := reachSet_inductive b
  refine ⟨?_, ?_, ?_⟩
  · intro a ha w hw
    have hi : w ∈ Initial (extendByReachable b F) := by
      change BvasReach.toZ w ∈ (extendByReachable b F).1
      rwa [hw]
    rcases (initial_extend_iff (b := b) F w).mp hi with
      hbase | ⟨r, hr, x, hx, hcut⟩ | ⟨r, hr, x, hx, y, hy, hcut⟩
    · exact initial_subset_reachSet hbase
    · exact hclosed.2.1 x (hF hx) r hr w hcut
    · exact hclosed.2.2 x (hF hx) y (hF hy) r hr w hcut
  · intro v hv a ha w hw
    rcases (unary_extend_iff (b := b) F a).mp ha with
      horig | ⟨r, hr, x, hx, he⟩
    · exact hclosed.2.1 v hv a horig w hw
    · refine hclosed.2.2 v hv x (hF hx) r hr w (hw.trans ?_)
      rw [he]
      ac_rfl
  · exact hclosed.2.2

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
  classical
  by_contra hnone
  have uncovered (S : Finset (IRun b)) :
      ∃ α : IRun b, ∀ σ ∈ S, ¬ IRunEmb σ α := by
    by_contra h
    apply hnone
    refine ⟨S, ?_⟩
    intro α
    by_contra hα
    exact h ⟨α, fun σ hσ hemb => hα ⟨σ, hσ, hemb⟩⟩
  choose pick hpick using uncovered
  let seen : ℕ → Finset (IRun b) :=
    Nat.rec (motive := fun _ => Finset (IRun b)) ∅
      (fun _ S => insert (pick S) S)
  have mem_seen (i j : ℕ) : i < j → pick (seen i) ∈ seen j := by
    induction j with
    | zero =>
        intro hij
        omega
    | succ j ih =>
        intro hij
        change pick (seen i) ∈ insert (pick (seen j)) (seen j)
        by_cases h : i = j
        · subst i
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert.mpr (Or.inr (ih (by omega)))
  obtain ⟨i, j, hij, hemb⟩ :=
    irunEmb_wqo (b := b) (fun n => pick (seen n))
  exact hpick (seen j) (pick (seen i)) (mem_seen i j hij) hemb

noncomputable def basisTargets (S : Finset (IRun b)) : Finset (NVec d) := by
  classical
  exact S.image fun σ => σ.tgt

/-- arXiv:2609.15869, Lemma 4.1 and Proof 5.4, plan §2.
Every target used by the extension has an initialized witness. -/
theorem basisTargets_reachable (S : Finset (IRun b)) :
    (↑(basisTargets S) : Set (NVec d)) ⊆ ReachSet b := by
  classical
  intro x hx
  change x ∈ S.image (fun σ : IRun b => σ.tgt) at hx
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hx
  exact mem_reachSet_iff_irun.mpr ⟨σ, hσ⟩

end BvasReach.M4
