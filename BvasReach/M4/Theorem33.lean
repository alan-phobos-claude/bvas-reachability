import BvasReach.M4.MainTheorem
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic

namespace BvasReach.M4

open BranchingVAS

/-- Theorem 3.3, M4.12–M4.13. Well-founded descent starts at the
finite initial cover and ends at an inductive attractor inside `Φ`. -/
theorem semilinear_inductive_invariant {d : ℕ} (b : Bvas d) (Φ : Set (NVec d))
    (hΦ : IsSemilinearSet Φ) (hr : ReachSet b ⊆ Φ) :
    ∃ I : Set (NVec d), IsSemilinearSet I ∧ IsInductive b I ∧ I ⊆ Φ := by
  classical
  let Goal : Prop :=
    ∃ I : Set (NVec d), IsSemilinearSet I ∧ IsInductive b I ∧ I ⊆ Φ
  have descend (W : Finset (DirectedIRun b)) :
      ∀ s : SafetyWitness b Φ, s.nodes = W → Goal := by
    induction W using (witnessLT_wellFounded (b := b)).induction with
    | h W ih =>
      intro s hs
      by_cases he : s.nodes = ∅
      · exact ⟨s.attractor, s.semilinear, empty_witness_inductive s he, s.safe⟩
      · obtain ⟨t, ht⟩ := safetyWitness_step s hΦ hr (Finset.nonempty_iff_ne_empty.mpr he)
        exact ih t.nodes (hs ▸ ht) t rfl
  obtain ⟨s, _⟩ := initial_safetyWitness b Φ
  exact descend s.nodes s rfl

/-- Theorem 3.3, M4.13. Specialize to a singleton complement in the
natural orthant. Outside the orthant the universal invariant suffices. -/
theorem invariant_excluding_target (d : ℕ) (b : Bvas d) (t : ZVec d)
    (ht : ¬ b.Reachable t) :
    ∃ I : Set (NVec d), IsSemilinearSet I ∧ IsInductive b I ∧
      ∀ w ∈ I, toZ w ≠ t := by
  classical
  by_cases ht0 : 0 ≤ t
  · let c : NVec d := toN t
    have hc : toZ c = t := toZ_toN ht0
    have hsafe : ReachSet b ⊆ ({c} : Set (NVec d))ᶜ := by
      intro w hw
      change w ≠ c
      intro hwc
      have hreach := mem_reachSet_iff_reachable.mp hw
      exact ht (by simpa only [hwc, hc] using hreach)
    -- CHECK: IsSemilinearSet.singleton and IsSemilinearSet.compl at the pin.
    obtain ⟨I, hsl, hi, hsub⟩ :=
      semilinear_inductive_invariant b ({c} : Set (NVec d))ᶜ
        (IsSemilinearSet.singleton c).compl hsafe
    refine ⟨I, hsl, hi, ?_⟩
    intro w hw he
    have hne : w ≠ c := hsub hw
    exact hne (toZ_injective (he.trans hc.symm))
  · -- CHECK: IsSemilinearSet.univ and the finite-power AddMonoid.FG instance.
    refine ⟨Set.univ, IsSemilinearSet.univ, ?_, ?_⟩
    · exact (attractor_inductive_iff (attractor_univ b)).2 (fun _ _ => Set.mem_univ _)
    · intro w _ he
      exact ht0 (he ▸ toZ_nonneg w)

/-- Theorem 3.3, M4.13. The exact proposition consumed by M3. -/
theorem theorem33 : BvasReach.Theorem33 :=
  invariant_excluding_target

end BvasReach.M4
