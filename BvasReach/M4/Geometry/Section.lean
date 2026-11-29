import BvasReach.M4.Geometry.Section.BoundedDepth

/-!
# M4.6, structural half: BVAS reachability is a VAS section

Bizière–Leroux–Sutre, FoSSaCS 2026 Theorem 12 = arXiv:2609.15869
Theorem 5.3. The finite extension supplies the system to which Lemma 5.1
applies. See `docs/M4.6-plan.md` §2, steps 1–3, and §4.
-/

namespace BvasReach.M4

open BranchingVAS

variable {d : ℕ}

/-- FoSSaCS 2026 Theorem 12 (arXiv:2609.15869 Theorem 5.3): initialized BVAS reachability is a
VAS section. Must not use any BVAS transformer geometry (M4.6 plan §3). -/
theorem bvas_reach_isVASSection (b : Bvas d) : IsVASSection (ReachSet b) := by
  obtain ⟨F, k, _, h⟩ := exists_bounded_depth_extension b
  rw [h]
  exact bounded_depth_isVASSection (extendByReachable b F) k

end BvasReach.M4
