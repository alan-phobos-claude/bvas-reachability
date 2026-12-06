import BvasReach.M5.CompileCode
import BvasReach.M5.ReductionCorrect
import BvasReach.Ops.Small
import BvasReach.M4.Theorem33
import Mathlib.Computability.Reduce

namespace BvasReach.M5

/-- M5.6: the only backend invocation, using the proved M4 term. -/
private theorem compiledHit_decidable : ComputablePred Hit :=
  BvasReach.reachability_decidable_of_theorem33 BvasReach.M4.theorem33

theorem cutFree_decidable : ComputablePred (fun s : Sequent => CutFree s) :=
  ComputablePred.computable_of_manyOneReducible
    (show ManyOneReducible CutFree Hit from ⟨reduce, computable_reduce, cutFree_iff_hit⟩)
    compiledHit_decidable

theorem mell_manyOne : ManyOneReducible Provable Hit :=
  ⟨reduce, computable_reduce, provable_iff_hit⟩

/-- M5.6: full one-sided MELL, including both units and cut. -/
theorem provability_decidable : ComputablePred (fun s : Sequent => Provable s) :=
  ComputablePred.computable_of_manyOneReducible mell_manyOne compiledHit_decidable

end BvasReach.M5
