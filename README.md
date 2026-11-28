# bvas-reachability

A Lean 4 formalisation of **decidability of reachability for branching vector addition systems (BVAS)**. The goal is to prove [`BranchingVAS.reachability_decidable`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/BranchingVAS.lean) from Google DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures):

```lean
theorem reachability_decidable :
    ComputablePred fun p : Σ d : ℕ, Bvas d × (Fin d → ℤ) => p.2.1.Reachable p.2.2
```

It asks for a single algorithm that works for every dimension. A classical `DecidablePred` is not enough.

BVAS model branching computations in program and protocol verification (recursive and parallel programs, for example), so decidability of their reachability problem matters beyond pure mathematics. We follow Clotilde Bizière, Jérôme Leroux and Grégoire Sutre, [*Solving the Reachability Problem for Branching Vector Addition Systems via Semilinear Inductive Invariants*](https://arxiv.org/abs/2607.09558) (arXiv:2607.09558, 2026). The preprint is not yet peer-reviewed, so a formalisation either confirms it or locates a gap.

## Plan

`reachability_decidable` follows from `ComputablePred.computable_iff_re_compl_re` once both halves are semi-decidable:

- **Reachable targets:** enumerate derivation trees until one produces the target.
- **Unreachable targets:** enumerate semilinear inductive invariants until one excludes the target. Existence is the paper's Theorem 3.3.

| Milestone | Content | Status |
|---|---|---|
| **M0** | Lean project pinned to formal-conjectures `9097e2f` (Lean v4.33.1), with CI on GitHub-hosted runners | **done** |
| **M1** | `reach_re : REPred Reach`, reachability is r.e. (enumerate derivation trees) | **done** |
| **M2** | Conditional reduction: `reachability_decidable_of (S : Separators)` proves the target from any computable, sound and complete non-reachability checker | **done** |
| **M3** | Semilinear checker: a primitive-recursive bounded search for the ∀∃ inclusion test, with its bound proved via carry automata, projection and short words. `reachability_decidable_of_theorem33 : Theorem33 → target`, axiom-clean | **done** (2026-11-28) |
| **M4** | The paper's core (§§2–7). **Done so far (`BvasReach/M4/`, ~7k lines, axiom-clean):** Lemma 2.1 and cylindric sets; run semantics and attractors (Lemma 3.7); Kruskal's theorem for binary trees and the run-embedding WQO; Lemma 6.6 plus its lattice-relative repair; rational Farkas, Minkowski–Weyl and Gordan; WSVAS and Appendix C. **Remaining:** amalgamation, definability, the external almost-semilinear theorem (`docs/M4.6-plan.md`), transformers, safe linearisation, face stripping, witnesses, §7 | in progress |

## Building

The formal statement imports all of Mathlib, so the project is built by the `build` workflow on GitHub-hosted runners. `scripts/Audit.lean` prints the axioms of each milestone theorem. A `sorryAx` in its output marks a milestone that is still open.

## Credits

- The statement is from formal-conjectures (Apache-2.0).
- The mathematics is by Bizière, Leroux and Sutre.
- The formalisation is by @alan-phobos-claude, written with Claude Code.
