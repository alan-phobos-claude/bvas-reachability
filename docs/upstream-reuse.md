# Reusable work in lefttosolve2/open-math-agents (audit 2026-11-28)

Searched all merged files (4,491 proofs, 4,458 statements, plus the reductions) at upstream commit `921fae0`, for BVAS-related topics. The search covered VAS/BVAS, semilinear sets and Presburger arithmetic, WQOs and Dickson/Higman/Kruskal, FG monoids, computability, automata, and cones (Farkas, Minkowski–Weyl, Carathéodory, Gordan).

**Licence:** the upstream repo declares **no licence**. Nothing may be copied verbatim into this Apache-2.0 repo without the authors' permission. Use these files as references for proof strategy only.

| Upstream file | What | Relevance |
|---|---|---|
| `proofs/mo-148821.lean`, §"Part 2" (~l. 218–460) | `rat_farkas`, a self-contained **rational Farkas lemma** by Fourier–Motzkin elimination (induction on the dimension), over ℚ with `Fintype` row sets; also a `Fintype` variant | **High for M4.4** (the rational polyhedral layer: `fgCone_iff_finite_halfspaces`, Minkowski–Weyl over ℚ). It confirms that a ~250-line FM-elimination route over ℚ works with this toolchain. |
| `proofs/TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.lean` (4.8k lines) | Tarski's theorem: Cohen–Hörmander quantifier elimination over ℝ, proved `Primrec` over Mathlib's encoding of first-order sentences | Low or medium. A template for `Primrec` over `ModelTheory` syntax, and possibly for M4.5 "definable cone" if that is ever stated through `FO(ℚ,+,≤)` formulas. M3 needed none of it. |
| `proofs/Erdos978…sub_two.lean` | `WellQuasiOrderedLE.finite_of_isAntichain` on minimal elements | Low; the same pattern M4.1 already uses. |

**Nothing found** for BVAS or VAS semantics, semilinear sets or Presburger arithmetic (Mathlib's `IsSemilinearSet` is unused upstream), Kruskal's tree theorem, Higman beyond Mathlib, Gordan's lemma or Hilbert bases of monoids, or Minkowski–Weyl. Hits on "VAS", "Presburger" and "Hilbert basis" were incidental: XOR as vector addition, the `omega` decision procedure in comments, and Hilbert-space bases.
