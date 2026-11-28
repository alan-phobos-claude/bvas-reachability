# Progress log and working protocol

This is a multi-day, multi-session project. This file and `README.md` (the roadmap) are the source of truth for whoever picks it up next.

## Working protocol

1. **Pick a task.** Take the first unchecked task under *Next tasks*.
2. **Write and push.** Write the Lean in small, compiling steps, and push to a branch (or `main` for small, safe steps). Builds run in CI, never on the development box, because the statement imports all of Mathlib.
3. **Read the results.** Use `gh run view --log-failed` for errors. The run summary shows the axiom audit.
4. **When stuck,** after about 3 CI iterations on the same goal, spend one **medium-effort** Astra call on it.
5. **Use Astra sparingly.** Spend high-effort calls only on a new milestone's plan. Keep to about 3–4 Astra calls a day, and log each one below.
6. **Log and continue.** Update this file (done, next, blockers) before stopping.

## Status

- **M0** (infrastructure): **done.** CI is green: a full Mathlib cache plus formal-conjectures builds in about 6 min on GitHub runners (run 46061735668).
- **M1** (reachability is r.e.): **done.** `BvasReach.reach_re : REPred Reach`, axiom-clean (propext, Classical.choice, Quot.sound). `BvasReach/RE.lean` (~740 lines) is Astra's draft, fixed by Opus in 3 CI rounds (12 errors, then 2, then 0).
- **M2** (reduction): **done.** `BvasReach.reachability_decidable_of : Separators → <the formal-conjectures target>`, axiom-clean. So the whole remaining gap is to construct one `Separators`: M3 for the computable checker, M4 for completeness via Theorem 3.3.
- **M3.1:** **done**. The target now follows from `SemilinearOps` (three computable operations: `incl`, `shift`, `sum`) plus `Theorem33`.
- **M3/M4 interface:** **done** (`BvasReach/Invariant.lean`). `IsInductive`, `mem_of_reachable` (soundness), `Theorem33` (M4, stated with Mathlib's `IsSemilinearSet`), `Checker` (M3), and `reachability_decidable_of_checker : Checker → Theorem33 → target` are all axiom-clean.
- **M3** (checker): **done** (2026-11-28). `BvasReach.reachability_decidable_of_theorem33 : Theorem33 → <the formal-conjectures target>`, axiom-clean. The decider is a primitive-recursive bounded search, and its bound comes from automata (`Ops/*.lean`, about 1.7k lines). **Only M4 (Theorem 3.3) remains.**
- **M3** (checker): Mathlib already has semilinear sets, Presburger syntax and Ginsburg–Spanier definability (docs/M3-mathlib-audit.md), but no decision procedure. M3 therefore means: Presburger formulas as codes, plus a computable, correct decision procedure for Presburger sentences over ℕ, which is Mathlib's own TODO. Astra's original design is in docs/M3-design.md.

## Next tasks

- [x] M0: get the first CI build green, then commit `lake-manifest.json` for reproducibility
- [x] M1: `reach_re`
- [x] M2: `Separators` interface and `reachability_decidable_of`
- [x] M3: audit the pinned Mathlib (docs/M3-mathlib-audit.md), and refine `Separators` into `Checker` (M3) + `Theorem33` (M4)
- [x] M3.1 (glue): `BvasReach/Checker.lean`. Codes are lists of linear sets; `SemilinearCode.represent` and `checkerOfOps` give `reachability_decidable_of_ops : SemilinearOps → Theorem33 → target`, axiom-clean. Astra's draft, fixed by Opus in 2 CI rounds (4 errors, then 0).: a Primcodable code type for semilinear subsets of ℕ^d (lists of linear sets), `denote`, `Checker.represent` from Mathlib's `IsSemilinearSet`, and `checkerOfOps : SemilinearOps → Checker`. `SemilinearOps` is the minimal interface of computable semilinear operations, as hypotheses.
- [x] M3.2a: `SemilinearOps.sum`. `BvasReach/Ops/Sum.lean` has `sumCode`, `sumCode_spec` and `computable_sumCode` (primitive recursive), axiom-clean, green on the first CI run.
- [x] M3.2b: **removed `shift`** (2026-11-28). `incl` and `shift` are folded into one `inclShift d r a b`, meaning "every w ∈ ℕ^d with w = v + r, for v ∈ ⟦a⟧, lies in ⟦b⟧". All four separator tests are instances of it. `Ops/Assemble.lean` defines `InclShiftDecider` and proves `reachability_decidable_of_decider : InclShiftDecider → Theorem33 → target`, axiom-clean.
- [ ] M3.2c: build an `InclShiftDecider`, the only M3 work left. It decides the ∀∃ Presburger sentence `∀ λ, (b + Pλ + r ≥ 0) → ∃ μ, b + Pλ + r = b' + Qμ`, for one linear set of `a` against the union `b`, then over all linear sets of `a`.
  - **Candidate algorithms:** Cooper quantifier elimination on a small formula syntax; automata over LSB-first binary (Mathlib has DFA/NFA); or direct semilinear algorithms (Hilbert bases and complements).
  - **Chosen** (Astra, 2026-11-28; docs/M3.2c-plan.md): automata are used only inside the correctness proof, to get an explicit counterexample bound, and the decider is a bounded search over lists, so it's trivially Primrec. Estimated at 1.6k–2.8k lines.
  - **Plan order:** (1) coefficients, (2) the bound and list primitives with their Primrec proofs, (3) binary encoding and scalar carry automata, (4) vector equation automata and membership projection, (5) the short-word theorem leading to `small_counterexample`, (6) bounded-search correctness and assembling `InclShiftDecider`.
  - [x] M3.2c.1: `BvasReach/Ops/Coefficients.lean` (`periodAt`, `evalLinear`, `vmax`, `dropZero`, coefficient characterisations, `same_width_coefficients`). Axiom-clean, green on the first CI run.
  - [x] M3.2c.2: `BvasReach/Ops/Search.lean` (the executable bounded search `inclShiftSearch`, `box`, the explicit bound `2^(S·2^T)`, integer adapters, all `Primrec` jointly in `d`; list-level specs) and `Ops/SearchSpec.lean` (`inclShiftSearch_spec`: the search is correct given `SmallCounterexample`; `reachability_decidable_of_small : SmallCounterexample → Theorem33 → target`). Axiom-clean, green on the first CI run (46118743325). Search.lean only imports `Mathlib.Computability`, so it was checked locally first (recipe: `state/lc-setup.sh` in maths-watcher).
  - **M3 is now exactly one `Prop`: `Search.SmallCounterexample`** (a counterexample to the inclusion for linear set `l` can be shrunk below `bound d r l b`).
  - [x] M3.2c.3: `Ops/Equation.lean`: LSB-first binary words over any finite track type, the carry DFA for `k + Σ a_j x_j = 0` (`2H+2` states, `equationDFA_correct`), and finite product DFAs. `Ops/SourceAuto.lean`: the source-equation automaton over tracks `Fin n ⊕ Fin d`, with exactly `stateBound d r l` states.
  - [x] M3.2c.4: `Ops/Membership.lean`: projection of a DFA to an NFA, `same_width_pure`, `memberNFA_correct` (exact membership, no padding).
  - [x] M3.2c.5: `Ops/ShortWord.lean`: the counterexample DFA (`badDFA`, states `stateBound · 2^rhsStateBound`), short words via Mathlib's pumping lemma, and `small_bad`. `Ops/Small.lean`: `Search.smallCounterexample`, `Search.inclShiftDecider`, and **`reachability_decidable_of_theorem33 : Theorem33 → target`**.
  - All of M3.2c.3–5 was written in one session (2026-11-28). The modules were checked locally first (they import only `Mathlib.Computability`), then CI went green on the first run each time (46127762145, 46128218940). Axiom-clean.
- [x] **M3 is complete.** Only M4 (Theorem 3.3) remains.
- [ ] M4: plan in docs/M4-plan.md (13 modules, 43k–90k lines).
  - [x] M4.1: `BvasReach/M4/Periodic.lean`, Lemma 2.1 (`periodic_fg_iff_wqo`, all `d`) plus the cylindric API (`finitaryCylindric_iff_wqo`, `finitaryCylindric_of_subset`, `FinitaryCylindric.isSemilinearSet` over ℤ^d and ℕ^d). Astra draft, 2 fixes, axiom-clean (checked locally; imports only Mathlib).
  - [x] M4.2: `BvasReach/M4/Runs.lean` (1.4k lines): `Derivation`/`Run`/`IRun`, **`reachable_iff_irun`** (adapter to `Bvas.Reachable`), leaf raising (Fact 3.2), grafting, `ReachAll`/`ReachMany`/`ReachOne`, contexts, `Attractor`, Lemma 3.7 (`attractor_extend`), `attractor_inductive_iff`, and the §1.3 invariant adapter. Astra draft: 7 errors on the first CI run, all fixed by Opus in one round; green (46132668604), axiom-clean.
  - [x] M4.4a: `BvasReach/M4/Polyhedra.lean` (1.05k lines): the `RatCone` wrapper, `coneSpan`, `groupHull`, `coneOf`, `lin`/`closedLin` (extensive, monotone), `coneOf_inf`, **Lemma 6.6 `integer_polyhedron_finitary`** (self-contained, via Dickson), `integerRecessionCone` FG, and **lattice-relative 6.6** (`lattice_integer_polyhedron_finitary`, the repair for risk 5.11). Astra draft: 17 errors, then 1, then 0 (3 CI rounds); axiom-clean.
  - [x] M4.3a: `BvasReach/M4/Kruskal.lean`: Kruskal's tree theorem for ranked, ordered labelled trees with arity ≤ 2 (`BTree.wellQuasiOrdered_emb`, for a transitive WQO label relation), plus a transfer lemma. Not in Mathlib; uses Mathlib's minimal-bad-sequence machinery. Axiom-clean.
  - [x] M4.3b: `BvasReach/M4/RunOrder.lean` (1.0k lines): decorations (including initial leaves, the risk 5.3 repair), `Subrun` via explicit contexts, `RunEmb`/`IRunEmb` (equal arity and rule, both target comparisons), reflexive and transitive, **`irunEmb_wqo`** (Kruskal transfer), and **`replace_subrun_embedding`**, with a node-count identity (`replace_subrun_embedding_size`). Astra draft: 24 errors, then 1, then 0 (3 CI rounds); axiom-clean.
  - [ ] M4.3c: **size-preserving amalgamation** `irun_amalgamation` (`IRunEmb ρ α → IRunEmb ρ β → ∃ σ, … ∧ tgt ρ + tgt σ = tgt α + tgt β ∧ size ρ + size σ = size α + size β`). Recursive amalgamation of matched children; compose the raised contexts (see the closing note in RunOrder.lean). Needed by M4.6 (rearrangement) and M4.7. **In progress:** an Astra draft was launched at 12:50 UTC on 2026-11-28; on the dev box its output goes to `/home/claude/maths-watcher/drafts/m43c/out.md`. Extract the ```lean block into `BvasReach/M4/Amalgamation.lean`, add it to `BvasReach.lean` and `scripts/Audit.lean`, and fix in CI on a branch.
  - [x] M4.8a: `BvasReach/M4/WSVAS.lean` (1.08k lines): `WSVAS`, `WRun`, the `ListEmbedding` ↔ Mathlib `SublistForall₂` adapter, **`wrunEmb_wqo`** (Corollary C.2, via Higman), **`wrun_amalgamation`** (Appendix C) and `wrun_pump`. Astra draft: 15 errors, then 0 (2 CI rounds); axiom-clean.
  - [x] M4.4b: `BvasReach/M4/MinkowskiWeyl.lean` (1.1k lines): **rational Farkas by Fourier–Motzkin** (`rational_farkas`, `rational_cone_farkas`), **Minkowski–Weyl over ℚ** (`fgCone_iff_finite_halfspaces`, with integer normals), `fg_cone_closed`, Gordan (`latticeConeIntersection` FG), `closedLin_idempotent`, `closedLin_eq_lin_of_fg`, `fg_full_iff_closedLin_eq`. Astra draft: 15 errors, then 1, then 0 (3 CI rounds); axiom-clean. **M4.4 is now complete** except anything M4.5/M4.10 turn out to need.
  - [ ] M4.6: plan in docs/M4.6-plan.md. It recommends Leroux 2012 §§4–6 (transformers) for the VAS geometry, plus the FoSSaCS 2026 BVAS→VASS-section reduction. It flags a repair to Lemma 4.6 (carry the semilinear mask through) and that M4.3's amalgamation must also preserve run size.
- [ ] M4: Astra plan for the paper's core (high effort), from the PDF text

## Astra calls

| Date (UTC) | Effort | Purpose | Tokens |
|---|---|---|---|
| 2026-11-27 | high | Rank applied candidates; chose BVAS (top impact, months-scale) | ~86k |
| 2026-11-27 | high | M1 plan (reachability r.e.), saved as docs/M1-plan.md | ~15,552 |
| 2026-11-27 | medium | Quick review of open-math-agents PR #11013 (unrelated to BVAS) | ~5,753 |
| 2026-11-27 | high | Full M1 Lean draft (BvasReach/RE.lean, 733 lines) | ~87,905 |
| 2026-11-27 | high | M3 design: semilinear / Presburger checker, saved as docs/M3-design.md | ~20,692 |
| 2026-11-27 | high | M3.1 Lean draft (BvasReach/Checker.lean, on branch m3-checker, not yet compiled) | ~81,959 |
| 2026-11-28 | high | M3.2c algorithm choice and plan, saved as docs/M3.2c-plan.md | ~75,599 |
| 2026-11-27 | high | M4 plan from the full paper text, saved as docs/M4-plan.md | ~120,630 |
| 2026-11-28 | high | M4.1 Lean draft (BvasReach/M4/Periodic.lean, 857 lines): **2 errors on first compile**, fixed by Opus; Lemma 2.1 axiom-clean | ~50,146 |
| 2026-11-28 | high | M4.2 Lean draft (BvasReach/M4/Runs.lean, 1,410 lines: runs, `reachable_iff_irun`, attractors, Lemma 3.7): **7 errors**, fixed in 1 CI round | ~44,747 |
| 2026-11-28 | high | M4.6 audited decomposition plan (web-checked sources), saved as docs/M4.6-plan.md: Leroux 2012 transformer route (no KLM); 15.9k–31.1k lines | ~186,684 |
| 2026-11-28 | high | M4.4a Lean draft (BvasReach/M4/Polyhedra.lean, 1,051 lines: RatCone wrappers, Lemma 6.6, lattice-relative version) | ~45,780 |
| 2026-11-28 | high | M4.3a Lean draft (BvasReach/M4/Kruskal.lean, 411 lines: Kruskal's theorem for ranked binary trees): 2 errors (needed a transitivity hypothesis), axiom-clean | ~27,187 |
| 2026-11-28 | high | M4.8a Lean draft (BvasReach/M4/WSVAS.lean, 1,077 lines: WSVAS, run embedding WQO via Higman, Appendix C amalgamation, pumping): 15 errors, fixed in 1 round | ~44,084 |
| 2026-11-28 | high | M4.4b Lean draft (BvasReach/M4/MinkowskiWeyl.lean, 1,133 lines: rational Farkas by Fourier–Motzkin, Minkowski–Weyl over ℚ, `fg_cone_closed`, Gordan, `closedLin_idempotent`): 15 errors, then 1, then 0 | ~40,115 |
| 2026-11-28 | high | M4.3b Lean draft (BvasReach/M4/RunOrder.lean, 1,028 lines: RunEmb, `irunEmb_wqo` via Kruskal, replacement; amalgamation deferred): 24, then 1, then 0 errors | ~45,476 |
| 2026-11-28 | high | M4.3c Lean draft (BvasReach/M4/Amalgamation.lean, 421 lines, `irun_amalgamation`). The first attempt hit the OpenAI usage limit; the re-run after the user reset it succeeded | ~37,069 |
