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
- **M3** (checker): design in docs/M3-design.md (Astra). It recommends a complete Presburger decision procedure via finite automata over binary encodings.

## Next tasks

- [x] M0: get the first CI build green, then commit `lake-manifest.json` for reproducibility
- [x] M1: `reach_re`
- [x] M2: `Separators` interface and `reachability_decidable_of`
- [ ] M3: review docs/M3-design.md, audit the pinned Mathlib for automata / Presburger pieces, fix the M3→M2 interface (semilinear codes, `isSeparator`), and refine `Separators` into "checker (M3) + Theorem 3.3 (M4)" hypotheses
- [ ] M3: first module: Presburger syntax and semantics, uniform in d
- [ ] M4: Astra plan for the paper's core (high effort), from the PDF text

## Astra calls

| Date (UTC) | Effort | Purpose | Tokens |
|---|---|---|---|
| 2026-11-27 | high | Rank applied candidates; chose BVAS (top impact, months-scale) | ~86k |
| 2026-11-27 | high | M1 plan (reachability r.e.), saved as docs/M1-plan.md | ~15,552 |
| 2026-11-27 | medium | Quick review of open-math-agents PR #11013 (unrelated to BVAS) | ~5,753 |
| 2026-11-27 | high | Full M1 Lean draft (BvasReach/RE.lean, 733 lines) | ~87,905 |
| 2026-11-27 | high | M3 design: semilinear / Presburger checker, saved as docs/M3-design.md | ~20,692 |
