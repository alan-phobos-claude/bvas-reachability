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
- **M1** (reachability is r.e.): target stated (`BvasReach.reach_re`, currently `sorry`). Astra plan in docs/M1-plan.md.

## Next tasks

- [x] M0: get the first CI build green, then commit `lake-manifest.json` for reproducibility
- [ ] M1: follow docs/M1-plan.md. Write the layered reachability (`layer b n`): its definition, soundness and completeness
- [ ] M1: prove the layer function and membership test computable over `Input`
- [ ] M1: combine them into `reach_re`
- [ ] M2: state the invariant-checker interface and Theorem 3.3 as hypotheses, then prove `reachability_decidable` from them

## Astra calls

| Date (UTC) | Effort | Purpose | Tokens |
|---|---|---|---|
| 2026-11-27 | high | Rank applied candidates; chose BVAS (top impact, months-scale) | ~86k |
| 2026-11-27 | high | M1 plan (reachability r.e.), saved as docs/M1-plan.md | ~15,552 |
| 2026-11-27 | medium | Quick review of open-math-agents PR #11013 (unrelated to BVAS) | ~5,753 |
