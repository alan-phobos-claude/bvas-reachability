# Astra (Codex) calls

Every Astra call, with its purpose and tokens. Newest last.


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
| 2026-11-28 | high | M4.3c Lean draft (BvasReach/M4/Amalgamation.lean, 421 lines, `irun_amalgamation`). The first attempt hit the OpenAI usage limit; the re-run after the user reset it succeeded | ~37,069; 2, then 1, then 0 errors |
| 2026-11-28 | high | M4 skeleton (8 files, ~1.2k lines: every remaining M4 statement, `sorry`'d, plus `M4.theorem33` assembled from them; docs/M4-skeleton.md). **0 errors on the first CI run** (46154766146); 96 sorries | ~148,621 |
| 2026-11-28 | high | M4.5 Asymptotic proofs, 3 batches (`m4-asym-a/b/c`, 18 proofs): 7 errors, then 1, then 0 | ~248,322 |
| 2026-11-28 | high | M4.10 FaceStrip proofs, 3 batches (`m4-face-a/b/c`, 15 proofs): 1 error, then 0 | ~178,354 |
| 2026-11-29 | high | M4.12 MainTheorem proofs, batch a (`m4-main-a`, 7 proofs, +268 lines): **0 errors on the first CI run** | ~69,175 |
| 2026-11-28 | high | M4.9 SafeLin proofs, 3 batches (`m4-safe-a/b/c`, 12 proofs, +518 lines): 4 errors, then 0 | ~176,759 |
| 2026-11-28 | high | M4.7 Transformers proofs, batches a and c (`m4-trans-a/c`, 13 proofs): 4 errors, then 0 | ~112,965 |
| 2026-11-29 | high | M4.11 Witness proofs (`m4-witness`, 8 proofs, +219 lines): 9 errors, then 4, then 0 | ~77,468 |
| 2026-11-29 | high | M4.12 MainTheorem proofs, batches b and c (`m4-main-b/c`, 13 proofs, +374 lines): 1 error, then 0 | ~140,639 |
| 2026-11-29 | high | M4.7 Transformers proofs, batch b (`m4-trans-b`, 9 proofs, +342 lines): 3 errors, then 0 | ~69,509 |
| 2026-11-29 | high | M4.6 section-half skeleton (`m46-skel-section`: `Geometry/Section/{Extend,Depth,VASS,BoundedDepth}.lean`, 592 lines, 29 sorries; `bvas_reach_isVASSection` assembled; arXiv:2609.15869 Thm 5.3). **0 errors on the first CI run** (46319056918), lint-clean | ~64,868 |
| 2026-11-29 | high | M4.6 section-half proofs, 13 batches queued 23:10 (`m46-sec-e1/e2` Extend, `d1`–`d4` Depth, `v1`–`v5` VASS, `b1/b2` BoundedDepth; batch plan in docs/M4.6-section-skeleton.md) | queued |
| 2026-11-29 | high | M4.6 VAS-half skeleton (`m46-skel-vas`: `Geometry/VAS/*.lean`, assembly of `vas_reach_inter_almostSemilinear`, Leroux 2012 §§4–6). Done 22:24; integrated 2026-11-30: 5 files, 793 lines, 57 sorries, `vas_reach_inter_almostSemilinear` assembled. 2 errors (`add_mem'` implicit lambdas), then 1 (`noncomputable`), then 0 (46325886947) | ~97,722 |
| 2026-11-29 | high | M4.6 Depth proofs, batches d1 and d2 (`m46-sec-d1/d2`, 7 proofs, +200 lines): 2 errors, then 0 | ~106,868 |
| 2026-11-30 | high | M4.6 VAS-half proofs, 20 batches queued 00:30 (`m46-vas-r1..r4` Runs, `p1..p5` Production, `c1..c5` Circulation, `t1..t3` TransformerCone, `m1..m3` Masked; batch plan in docs/M4.6-vas-skeleton.md) | queued |
| 2026-11-30 | high | M4.6 Depth proofs, batches d3 and d4 (`m46-sec-d3/d4`, 5 proofs, +122 lines; Depth.lean now sorry-free): 2 errors, then 0 | ~107,254 |
| 2026-11-30 | high | M4.6 Extend proofs, batches e1 and e2 (`m46-sec-e1/e2`, 6 proofs, +101 lines; Extend.lean now sorry-free, `reach_extend_eq` closed via `IsInductive` both ways). **0 errors on the first CI run** (46375510702) | ~107,953 |
| 2026-11-30 | high | M4.6 BoundedDepth proofs, batch b1 (`m46-sec-b1`, 2 proofs, +121 lines: `base_slice`, `depthReach_succ_iff`). **0 errors on the first CI run** (46378043996) | ~53,084 |
| 2026-11-30 | high | M4.6 VASS proofs, batches v1 and v2 (`m46-sec-v1/v2`, 3 proofs: `binaryDelta_pair_iff`, `binaryDelta_transfer_iff`, `binaryDelta_slice_iff`): 3 errors (v2), then 0 | ~131,853 |
| 2026-11-30 | high | M4.6 VASS proofs, batch v3 (`m46-sec-v3`, 1 proof + 5 helpers, +189 lines: `joinAtOutput_slice_iff`): 1 error, then 0 (46420851759) | ~51,844 |
| 2026-11-30 | high | M4.6 VASS proofs, batch v4 (`m46-sec-v4`, 2 proofs + 3 helpers: `encode_step_from_state/edge`): 4 errors (`if_pos rfl` left `if True`), then 0 (46424128088) | ~43,785 |
| 2026-11-30 | high | M4.6 VASS proofs, batch v5 (`m46-sec-v5`, 2 proofs + 5 helpers: `encode_path_iff`, `encode_exact_slice`; VASS.lean now sorry-free). **0 errors on the first CI run** (46425550466) | ~43,514 |
| 2026-11-30 | high | M4.6 BoundedDepth proofs, batch b2 (`m46-sec-b2`, `succNet_slice`; the section half is now sorry-free and `bvas_reach_isVASSection` axiom-clean). **0 errors on the first CI run** (46425556132) | ~39,626 |
| 2026-11-30 | high | M4.6 Circulation proofs, batches c1 and c2 (`m46-vas-c1/c2`, 4 proofs + 8 helpers, +357 lines: `cycle_counts`, `total_cycle_at_scale`, `triple_mem_region`, `euler_circuit`): 1 error (`if_pos rfl` under `simp only`), then 0 (46431324895) | ~126,550 |
| 2026-11-30 | high | M4.6 Circulation proofs, batches c3, c4, c5 (`m46-vas-c3/c4/c5`, 6 proofs + helpers, +~420 lines: `reserve_exists`, `scale_above`, `residual_counts`, `circuit_prefix_reserve`, `pump_residual_circuit`, `region_realized`; Circulation.lean now sorry-free). **0 errors on the first CI run** (46480231656, 46481775841) | ~205,831 |
| 2026-12-01 | high | M4.6 Masked proofs, batches m1 and m2 (`m46-vas-m1/m2`, 7 proofs, +~150 lines: `mask_sequence_lift`, `maskLE_of_coefficients`, `maskRuns_wqo`, `mask_translate_eq`, `masked_decomposition`, `embedded_fg_definable`, `finite_translates`). **0 errors on the first CI run** (46566317769) | ~120,268 |
| 2026-12-01 | high | M4.6 Masked proofs, batch m3 (`m46-vas-m3`, 5 proofs + 3 helpers: `outputMask_fg`, `postComponent_eq_image`, `mask_components`, `finite_union_almostSemilinear`, `initialized_mask_union`; Masked.lean now sorry-free): 1 error (ℕ→ℤ coercion in a `change`), then 0 (46604178729) | ~73,456 |
| 2026-12-01 | high | M4.6 Production proofs, batch p1 (`m46-vas-p1`, 4 proofs: `intra_closed`, `visited_add_intra`, `intra_of_comparable`, `simultaneous_growth`, Leroux Lemmas 5.5–5.6). **0 errors on the first CI run** (46603142095) | ~53,765 |
| 2026-12-01 | high | M4.6 Production proofs, batch p2 (`m46-vas-p2`, 5 proofs + 5 helpers: `graph_finite`, `graph_incidence`, `projected_endpoints`, `run_cycle`, `graph_connected`): 2 errors (`simpa` vs the `CanReach` def; `Nat.cast_id`), then 0 (46671223920) | ~65,830 |
| 2026-12-01 | high | M4.6 Production proofs, batches p3 and p4 (`m46-vas-p3/p4`, 4 proofs + helpers, +~310 lines: `states_antichain`, `simple_access`, `walk_coordinates`, `badWords_bounded`): 3 errors (`nsmul_eq_mul` casts; `List.take_length`), then 0 (46712303677) | ~70,828 |
| 2026-12-01 | high | M4.6 Production proofs, batch p5 (`m46-vas-p5`, 2 proofs + helpers: `states_uniform_finite`, `productionDescriptions_finite`; Production.lean now sorry-free): 2 errors (`toNat` readout, `WithTop` casts), then 0 (46715567094) | ~63,876 |
| 2026-12-01 | high | M4.6 Runs proofs, batch r2 (`m46-vas-r2`, 3 proofs: `markedWords_wqo`, `runLE_trans`, `runLE_wqo`). **0 errors on the first CI run** (46713824548) | ~78,180 |
| 2026-12-01 | high | M4.6 Runs proofs, batches r3 and r4 (`m46-vas-r3/r4`, 3 proofs, +~340 lines: `runLE_iff_weaves` (Leroux Lemma 4.1), `mem_runPeriod_iff_weaves`, `mem_runPeriod_iff_extension`). **0 errors on the first CI run** (46717313431) | ~132,744 |
| 2026-12-01 | high | M4.6 Runs proofs, batch r1 (`m46-vas-r1`, 6 proofs + 9 helpers: `canReach_iff_executes`, `executes_iff_prefixes`, `executes_translate`, `executes_repeat`, `offsetPairs_closed`, `composedPairs_closed`; Runs.lean now sorry-free). **0 errors on the first CI run** (46730673648) | ~64,005 |
| 2026-12-01 | high | M4.6 TransformerCone proofs, batches t1, t2, t3 (`m46-vas-t1/t2/t3`, 8 proofs + helpers, +~400 lines: `liftedRegion_formula`, `region_projection`, `finite_regions_formula`, `region_smul_pos`, `transformerCone_eq_regions`, `coneOf_relComp`, `relComp_asymptoticallyDefinable`, `runPeriod_asymptoticallyDefinable`). 1 error (a beta-redex `(fun w => f w - g w) w` blocked `rw`; fixed with `show`), then 0 (46736254856). **Last sorry in BvasReach: `BvasReach.M4.theorem33` is axiom-clean** | ~223,655 |
| 2026-12-01 | high | Shrink pilot, MainTheorem (`shrink-main`, whole-module rewrite: 38.6 → 18.3 KB, `safetyWitness_step` kept): 3 errors (`obtain` `←` pattern, `rw` through a `let`, `toZ`/`natToInt`) plus 2 stale audit lines, then green (46760769960). Submission 631 → 615 KiB | ~59,263 |
| 2026-12-02 | high | Shrink pilot, RE (`shrink-re`: 26.1 → 10.6 KB): green on the first CI run (46783526540). Submission 615 → 604 KiB | ~95,238 |
| 2026-12-02 | high | Shrink pilot, Section/VASS (`shrink-vass`: 54.0 → 28.5 KB): 1 error (stale `Nat.succ` rewrite), then green (46785746788). Submission 604 → 582 KiB | ~64,825 |
| 2026-12-02 | high | Shrink pilot, Asymptotic (`shrink-asym`: 56.7 → 30.2 KB): 22 errors, then 1, then 0 (46790250732). Submission 582 → 561 KiB | ~96,006 |
| 2026-12-02 | high | Queued shrink batch 2: `shrink-trans`, `-prod`, `-circ`, `-face`, `-safe`, `-vasruns` | |
| 2026-12-02 | high | Shrink batch 2, Circulation (`shrink-circ`: 38.3 → 20.8 KB): 1 error (a `chip` mass sum), then green (46818821847; stale audit names fixed after landing). Submission 561 → 547 KiB | ~72,523 |
| 2026-12-02 | high | Shrink batch 2, FaceStrip (`shrink-face`: 35.0 → 18.5 KB): 4 errors (coercions, stray `rfl`), then 1, then green (46822051508). Submission 547 → 537 KiB | ~72,087 |
| 2026-12-02 | high | Shrink batch 2, Production (`shrink-prod`: 39.5 → 20.2 KB): green on the first CI run (46860681716). Submission 537 → 522 KiB (46862103266) | ~88,047 |
| 2026-12-02 | high | Shrink batch 2, SafeLin (`shrink-safe`: 29.0 → 14.1 KB): 8 errors, then 2, then green (3 CI rounds). Submission 522 → 510 KiB (46868527801) | ~94,152 |
| 2026-12-02 | high | Shrink batch 2, Transformers (`shrink-trans`: 43.9 → 24.7 KB): 9 errors, then green; a flattening name clash (`cell`) fixed. Submission 510 → **495 KiB**, under the cap (46871194650) | ~81,030 |
| 2026-12-02 | high | Shrink batch 2, VAS/Runs (`shrink-vasruns`: 26.9 → 13.9 KB): 1 error (`r.ends` needed `rfl`), then green (46876055075). Submission 495 → 485 KiB (46877218361) | ~75,989 |
| 2026-12-02 | high | Spin-off mo-442142, normal form (`mo442142-nf`, `semilinear_cell_periodic`, 313 lines in the ops repo's `spinoffs/mo-442142/NormalForm.lean`): green on the first CI run (46917056349, via a throwaway branch here, deleted) | ~143,264 |
| 2026-12-02 | high | Spin-off mo-442142, skeleton (`mo442142-skel`): no Lean; Astra could not fetch the statement file and gave only plans for two readings. We fetched it (sparse git clone), so the brief was re-queued as `mo442142-skel2` with the file inlined and Reading B (at most n independent rays per piece) fixed | ~46,979 |
| 2026-12-02 | high | Spin-off mo-442142, skeleton (`mo442142-skel2`): **0 errors on the first CI run** (46924280381); reverse direction and assembly proved, 13 sorries left in 6 batches. Queued `mo442142-b1`…`b6` | ~59,859 |
| 2026-12-02 | high | mo-442142 b1 (sign cells, partitions): green on the first CI run (46927402566) | ~52,938 |
| 2026-12-02 | high | mo-442142 b2 (slicing, 293 lines): 4 errors (defeq `Fin` index types defeat `simp`), then green | ~56,596 |
| 2026-12-02 | high | mo-442142 b3 (peeling, 220 lines): green on the first CI run | ~66,373 |
| 2026-12-02 | high | mo-442142 b4 (tight-chain sectors, 262 lines): green on the first CI run | ~71,612 |
| 2026-12-02 | high | mo-442142 b5 (sector rows, faces, 322 lines): 2 errors (face index typed `Fin (R.face J).count` defeats `simp`), then green | ~84,303 |
| 2026-12-02 | high | mo-442142 b6 (real bridge, scaled patterns, 202 lines): 1 error (`add_nonneg` against a `Set.Ici` goal), then green. **mo-442142 proved**, `OMA.solution` axiom-clean | ~77,216 |
| 2026-12-02 | high | Spin-off mo-428578 (atomic ⇒ BF for integer points of a real polyhedral cone), truth check + skeleton (`mo428578-skel`): verdict true with a short proof; skeleton with 1 sorry (`gap_on_pattern`, filled by Opus); 1 error in Astra's code, then green (46983307927). **mo-428578 proved**, `OMA.solution` axiom-clean | ~47,398 |
| 2026-12-02 | high | Queued spin-offs `mo503463-full` (finitely many faces ⇒ finitely generated cone), `mo30359-full` (ℕ-cocycle monoid of a finite abelian group; ℤ/4 atoms), `mo445167-full` (column-generation `basisTest`): complete proofs, our informal proofs inlined | |
| 2026-12-03 | high | Spin-off mo-503463 (finitely many faces + double dual + salient ⇒ finitely generated cone), complete proof (`mo503463-full`, 146 lines): **green on the first CI run** (47018106829), `OMA.solution` axiom-clean; passes upstream lint. **mo-503463 proved** | ~60,598 |
| 2026-12-03 | high | Spin-off mo-445167 (column-generation `basisTest` ⇔ `AdmitsBasis`), complete proof (`mo445167-full`, 242 lines): 3 small errors, green after 1 fix round (47056133511), `OMA.solution` axiom-clean. **Solved first upstream** by @lozeio (07:18, shorter: 4,055 vs our 6,118), so not submitted | ~98,366 |
| 2026-12-03 | high | Spin-off mo-30359 (ℕ-cocycles of a finite abelian group; ℤ/4 atoms), complete proof (`mo30359-full`, 413 lines): 9 small errors (dot-notation `sum_comp`, `decide` on ℚ, `![…] 2` lookups), green after 4 fix rounds (47062805940), `OMA.solution` axiom-clean. **Already solved upstream** (1 Dec, batch 79b4cef, before we queued it; the site API lagged), so not submitted | ~49,711 |
| 2026-12-06 | high | M5 plan (MELL decidability via reduction to BVAS reachability; target statement, cut elimination, reduction, correctness, computability), saved as docs/M5-plan.md (454 lines incl. Opus review notes) | done, 102k tokens; integrated as a doc, no CI needed |
| 2026-12-06 | high | M5 skeleton (16 files under BvasReach/M5: real defs incl. the reduction compiler, sorry'd theorems, Decidable.lean assembled), from docs/M5-plan.md. 18 files, 104 sorries; 1 error, then 7 (`HAdd` across defeq dims), then green (47619909374); landed ee72f4b | 55,081 |
| 2026-12-06 | high | M5 proof batches, all 104 skeleton sorries as 13 jobs: `m5-logiccorrect-a`, `-b`, `m5-compile-c`, `-a`, `-b`, `m5-bankpath`, `m5-bankcorrect`, `m5-controlcorrect`, `m5-analytic`, `m5-logicmachine`, `m5-small` (4 files), `m5-phase`, `m5-cutelim` (queued 07:18 UTC; logiccorrect-a/b started) | |
| 2026-12-06 | high | `m5-logiccorrect-a` (7) + `-b` (9): all 16 LogicCorrect sorries (multiset arithmetic, forward simulation, one-layer inversion). Spliced together; 12 errors (helper rows typed `Row (table s).length` vs `Row (logic s).d` again; `cases` index name `z`; `simpa` across `LogicRun`/`root`), then 1 (`sub_zero` not imported), then green (47624792920), gate clean; landed 59baf6b. **`cf_iff_accept` now proved modulo LogicMachine/Analytic/Calculus/Machine sorries** | 64,357 + 50,340 |
| 2026-12-06 | high | `m5-compile-a` (10: `denseRow_read`, `raw_*`, `raw_correct`, `primrec_normalizeRaw`, `encode_readRaw`, `primrec_readRaw`) + `m5-compile-c` (5: `primrec_raw{Dim,Leaves,Unary,Binary,Target}`, a 600-line typeclass Primrec closure): spliced together; 23 errors (eta-reduced instance goals; `rw` across defeq `Fin` dims), then 9, then 1, then green (47646715481); landed 1bab605. compile-a had 1 error (a missing `rfl`) | 43,000 + 108,828 |
| 2026-12-06 | high | `m5-compile-b` (6: `subCodeTable_spec`, `primrec_{subCodeTable,subs,table,questTable,interfaces}`): brief lacked `interfaces`, proof rewritten directly; 3 errors (`Primrec.list_any` unknown, simp normal form, one arithmetic case), then green (47648316380); landed b01aa48. **CompileCode 0 sorries; 67 left** | 93,505 |
| 2026-12-06 | high | `m5-bankpath` (7: heavy path length/pigeonhole, one-hole `BankPath` plug/locate/loop, `splice_smaller`, `short_witness` by strong induction on size): **green on the first CI run** (47651052201); landed 61f8cd6. **BankPath 0 sorries; 60 left** | 46,103 |
