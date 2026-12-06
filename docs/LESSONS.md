# Lessons learned (workflow and Lean gotchas)

These are collected from the sessions of 2026-11-27 and 2026-11-28, which covered M1–M3 and M4.1–M4.4, M4.8 and parts of M4.3. Read this before drafting or fixing Lean here, and paste the relevant parts into Astra briefs.

## Submission rules: keep every file lint-clean (added 2026-11-29)

The whole development is submitted to lefttosolve.com as **one flattened file** (`scripts/flatten.py`, dry run in the
`submission` workflow), and the site's linter rejects these anywhere outside comments:
- **attributes other than `@[simp]` / `@[local simp]`** (no `@[ext]`, `@[reducible]`, `@[simps]`, ...), and the
  `attribute` command. For a local classical instance, write
  `noncomputable local instance propDecidableN (p : Prop) : Decidable p := Classical.propDecidable p` (unique name).
- **`notation`, `infix`/`infixl`/`infixr`, `prefix`, `postfix`, `macro`, `syntax`, `elab`** (also as the start of
  an identifier, e.g. `elabFoo`, `macroStep`) and **any `#` command** (`#check`, `#print`, `#eval`).
- **`set_option`** except numeric `maxHeartbeats`/`maxRecDepth`/`synthInstance.*` with `in`.
- **double-quote characters** and the words **`axioms`, `axiom`, `meta`, `IO`, `partial`, `opaque`, `unsafe`**. The
  statement's `Bvas` has a field called `axioms`: write **`b.1`**, never `b.axioms`, and build one with
  **`Bvas.mk ax un bin`**, never `{ axioms := … }`.
- Imports: only `BvasReach.*`, `FormalConjectures.Paper.BranchingVAS` and `Mathlib.*`.

## Workflow that works

- **Astra drafts, Opus fixes.** A high-effort Astra call writes a whole module (400–1,400 lines) from an inlined brief. Opus then compiles it and fixes it.
  - **Typical result:** 2–24 errors on the first compile, and green after 1–3 fix rounds.
  - **Measured on M4:** 857 lines with 2 errors; 1,410 lines with 7; 1,051 lines with 17, then 1, then 0; 1,028 lines with 24, then 1, then 0.
- **Brief contents:**
  - the exact target statements;
  - the plan section;
  - the paper text;
  - **the compiled interface** of the modules it builds on, meaning declarations with their full statements and proofs elided (definitions in full);
  - the pinned Mathlib source for any unfamiliar API.

  Tell it "`-- CHECK:` before uncertain names" and "if the scope is too large, deliver the first items completely".
  - **Elided definitions cause errors.** When definition bodies were elided, the draft guessed them wrong (`groupHull`, `RatCone.FG`), so inline definitions in full.
- **Check locally when you can.** A module that imports only `Mathlib.*` (not `FormalConjecturesUtil`, which pulls in all of Mathlib) can be checked on the small dev box. It takes about 3 minutes to set up and about 1.2 GB (`just lc <file>` in the private ops repo). Then run `systemd-run --user --scope -p MemoryMax=1800M lake env lean File.lean`. This was much faster than 4-minute CI rounds for Search, Equation, SourceAuto, Membership, ShortWord, Periodic and Kruskal.
- **CI-only modules:** anything importing `BvasReach.Invariant` or `Checker`, or importing `Mathlib`/`Mathlib.Tactic` wholesale.
- **Reading CI errors:** strip the log prefix with `gh run view <id> --log-failed | cut -f3- | sed 's/^[0-9T:.Z-]* //'`, then `grep -A25 '^error: .*BvasReach'`.
- **Run independent drafts in parallel.** Two Astra calls at once work fine.

## Lean 4 v4.33.1 / Mathlib `0df444a` gotchas

- **Indices of a structure built from another (2026-12-02, mo-442142):** after `intro l` on a goal about `(R.child c p).lattice`, `l : Fin (R.child c p).count`, not `Fin R.count`. They are defeq, but `simp` and `rw` then fail to use hypotheses like `hl : l = p.1.val` or a lemma stated over `Fin R.count`. Pin the type at the binder: `rintro (l : Fin R.count)` or `funext fun (l : Fin R.count) => ?_`, and rewrite with an explicit `funext fun i => lemma …` equation instead of `simpa only [lemma]`. The same applies to a derived structure whose flag is a `Bool` expression (`Rows.face`: `R.IsEquation j || decide (j ∈ J)`): pin the binder, `change` the goal to the unfolded `if`, then `split_ifs` and use `if_pos`/`if_neg` on the hypothesis rather than `simpa [face, hl]`.
- **`Set.Ici` goals (2026-12-02):** `x ∈ Set.Ici 0` does not unify with `0 ≤ ?m` inside `add_nonneg (hr j) …` (Lean fails to find `Zero ?m`). Unfold with `Set.mem_Ici.mp`/`.mpr` first.
- An `AddSubmonoid` field `add_mem' := (h).2` fails when `h.2 : ∀ ⦃p q⦄, …`: Lean's implicit lambda introduces `a b` first. Write `add_mem' := fun ha hb => h.2 ha hb`. Give new skeleton files `noncomputable section` up front: a `def` that uses a `noncomputable def` (e.g. a `Finset.filter` built with `classical`) otherwise fails to compile.

| Symptom | Fix |
|---|---|
| `omega` fails on `huv j` where `huv : u ≤ v` for Pi types | Ascribe it: `have hj : u j ≤ v j := huv j`. The Pi-`≤` instance path is opaque to `omega`. |
| `omega` and `Int.ofNat` / `Int.negSucc` | Rewrite first with `Int.ofNat_eq_natCast` (`Int.ofNat_eq_coe` is deprecated) and `Int.negSucc_eq`. |
| `push_cast` on `((l.sum : ℕ) : ℤ)` breaks `omega` (it loses nonnegativity) | Leave the ℕ-cast atom uncast and let `omega` treat it as nonnegative. |
| `SetLike` instance: "`coe_injective'` is not a field" | The field is `coe_injective`. |
| `SemilatticeInf` instance: "Fields missing: `inf`" | Define `instance : Min X` first, then `{ (inferInstance : PartialOrder X) with inf := fun a b => min a b, inf_le_left := …, … }`. `⊓` is `Min.min`. |
| `AddSubgroup.closure_le.mpr` unknown | `closure_le` takes `K` explicitly: `(AddSubgroup.closure_le _).mpr`. |
| `Submodule.fg_of_noetherian` unknown | `IsNoetherian.noetherian L`. |
| Mixed-sign division inequality | `rw [(neg_div_neg_eq _ _).symm, div_le_div_iff₀ h₁ h₂]`, then `nlinarith`. |
| `prefix` used as a declaration name | It's a keyword; rename it (e.g. `prepend`). |
| `List.Sublist` induction case names | `slnil`, `cons`, `cons_cons` (not `cons₂`). |
| `List.SublistForall₂` ↔ explicit form | `List.sublistForall₂_iff : SublistForall₂ R l₁ l₂ ↔ ∃ l, Forall₂ R l₁ l ∧ l <+ l₂`. |
| Higman's lemma | `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ r h`, which needs `[IsPreorder α r]`. Write the set argument with `Set.PartiallyWellOrderedOn {l | …} R` rather than dot notation on a set-builder. |
| Ramsey-style subsequence | `exists_increasing_or_nonincreasing_subseq` needs `[IsTrans α r]`; the primed version only gives consecutive pairs. **Kruskal needs a transitive label relation.** |
| Products of WQOs | Mathlib's `WellQuasiOrdered.prod` needs `IsPreorder`. A hand-rolled version needs transitivity of the first factor only. Put the transitivity argument after the WQO hypothesis, with explicit binders, or unification fails. |
| `rfl`/`change` fail on functions defined by pattern matching on indexed families (`Context.raise`) | Use `simp only [Context.raise, Context.nodeCount]`, i.e. the equation lemmas. |
| `subst` fails ("occurs at …") because a context's *type* mentions the variable (`Context b (Run.tgt ⟨y, q⟩) …`) | First `change ∃ C : Context b x y, C.plug p = q at hsub` to normalise the indices, then `obtain` and `subst`. |
| `rw [lemma]` fails with "not type-correct under implicit transparency" (sigma-type runs `ρ.2 : Derivation b ρ.1` vs `ρ.tgt`) | Use the lemma as a term: `exact (Context.plug_comp D C ρ.2).trans (by rw [hC]; exact hD)`. |
| Induction hypothesis over a destructured run (`ih _ h` fails to unify `Run.tree ?m`) | Pass the run explicitly: `ih ⟨_, .unary r' hr' p hw'⟩ h`. |
| `simp only [..., ih]` doesn't fire when `ih : ∀ h, …` | Use `rw [ih h]` afterwards. |
| `split_ifs` says "no if-then-else" on `(fun i => if …) i` | Run `dsimp only` first. |
| `change` on `(∑ r, Y r • A r) 0 = 0 0` | First `simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]`. |
| `abs_one` unknown with light imports | `abs_of_nonneg zero_le_one`. `|c * x|` with `c ∈ {0,1}`: `cases c <;> simp`. |
| `ring` unknown with light imports | `import Mathlib.Tactic.Ring`, or use `mul_left_comm` etc. |
| `Computable` unknown when importing only `Primrec.List` | `import Mathlib.Computability.Partrec`. |
| `Primrec` plumbing | Prove the uncurried version, then `.of_eq fun _ => rfl`. Use `.to₂` rather than relying on higher-order unification of `Primrec₂`. Generic `list_all`/`list_any`/`sum`/`prod` come via `Primrec.list_foldr`, and `x ^ y` via `Primrec.nat_iterate`. |
| `simpa ... using h` where `h : x ∈ C.carrier` or `x ∈ P` but the goal is `x ∈ ↑C` (RatCone field `smul_mem`, coe to set) | `simp only [...] at h; exact h`. `exact` sees through the coercion; `simpa` doesn't. |
| `rw [← hbw]` then `abel` fails, with `(fun x1 x2 => x1 + x2) b w` in the goal (from destructuring `Set.add` membership) | First restate it: `have hbw' : b + w = s + p := hbw`. |
| `MinkowskiWeylAux.tail (Fin.cons c f)` isn't reduced by `simp only [tail, Fin.cons_succ]` under `let`s | `have : tail (B i) = f := rfl`, then `rw`. |
| `exact le_rfl` on `0 ∈ Set.Ici 0` ("Preorder ?m stuck"); `Set.left_mem_Ici` unknown | `Set.mem_Ici.mpr (le_refl (0 : ℚ))`. |
| `add_le_add_left h a` gives `b + a ≤ c + a` in this Mathlib (the argument is added on the **right**) | Write `add_le_add (le_refl a) h` for `a + b ≤ a + c`; it is unambiguous. |
| `{a} + ↑P` vs `a +ᵥ ↑P` (from `isLinearSet_iff_exists_fg_eq_vadd`): `simpa [Set.singleton_add]` fails | `rw [hs, Set.singleton_add]; ext x; simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, SetLike.mem_coe]`. |
| `⟨i, p⟩.snd` left unreduced after `obtain` from a sigma-typed lemma, so `ac_rfl` fails | `dsimp only at h` right after the `obtain`. Same for functions defined by matching on `.inr ⟨i, p⟩`: `simp only [f]` first. |
| `Unknown identifier coneSpan_range_fg` / `mem_coneSpan_range_iff` / `coneOf_le_of_mem` | They live in `namespace MinkowskiWeylAux`: write `MinkowskiWeylAux.coneOf_le_of_mem` etc. Put this in briefs. |
| `simpa only [..., if_pos rfl]` (or `simp only`) leaves `if True then a else t` | Use `↓reduceIte` instead of `if_pos rfl`, or `rw [if_pos rfl]` (which does fire). Astra keeps writing `simp only [if_pos rfl]` (4 errors in v4, 1 in c2). Put this in briefs. |
| `simp only [helperDef, ...]` on an iff leaves `(fun j => if j = i then 1 else 0)` vs `helperDef i` (`One.one` vs literal `1`) | Finish with `exact Iff.rfl`. |
| `subst x` with both `heq : a = x` and `hax : e = x` in context substitutes the wrong one | `rw [← heq]` instead. |
| `whnf` timeout on `exact lemma` whose goal is an `AddSubmonoid` `≤` from `iSup_le` (lattice-instance unfolding) | Go through membership: `intro z hz; exact lemma hz`; for `≤ ⨆` use `AddSubmonoid.mem_iSup_of_mem (S := f) i hz`. |
| `image_addMonoidHom f` gives `(fun x => f (natToInt x)) '' S`, goal has `natToInt (projectXY x)` (defeq) | `simp only [...] at hs ⊢; exact hs` rather than `simpa`. |
| `Submodule.mem_bot.mp` unknown constant | The ring is explicit: `(Submodule.mem_bot _).mp h`. |
| `simp` with `Fin.append_right` leaves `Fin.append u v (j.addNat d)` on `Fin (d + d)` (simp turned `natAdd d j` into `addNat`) | Use `simp only [..., Fin.append_right]` per `Fin.addCases` branch, then `push_cast <;> ring`. |
| `rw [sub_eq_add_neg, add_comm]` on `ZVec (d + d)`: "motive is not type correct" | `exact sub_eq_neg_add z w`. |
| `rw [Context.src_plug]` finds no `(Context.plug ?C ?ρ).src` though one is displayed (sigma-run indices) | `convert hmem using 1; exact Context.src_plug C k.2`. |
| `simp only [support, Finset.mem_filter, ht, hs]` proves one side of a `Finset.filter` iff but leaves `σ ∈ {x ∈ S \| …}` on the other (rewriting `ht` under the filter first) | Two calls: `simp only [support, Finset.mem_filter]`, then `simp only [SameTargetSize, ht, hs]`. |
| `Subsingleton (Slot ⟨⟨w, .unary …⟩, hp⟩)` not found (the `Fin` length is not reduced) | `have : i.val < 1 := i.isLt`, same for `j`, then `Fin.ext (by omega)`. |
| `cases p with \| leaf c => … c …` says "Unknown identifier `c`" when the constructor's argument is the type index (`leaf (c) : Derivation b c`), because it unifies with the existing variable | Write `\| leaf _ =>` and use `_` (or the outer name) for the index. |
| `simpa … using h.trans h'` fails with a type mismatch between `Relation.ReflTransGen V.Step a b` and `V.CanReach a b` (same arguments; simpa won't unfold the `def`) | `simp only [VASS.CanReach] at h ⊢` first, then `simpa`. |
| `rintro ⟨rfl, …⟩` on `a' = a` eliminates `a` (the right-hand variable), so a later `… a c` says "Unknown identifier" | Pass `_` for the substituted variables. |
| `simp only [v2Bump, if_pos rfl]` leaves `if True then 1 else 0`, and omega can't see through it | Prove `have h1 : v2Bump i i = 1 := by simp [v2Bump]` and rewrite with `h1`. |
| `rw [hz] at he` fails with "did not find `(none, v).2`" when `hz` comes from `intro` on a `let`-bound predicate defined by `match s.1` (the projection is left unreduced) | Restate first: `have hz' : v = … := hz`, then `rw [hz']`. Same for applying such a hypothesis: `have hu' : ∀ z, … := hu`. |
| `simpa only [nsmul_eq_mul] using h` with `h : c + (b + 1) • u i ≤ b` on ℕ: mismatch `↑(b + 1) * u i` vs `(b + 1) * u i` (a `Nat.cast` ℕ → ℕ) | Add `Nat.cast_id` to the simp set. |
| `simpa … using (Relation.ReflTransGen.refl : CanReach A x x)` fails (VAS `CanReach` is a `def`; same as `VASS.CanReach` above) | `simp only [...]; exact Relation.ReflTransGen.refl`. |
| `List.take_length (l)`: "Function expected" (the list is implicit in this toolchain) | `List.take_of_length_le (le_of_eq hlen)`, or `List.take_length (l := l)`. |
| `simp only [Pi.smul_apply, nsmul_eq_mul]` on ℕ-valued `(n • v) i` leaves `↑n * v i` (a ℕ → ℕ cast) that `omega` treats as a fresh atom (3rd occurrence) | Use `smul_eq_mul` instead of `nsmul_eq_mul` on ℕ. Put this in briefs. |
| `simpa only [..., WithTop.coe_le_coe] using h` leaves `↑(x i) ≤ ↑(y i)` in `WithTop ℕ` | `simp only [...]`, then `exact_mod_cast h`. |
| `RatCone` structure instance: `smul_mem := fun t x ht hx …` fails (its binders `{a x}` are implicit) | `smul_mem := fun {t x} ht hx => by show …; …`. |
| `succ_nsmul k p`: "argument `p` expected ℕ" | The vector comes first: `succ_nsmul p k : (k + 1) • p = k • p + p`. |
| `coneOf_mono (P := P) h hx`: invalid argument name | It is `Monotone coneOf`: write `coneOf_mono (le_sup_left : P ≤ P ⊔ Q) hx`. |
| `rw [L]` with `L` a `let`-bound function: "invalid rewrite argument" | `change` the goal to the explicit term first. |
| `apply f (g ?_)` when `f` also takes a later explicit argument: the bullets get the goals in the other order | `refine f (g ?_) ?_`, which keeps the order of the `?_`. |
| `simpa [eps] using lemma` where the goal is `Tendsto eps …` (unapplied `def`) | `exact lemma.congr fun n => by simp [eps]`. |
| `simp` on `((m : ℤ)) • v = m • v` (ℤ-vectors) produces `↑m * v` / `max … 0` casts | Use `natCast_zsmul _ _` directly. |
| `intro_vars` (not a tactic); `t <;> exact a <|> exact b` parses `exact` as an identifier | Delete it; write `t <;> first \| exact a \| exact b`. |
| `change (∀ b ∈ Finset.univ.image _, …)`: stuck `Fintype` instance | Name the function: `Finset.univ.image (signedRow s)`. |
| `coneSpan (T : Set _)` / `AddSubmonoid.closure (T : Set _)` with `T` a `let`-bound `Finset`: "`T` has type `Finset …` but is expected to have type `Set ?m`" | Give the element type: `(↑T : Set (QVec d))`; same for `fun T => …` lambdas (`fun T : Finset (QVec d) => …`). |
| `have gen : (B : Set _) ⊆ C := hB ▸ subset_coneSpan _` (`C` a cone): type mismatch `↑B ⊆ ↑C` vs `?m ⊆ ?m` | `have gen : ∀ ⦃x⦄, x ∈ (↑B : Set (QVec d)) → x ∈ C := fun x hx => by rw [← hB]; exact subset_coneSpan _ hx`. |
| A rewrite deletes internal theorems that `scripts/Audit.lean` names: the build is green but the audit step fails | Before pushing, check every `BvasReach.*` name in Audit.lean still exists; trust only the `Run …: success` line of `just ci`. |
| `private` names are per-module in `lake build` but share one namespace in the flattened submission: two `private def cell` in `BvasReach.M4` build fine and break the `submission` workflow | Before landing a rewrite, grep its declaration names against the other modules in the same namespace, and always run `submission` on the branch. |
| `f.mrange` fails for `f : A →+ B` ("no usable parameter"): Mathlib's `mrange` takes a `FunLike` argument | Write `AddMonoidHom.mrange f`. |
| A `let F : K → WSVAS d \| …` match inside a proof: `(F k).Transition` won't reduce, so `⟨k, (0 : NVec 0)⟩` mismatches | Hoist the family to a top-level `private def`. |
| `obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr`: after the subst the *old* `hr` is reintroduced last and shadows the new one | Use fresh names (`r₀ hr₀`). |
| M5: `HAdd (Row (logic s).d) (Row (List.length (table s)))` fails (the dims are defeq only by unfolding `logic`); also a `simpa` reporting `expand s 0` vs `expand s 0` (two `0`s at the two dims) | In helper statements write `logicVec s l` (typed `Row (logic s).d`), never `countRow s l`, next to a `Row (logic s).d` variable. Put this in M5 briefs. |
| `sub_zero` unknown in light-import M5 files | `funext j; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; omega`. |
| M5 (2026-12-06): a typeclass-driven `Primrec` closure (`class P f`, instances for `fun x => g (f x)`) fails on `fun s => table s`: the unifier eta-reduces the assignment to `table`, and no lambda-pattern instance matches a bare constant | Add a bare instance per constant (`instance : P table := ⟨primrec_table⟩`), and prove large closures (nested tuple types) with explicit `Primrec.list_flatMap`/`.comp`/`.pair` combinators instead of instance search. |
| M5: `rw [List.map_map]` / `rw [List.map_append]` fail ("not type-correct under implicit transparency") on lists whose element types are only defeq (`Fin (banks P).n` vs `Fin ((P.n+1)*P.n)`); the same breaks `Pi.sub_apply` on `(f - g) j` with `j : Fin (rawDim s)` | State a generic lemma with uniform types and apply it with `refine`/`exact` (defeq unification); close `(f - g) j = f j - g j` by `rfl`; state the unfolded row equation as `have e : … := rfl` and `rw [e]`. |
| M5: `Primrec.list_any` unknown | `Primrec.list_foldr` with `Primrec.or`/`Primrec.beq`, then `List.any_cons`. |
| Earlier (M1–M3) | `simp [eq_comm]` loops; `Primrec.nat_rec` infers its motive; bridge decide instances with `decide_eq_decide.2 Iff.rfl`; Mathlib's `star` clashes with local names. |

## Paper and plan facts worth remembering
- **M4.6 is an external theorem.** It's the almost-semilinear intersection theorem, from Bizière–Leroux–Sutre's FoSSaCS 2026 paper (BVAS → VASS section) plus Leroux 2012 §§4–6 (transformers). See `docs/M4.6-plan.md`.
  - **Lemma 4.6 needs a repair:** carry the semilinear mask through the construction.
  - **M4.3 amalgamation must preserve run size** as well as targets.
- **Repairs so far:** lattice-relative Lemma 6.6 (`lattice_integer_polyhedron_finitary`, which repairs risk 5.11) and decorations including initial leaves (risk 5.3) are done.
- **Useful prior art upstream:** a rational Farkas lemma by Fourier–Motzkin elimination exists in lefttosolve's `proofs/mo-148821.lean`. It has no licence, so it's a reference only; we wrote our own. See `docs/upstream-reuse.md`.
