# M5 — Decidability of propositional MELL

**Target:** `ComputablePred (fun s : Sequent => Provable s)`, for the one-sided calculus below, **with both units and cut**.  
**Dependency on M4:** one application of the proved reachability decider, at the end.  
**Construction:** cut elimination → finite promotion interfaces → a machine with full zero tests → a machine without tests → one stateless BVAS instance.

## Sources and scope

- Use the TOCL numbering in [Lazić–Schmitz, author manuscript](https://wrap.warwick.ac.uk/id/eprint/67995/1/WRAP_0070379-cs-070615-acm.pdf).
  §§2.1–2.2 give one-sided classical propositional LL, including cut, and define MELL by removing the additives, **not** the units.
  §4.1, Proposition **4.1(2)** gives **MELL provability to BVASS with full zero tests**, with ordinary reachability in the ordinary MELL case.
  Their route is via Fact 4.2 (intuitionistic translation), then §4.1.2, Figure 3, Claim 4.3.1 and Proposition 4.3(2).
  §3.3.3, Lemma **3.3** eliminates full zero tests by a **many-one** reduction; Remark 3.4 is a different, oracle reduction.
  Proposition 4.6(2) is the *opposite* direction and is not the theorem we need.
- [De Groote–Guillaume–Salvati, LICS 2004](https://members.loria.fr/PdeGroote/papers/lics04.pdf) also give the required direction:
  §4 passes through restrictions of IMELL; §5.2, Proposition **6**, maps the resulting restricted sequents to VATA nonemptiness at a specified final configuration.
  §5.1, Proposition 5, goes the other way. Proposition 6 alone is **not** a translation of arbitrary classical sequents.
- **Our adaptation:** keep Lazić–Schmitz's subformula counters, finite storage of reusable context, split, and full-zero-test elimination.
  Work directly on classical sequents: store a subset of `?`-formulas **only at promotion**; elsewhere count every occurrence.
  M5.3 and M5.5 below are the proofs required *instead of* formalising the translation through ILZ.
  Neither paper licenses proof search with arbitrary cuts over a finite subformula table.
- [Bimbó (2015)](https://doi.org/10.1016/j.tcs.2015.06.019) claimed decidability; [Straßburger (2019), §4.3](https://doi.org/10.1016/j.tcs.2019.02.022) identified a gap in completeness of the bounded search.
  M5 does not repair or use that argument: it transports the project's proved instance of the [Bizière–Leroux–Sutre reachability theorem](https://arxiv.org/abs/2607.09558).

## M5.1 — Public syntax, calculus, and input coding

Files below are relative to `BvasReach/M5/`. Use `Syntax.lean`, `Calculus.lean`, `FormulaCode.lean`;
namespace `BvasReach.M5`, `open BranchingVAS` in machine files. Code blocks without bodies specify declarations to implement.

```lean
inductive Formula where
  | atom : ℕ → Bool → Formula
  | tens : Formula → Formula → Formula
  | parr : Formula → Formula → Formula
  | one : Formula
  | bot : Formula
  | bang : Formula → Formula
  | quest : Formula → Formula
  deriving DecidableEq

def Formula.dual : Formula → Formula
  | .atom n b => .atom n (Bool.not b)
  | .tens a b => .parr (dual a) (dual b)
  | .parr a b => .tens (dual a) (dual b)
  | .one => .bot
  | .bot => .one
  | .bang a => .quest (dual a)
  | .quest a => .bang (dual a)

abbrev Sequent := List Formula

inductive Provable : Sequent → Prop where
  | initial (p : ℕ) : Provable [.atom p true, .atom p false]
  | exch {Γ Δ : Sequent} : Γ.Perm Δ → Provable Γ → Provable Δ
  | unitI : Provable [.one]
  | botI {Γ : Sequent} : Provable Γ → Provable (.bot :: Γ)
  | parrI {a b : Formula} {Γ : Sequent} :
      Provable (a :: b :: Γ) → Provable (.parr a b :: Γ)
  | tensI {a b : Formula} {Γ Δ : Sequent} :
      Provable (a :: Γ) → Provable (b :: Δ) → Provable (.tens a b :: (Γ ++ Δ))
  | derel {a : Formula} {Γ : Sequent} :
      Provable (a :: Γ) → Provable (.quest a :: Γ)
  | weak {a : Formula} {Γ : Sequent} :
      Provable Γ → Provable (.quest a :: Γ)
  | contr {a : Formula} {Γ : Sequent} :
      Provable (.quest a :: .quest a :: Γ) → Provable (.quest a :: Γ)
  | prom {a : Formula} {Δ : Sequent} :
      Provable (a :: Δ.map Formula.quest) → Provable (.bang a :: Δ.map Formula.quest)
  | cut {a : Formula} {Γ Δ : Sequent} :
      Provable (a :: Γ) → Provable (a.dual :: Δ) → Provable (Γ ++ Δ)
```

Define `inductive CutFree : Sequent → Prop` by exactly the same constructors up to and including `prom`, with `CutFree` throughout.
No mix, no arbitrary initial context, no global structural weakening/contraction. `true` is positive polarity.
An empty sequent is an input, not a nullary rule. Exchange is permutation, not equality of supports.

```lean
theorem dual_dual (a : Formula) : a.dual.dual = a
theorem cf_identity (a : Formula) : CutFree [a, a.dual]
theorem cf_to_provable {Γ : Sequent} : CutFree Γ → Provable Γ
theorem cf_weak_many {Γ : Sequent} (Δ : Sequent) :
    CutFree Γ → CutFree (Δ.map Formula.quest ++ Γ)
theorem cf_contract_many {Γ : Sequent} (Δ : Sequent) :
    CutFree (Δ.map Formula.quest ++ Δ.map Formula.quest ++ Γ) →
    CutFree (Δ.map Formula.quest ++ Γ)
```

Identity expansion is by formula induction: combine the two identities by tensor and par; use `unitI, botI` for the units;
for the exponentials derelict the dual side **before** promoting. Thus atomic initials implement the usual general identity.

**Pin one transparent syntax encoding.** Use a bijection with `ℕ`; do not rely on deriving a computability proof for a recursive inductive.
The following specifies even the behavior of the decoder off any particular input proof.

```lean
def Formula.code : Formula → ℕ
  | .one => 0
  | .bot => 1
  | .atom p false => 2 + 6*p
  | .atom p true => 2 + 6*p + 1
  | .tens a b => 2 + 6 * Nat.pair (code a) (code b) + 2
  | .parr a b => 2 + 6 * Nat.pair (code a) (code b) + 3
  | .bang a => 2 + 6 * code a + 4
  | .quest a => 2 + 6 * code a + 5

def Formula.readFuel : ℕ → ℕ → Formula
  | 0, _ => .one
  | h+1, n =>
    if n = 0 then .one else if n = 1 then .bot else
    let k := (n-2) / 6
    match (n-2) % 6 with
    | 0 => .atom k false
    | 1 => .atom k true
    | 2 => .tens (readFuel h (Nat.unpair k).1) (readFuel h (Nat.unpair k).2)
    | 3 => .parr (readFuel h (Nat.unpair k).1) (readFuel h (Nat.unpair k).2)
    | 4 => .bang (readFuel h k)
    | _ => .quest (readFuel h k)

def Formula.readCode (n : ℕ) : Formula := readFuel (n+1) n
theorem Formula.read_code (a : Formula) : readCode (code a) = a
theorem Formula.code_read (n : ℕ) : code (readCode n) = n

def formulaEquiv : Formula ≃ ℕ :=
  ⟨Formula.code, Formula.readCode, Formula.read_code, Formula.code_read⟩
instance formulaPrimcodable : Primcodable Formula := Primcodable.ofEquiv ℕ formulaEquiv
```

Strengthen both inverse proofs to arbitrary fuel greater than the code. Each child code is strictly smaller
([`Nat.unpair_left_le`, `Nat.unpair_right_le`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Pairing.html)).
The transported [formula encoding](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/Primrec/Basic.html) and
[`Primcodable.list`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/Primrec/List.html) give `Primcodable Sequent` by inference.
[`Mathlib.Logic.Equiv.Multiset`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Equiv/Multiset.html) supplies `Multiset.encodable`
and, for denumerable elements, `Denumerable.multiset` (a different encoding); `Primcodable.ofDenumerable` is also available.
`Encodable` alone is not the needed PR interface. Use lists for all effective inputs, not an unspecified choice of quotient representatives.

Dependencies: none beyond Lean/Mathlib. Calculus lemmas and coding can proceed independently after fixing `Formula`. **350–650 lines, high confidence.**

## M5.2 — Cut elimination, as a proposition, not a normaliser

Files: `Phase.lean`, `CutElim.lean`. Recommend **semantic cut elimination**: we need existence, not reduction of individual proof objects.
Follow the canonical model in [Lafont, *Linear Logic Pages*, pp. 15–17, “Phase spaces” through “Syntactical model”](https://www.i2m.univ-amu.fr/perso/yves.lafont/pub/llpages.pdf).
This avoids defining a cut-rank measure that fails when a promoted proof is duplicated. Formalise only the one syntactical model.

```lean
abbrev Ctx := Multiset Formula
def pole (g : Ctx) : Prop := ∃ l : Sequent, (l : Ctx) = g ∧ CutFree l
def orth (X : Set Ctx) : Set Ctx := {g | ∀ h ∈ X, pole (g + h)}
def close (X : Set Ctx) : Set Ctx := orth (orth X)
def val : Formula → Set Ctx
def tests : Sequent → Set Ctx
def Valid (Γ : Sequent) : Prop := ∀ g ∈ tests Γ, pole g

theorem val_closed (a : Formula) : close (val a) = val a
theorem val_dual (a : Formula) : val a.dual = orth (val a)
theorem phase_sound {Γ : Sequent} : Provable Γ → Valid Γ
theorem phase_reflect (a : Formula) : val a ⊆ orth ({({a} : Ctx)} : Set Ctx)
theorem valid_cutFree {Γ : Sequent} : Valid Γ → CutFree Γ
theorem provable_iff_cutFree (Γ : Sequent) : Provable Γ ↔ CutFree Γ
```

Write `X·Y` here for `{x+y | x∈X, y∈Y}`, `K` for multisets of quest-headed formulas, `o` for `orth`, `c` for `close`.
`val` on positive `p` is `o{[p]}`, on negative `p` its orthogonal; `one` is `c{0}`, `bot` is `o{0}`.
Tensor is `c(X·Y)`, par is `o(oX·oY)`, bang is `c(K ∩ X)`, quest is `o(K ∩ oX)`.
`tests [] = {0}` and `tests (a::Γ) = o(val a)·tests Γ`. Here `[a]` in the mathematics denotes a singleton multiset.

1. Prove triple orthogonal equals single orthogonal, and `o(cX·Y) = o(X·Y)` by reassociation.
   This last identity lets a soundness proof on products test the **generators** of any closed factor.
2. Soundness is induction on `Provable`. For cut, sums of context tests from the two premises belong to `val a` and `o(val a)` respectively, hence their sum lies in the pole.
   For promotion, first test the quest context on generators in `K`; their sum lies in `K` and, by the premise and closedness, in `val a`.
   For weakening/contraction on generators use `pole g → pole (g+k)` and `pole (g+k+k) → pole (g+k)` for `k∈K`, from M5.1. Then extend from generators.
3. Prove `phase_reflect` by formula induction, **not** an equality assuming cut elimination.
   For tensor combine generator witnesses by `tensI`, then close; for par use the singleton tests of both children, then `parrI`.
   For bang, a generator `k∈K ∩ val a` gives a cut-free proof of `a,k`; promote it.
   For quest, `[?a]` itself belongs to `K ∩ o(val a)` by reflection for `a` and dereliction.
   The negative atom case uses the atomic initial; for `one` use its singleton proof, for `bot` append bottom to a pole witness.
4. Reflection gives `[a] ∈ o(val a)` for every `a`. Choose these very tests in `Valid Γ`, then exchange the pole witness back to the input list.
   Combine with `cf_to_provable`. None of `pole`, `val`, or their membership tests needs a decider.

Dependencies: M5.1 calculus only; **off the reduction critical path** until the full theorem. **650–1,200 lines, medium confidence.**
Syntactic fallback: [Laurent's YALLA](https://perso.ens-lyon.fr/olivier.laurent/yalla/) has cut admissibility with list exchange and proof objects in `Type`.
Port its exponential substitution argument, not the claim that ordinary cut-height induction survives contraction; allow **1,500–3,000** lines for this alternative.

## M5.3 — Subformulas and finite promotion interfaces

File: `Analytic.lean`. No focusing, atom renaming, or bound on multiplicities in a general sequent.

```lean
def Formula.subs : Formula → List Formula
def table (s : Sequent) : List Formula := (s.flatMap Formula.subs).eraseDups
def Inside (S Γ : Sequent) : Prop := ∀ a ∈ Γ, a ∈ S
def questTable (s : Sequent) : Sequent
inductive Scoped (s : Sequent) : Sequent → Prop
theorem cf_scoped (s Γ : Sequent) (h : Inside (table s) Γ) :
    CutFree Γ → Scoped s Γ
theorem scoped_cf {s Γ : Sequent} : Scoped s Γ → CutFree Γ
theorem scoped_at_root (s : Sequent) : CutFree s ↔ Scoped s s
```

`subs` is preorder traversal including the formula itself, then its children left to right. `questTable` filters the distinct table to quest-headed entries.
`Scoped s` copies the cut-free rules with `Inside (table s) conclusion` on **each** constructor; replace promotion by
`U.Sublist (questTable s) → Scoped s (a :: U) → Scoped s (.bang a :: U)`, with the same conclusion check.
`U` consists of the *guarded formulas themselves*, not their bodies. Do not restrict the logical contraction or weakening rules further.

For `cf_scoped`, induct on the cut-free proof with the membership hypothesis generalised:
every premise stays inside the table by closure under immediate subformulas or by membership in the conclusion.
This is the subformula argument even at weakening (search towards premises removes the weakened formula).
For ordinary promotion with side list `L`, take `U` by filtering `questTable s` for membership in `L`.
Exchange and contract the premise `a,L` to `a,U`, use restricted promotion, then weaken back the missing copies and exchange.
Do this **on the side list only**: the distinguished `a` may itself occur in `L`. Prove these two list manipulations for an arbitrary protected head.
In reverse, a sublist of `questTable s` is a `map Formula.quest` of a list of bodies. All other cases just forget bounds.

Dependencies: M5.1 calculus, not M5.2. **250–500 lines, high confidence.**

## M5.4 — The actual reduction map

Files: `Machine.lean`, `LogicMachine.lean`, `TestBanks.lean`, `Control.lean`. All arrows below go **from premises to conclusion** (leaves to root);
in particular unary offsets below are not the paper's top-down proof-search offsets.

```lean
abbrev Row (d : ℕ) := Fin d → ℤ

structure ZSys (n d : ℕ) where
  leaves : List (Fin n × Row d)
  moves : List (Fin n × Row d × Fin n)
  joins : List (Fin n × Fin n × Fin n)
  checks : List (Fin n × Fin n)

structure Program where
  n : ℕ
  d : ℕ
  sys : ZSys n d
  root : Fin n
  goal : Row d

inductive ZTree {n d : ℕ} (T : ZSys n d) : Fin n → Row d → Type where
  | leaf {q x} : (q,x) ∈ T.leaves → 0 ≤ x → ZTree T q x
  | move {p u q x} : (p,u,q) ∈ T.moves → ZTree T p x →
      0 ≤ x + u → ZTree T q (x + u)
  | join {p r q x y} : (p,r,q) ∈ T.joins → ZTree T p x →
      ZTree T r y → ZTree T q (x + y)
  | check {p q} : (p,q) ∈ T.checks → ZTree T p 0 → ZTree T q 0

def Accept (P : Program) : Prop := Nonempty (ZTree P.sys P.root P.goal)
abbrev Instance := Σ d : ℕ, Bvas d × (Fin d → ℤ)
def Hit (I : Instance) : Prop := I.2.1.Reachable I.2.2

def logic (s : Sequent) : Program
def banks (P : Program) : Program
def eraseControl (P : Program) : Instance
def reduce (s : Sequent) : Instance := eraseControl (banks (logic s))
```

### A. `logic s`: one counter per distinct subformula

Let `S = table s`, `m = S.length`, `Q = questTable s`. Write `e(a)` for the unit row at the index of `a∈S`,
`v(L)` for the sum of these rows, counting repetitions. There is one ordinary state `run`.
The root query is `(run,v(s))`, **not** the zero vector. Enumerate only the following leaves and instructions.

| Cut-free rule | Machine instruction(s) |
|---|---|
| Initial | Leaf `(run,e(p⁺)+e(p⁻))` for each positive atom in `S` whose negative mate is also in `S`. |
| `1` | Leaf `(run,e(1))` if `1∈S`. No leaf for `⊥`. |
| `⊥` | Replace `0` by `e(⊥)` if `⊥∈S`. |
| Par `C=A⅋B` | Replace `e(A)+e(B)` by `e(C)`. |
| Dereliction `C=?A` | Replace `e(A)` by `e(C)`. |
| Weakening `C=?A` | Replace `0` by `e(C)`. |
| Contraction `C=?A` | Replace `2e(C)` by `e(C)`. |
| Tensor `C=A⊗B` | Moves `run --(-e(A))--> L_C`, `run --(-e(B))--> R_C`; join `(L_C,R_C,H_C)`; move `H_C --(+e(C))--> run`. |
| Promotion `C=!A` | For **each** sublist `U` of `Q`, move `run --(-e(A)-v(U))--> P_C,U`; check `(P_C,U,D_C,U)`; move `D_C,U --(+e(C)+v(U))--> run`. |

For rows generated by a connective, enumerate `C∈S` with that head; children are in `S`.
“Replace `a` by `b`” always expands to `run --(-a)--> private --(+b)--> run`.
The intermediate nonnegativity test is essential: a net `-e(C)` would contract **one to zero**.
Tensor must consume the two designated formulas in **separate children**, not just in their sum.
The promotion check is of the **entire residual row**. An extra linear formula cannot pass it.
There are no other instructions; exchange does not generate a move.

Allocate one private state per replacement, three per tensor, two per `(C,U)` promotion; all are disjoint, including `L_C ≠ R_C` when `A=B`.
Implementation order: `run` first, then traverse `S`; within `?` use dereliction, weakening, contraction in that order.
Enumerate sublists by skip/take recursion; use list positions or offsets in this descriptor list as state numbers.
This finite interface list can be exponential. Do not enumerate all sequents over `S`.

### B. `banks P`: eliminate the full zero tests, in one instance

For `n=P.n`, use levels `i=0,…,n` (one spare level relative to a sharper bound).
States are `(i,q)` numbered `i*n+q`; data are `n+1` banks of `d=P.d` integers, coordinate `i*d+j`.
Write `at(i,x)` for row `x` in bank `i`, zero elsewhere.

- At every level copy each leaf `(q,x)` as `((i,q),at(i,x))`, each move with offset `at(i,u)`,
  and each join with all three states at `i`. Joins sum the **whole** data rows.
- Replace a check `(p,q)` by zero-offset moves `(i+1,p) → (i,q)` for `0≤i<n`.
  No check survives. In proof search the level increases when passing into the premise of promotion.
- The root is `(0,P.root)`, the goal `at(0,P.goal)`. In particular **all inactive banks must be zero at acceptance**.

This is the fresh-coordinate many-one construction of [Lazić–Schmitz, §3.3.3, Lemma 3.3](https://wrap.warwick.ac.uk/id/eprint/67995/1/WRAP_0070379-cs-070615-acm.pdf#page=10),
with slack in the path bound. Use the actual state at the other end of the check, not a self-loop between copies of `q`.

### C. `eraseControl P`: eliminate states in the test-free program

For `N=P.n`, `k=P.d`, use dimension `k+2*N`: data first, then `N` **ready** tokens `E_q`, then `N` **pending** tokens `F_q`.
All displayed tokens are basis vectors in disjoint control coordinates. Generate `Bvas.mk ax un bin`:

- `ax`: for each `(q,x)` in `P.sys.leaves`, concatenate data `x` and control `E_q`.
- `un`: for each `(p,u,q)` give offset `(u, F_q-E_p)`; for every `q` also give commit offset `(0,E_q-F_q)`.
- `bin`: for each join `(p,r,q)` give offset `(0,F_q-E_p-E_r)`.
- Target: `(P.goal,E_(P.root))`. The function ignores `checks`; its equivalence lemma **requires** `checks=[]`.

Two colors prevent cancellation when an output state equals an input state. Every successful node carries exactly one token.
If `p=r` the binary rule requires **two** `E_p` in the sum. No ordering test is needed: the two child derivations can be swapped.
For the composite, letting `n,m` be the logic machine's state count and dimension, the final dimension is `(n+1)*m + 2*((n+1)*n)`.
All rows are signed `ℤ` rows. The supplied `Reachable.base` admits a listed row **only if nonnegative**; unary and binary rules check their *result*.
Keep that hypothesis even in generic leaf simulations. Logical leaves themselves have no negative entries.

Dependencies: machine IR independent of logic; A depends on M5.1 and the M5.3 interface specification; B and C can be built independently of A and each other.
**650–1,100 lines for definitions, enumeration and list-membership APIs, medium confidence**, excluding correctness.

## M5.5 — Correctness obligations

Files: `LogicCorrect.lean`, `BankCorrect.lean`, `ControlCorrect.lean`, `ReductionCorrect.lean`.
Use `logicVec s Γ : Row (logic s).d` for the counts in table order; it is defined even on out-of-scope lists, but use reflection only with `Inside`.
Define `expand s x` by repeating each table entry `(x j).toNat` times.

```lean
theorem logic_forward (s Γ : Sequent) (h : Scoped s Γ) :
    Nonempty (ZTree (logic s).sys (logic s).root (logicVec s Γ))
theorem logic_backward (s Γ : Sequent) (h : Inside (table s) Γ) :
    Nonempty (ZTree (logic s).sys (logic s).root (logicVec s Γ)) → Scoped s Γ
theorem cf_iff_accept (s : Sequent) : CutFree s ↔ Accept (logic s)

def ZTree.maxTests {n d : ℕ} {T : ZSys n d} {q x} (t : ZTree T q x) : ℕ
theorem short_witness (P : Program) (h : Accept P) :
    ∃ t : ZTree P.sys P.root P.goal, t.maxTests ≤ P.n
theorem banks_forward (P : Program) : Accept P → Accept (banks P)
theorem banks_backward (P : Program) : Accept (banks P) → Accept P
theorem banks_no_checks (P : Program) : (banks P).sys.checks = []

def packState (P : Program) (q : Fin P.n) (pending : Bool) (x : Row P.d) :
    Row (eraseControl P).1
theorem control_forward (P : Program) (hz : P.sys.checks = []) :
    Accept P → Hit (eraseControl P)
theorem control_decode (P : Program) (w : Row (eraseControl P).1)
    (h : (eraseControl P).2.1.Reachable w) :
    ∃ q b x, w = packState P q b x ∧ Nonempty (ZTree P.sys q x)
theorem control_iff (P : Program) (hz : P.sys.checks = []) :
    Accept P ↔ Hit (eraseControl P)

theorem cutFree_iff_hit (s : Sequent) : CutFree s ↔ Hit (reduce s)
theorem provable_iff_hit (s : Sequent) : Provable s ↔ Hit (reduce s)
```

**A, logic.** First prove `expand (logicVec Γ)` is a permutation of in-scope `Γ`, and counts of `expand x` equal `x` when `0≤x`.
Induct on `Scoped` for `logic_forward`. Exchange preserves counts. For replacement, subtract the displayed principal occurrences, leaving the context;
for promotion, this subtraction leaves *exactly zero*. For tensor use the two IHs separately.

For `logic_backward`, induct on the tree with a predicate on **every state**, not just `run`. If residual row is `x`, require:
- `run`: `Scoped s (expand s x)`;
- replacement private state: derivability with `expand s x` plus the consumed multiset;
- `L_C`, `R_C`: derivability with respectively `A`, `B` added back; `H_C`: derivability with `C` added back, by tensor at the join;
- `P_C,U`: derivability with `A,U` added back; `D_C,U`: `x=0` and derivability of `C,U`.

Exchange as necessary in all four cases. For the check, its child has row zero, so the exact restricted promotion applies.
Membership inversion on the emitted instructions ensures there is no other producer of a private state.
At the target use the permutation lemma, not injectivity of counts on *all* lists.

**B, tests.** `maxTests` is zero at leaves, unchanged at moves, max at joins, successor at checks.
Among witnesses take one of least **total node count**. If a path has more than `n` checks, two check conclusion nodes on it have the same state;
both rows are zero. Replace the ancestor subtree by the proper descendant with that identical root label.
Rebuilding the enclosing path preserves the root and strictly decreases size. Formalise subtree replacement or a typed one-hole path; do not recurse on a proof in `Prop` to compute size.
Given the short tree, lift a subtree at level `i` whenever `i+t.maxTests≤n`, with exactly `at(i,x)` data. This proves `banks_forward`.

For the converse, first prove by induction that any reachable row at level `i` is zero in banks **below** `i` (smaller indices).
Do **not** claim it is zero above `i`. Then induct with the hypothesis that the conclusion is clean, i.e. zero outside the active bank.
At an ordinary move inactive coordinates are unchanged. At a join, zero sum of two nonnegative entries forces both zero, even in inactive banks.
At a level-changing move the whole row is unchanged: child-level support forces bank `i` zero, parent cleanliness forces every other bank zero.
Thus it was a genuine `(p,0) → (q,0)` check. Root cleanliness is part of the target.

**C, states.** Forward induction emits a rule and then a commit (leaves are already ready).
For `control_decode`, induct on the given `Bvas.Reachable`, generalising the token/color; in the base case project `hcfg` to the data.
At a non-commit unary step, nonnegativity at `E_p` forces a ready `p`; at a commit it forces a pending `q`.
At a join the negative ready coefficients consume **both** input tokens with the prescribed multiset of labels.
Project the result onto data and use the IR constructor. Pending means the new IR configuration is *already justified*, so commit preserves its witness.
Injectivity on ready targets finishes `control_iff`. No third kind of reachable control vector is possible.

Dependencies: A, B and C correctness can proceed independently against M5.4. `cutFree_iff_hit` composes their iff's; only `provable_iff_hit` uses M5.2.
**1,100–2,100 lines, medium confidence**; budget the upper end for the tree surgery and inversions, not for the final composition.

## M5.6 — Effective map and assembly

Files: `CompileCode.lean`, `Decidable.lean`. Import `Mathlib.Computability.Reduce`, `Mathlib.Computability.Partrec`,
the supplied `BranchingVAS` interface, and in the last file the project modules exporting the two M4 constants.
Prove computability **into the supplied sigma instance**. There is no need for a uniform instance on `Program` or on arbitrary dependent rows.

```lean
abbrev Raw := ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ) × List ℤ
def rawReduce (s : Sequent) : Raw
def readRaw (r : Raw) : Instance
theorem raw_correct (s : Sequent) : readRaw (rawReduce s) = reduce s
theorem primrec_rawReduce : Primrec rawReduce
theorem primrec_readRaw : Primrec readRaw
theorem computable_reduce : Computable reduce
theorem mell_manyOne : ManyOneReducible Provable Hit
theorem cutFree_decidable : ComputablePred (fun s : Sequent => CutFree s)
theorem provability_decidable : ComputablePred (fun s : Sequent => Provable s)
```

- `rawReduce` emits `(dimension, leaf rows, unary offsets, binary offsets, target)` using ordinary lists. Share loop order and state numbering with M5.4;
  prove row-entry equalities and then list equalities. Generate each dense row by mapping over `List.range dimension`.
  On codes, subformulas can be computed by a table filled for `0,…,code a` in increasing order; both child entries are already available.
  Use list folds for deduplication (match the chosen `eraseDups` order), indexing, filtering and counting; sublists by doubling a list of masks.
  Products of finite loops are nested maps and concatenations. All bounds, masks, comparisons, signed coefficients and level offsets are primitive recursive.
  This is a PR proof about a **compiler**; it imposes no PR time bound on deciding reachability.
- `readRaw` is exactly the tuple-to-sigma function in the brief, mapping `BranchingVAS.vecOfList d` over each list and using `Bvas.mk`.
  To prove `primrec_readRaw`, use `Primrec.encode_iff`: the code of its output is the tuple code after mapping
  `List.ofFn (vecOfList d row)` over the three lists and normalising the target likewise.
  This is the PR retraction calculation already in the supplied instance (`BranchingVAS.primrec_ofFn_vecOfList`), including padding/truncation for arbitrary raw rows.
  On generated rows prove each length is the advertised dimension. Compose and rewrite by `raw_correct`; do not infer `Computable` just from a Lean `def`.
- Witness `mell_manyOne` by `⟨reduce, computable_reduce, provable_iff_hit⟩`. Use the same witness with `cutFree_iff_hit` for the early theorem.
  The [Mathlib theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/Reduce.html#ComputablePred.computable_of_manyOneReducible) takes the reduction **first**:
  `ComputablePred.computable_of_manyOneReducible mell_manyOne (BvasReach.reachability_decidable_of_theorem33 BvasReach.M4.theorem33)`.
  Fallback: take a computable Boolean characteristic function for `Hit`, compose with `computable_reduce`, and transport pointwise by `provable_iff_hit`
  using [`ComputablePred.computable_iff` / `ComputablePred.of_eq`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/RE.html).

Dependencies: PR work starts as soon as M5.1 coding and M5.4 enumeration are fixed; no need to wait for correctness or cut elimination.
Final assembly needs M5.5 and the existing reachability theorem. **550–1,100 lines, medium confidence**; assembly itself should be under 30.

## Landing order and risk checks

1. Freeze syntax, analytic interfaces, and the three compiler signatures. Land `control_iff` first: it is useful for any ordinary finite-control BVASS.
   Then land `banks_forward/backward`; neither requires a single logical proof. In parallel develop M5.2 and the logic front end.
2. **Riskiest adaptation:** promotion in the direct classical front end. Prove `cf_scoped` and the `P,D` state invariants before optimising any rule list.
   Regression cases: `⊢ !1`; `⊢ !p,?p⊥`; not `⊢ !p,p⊥`; duplicated quest side formulas; a principal formula also present in the side list.
   Also check empty input, repeated tensor children, and `⊢ 1` versus `⊢ 1,1`. Never substitute coverability for equality at the target.
3. **Hardest metatheorem:** soundness/reflection of exponentials in M5.2, or promoted multicut if using the syntactic fallback.
   Land `cutFree_decidable` **including units and unrestrictedly nested exponentials** without importing `CutElim.lean`.
   Then add the cut-bearing theorem solely through `provable_iff_cutFree`. If the zero-test backend slips, the test-free compiler already handles the no-promotion fragment;
   label any such interim result explicitly, not “MELL is decidable”.
4. Keep executable enumeration free of classical choices; minimum witnesses and phase semantics live only in correctness proofs.
   Use pointwise integer inequalities, pin `Fin` binder types at block boundaries, and use extensionality lemmas for the layouts.
   Keep names flatten-safe, use positional `Bvas.mk` and `b.1`, no new notation or linter-forbidden commands.
   Audit the two public decidability theorems with the **proved M4 term**, not an assumed reachability oracle.
## Review notes (Opus, 2026-12-06)

Checked by hand before the skeleton; nothing looked false.
- **M5.2 (Okada-style phase cut elimination):** `val_dual` holds for every connective (tensor/par via `o(cX·Y) = o(X·Y)`,
  exponentials via triple orthogonal). `phase_reflect` goes through in all eight cases as sketched; K satisfies the
  phase-space conditions `k ∈ c{0}` (weakening) and `k ∈ c{k+k}` (contraction) from `cf_weak_many`/`cf_contract_many`.
- **A (logic machine):** every rule is "subtract premises, test ≥ 0, add conclusion"; promotion's check forces the
  residual to be exactly `A,U`. `U` ranges over sublists of the deduplicated `?`-table, which `cf_scoped` justifies by
  contracting duplicates in the side list and weakening them back.
- **B (banks):** rows at level `j` vanish below bank `j`; a level-down move carries junk in bank `i+1` that nothing at
  level `≤ i` can remove, so the clean goal forces genuine zero tests. Pigeonhole bounds checks per path by `n`.
- **C (control):** two colours stop self-loop moves `p → p` from cancelling to a stateless offset; a join with `p = r`
  needs two ready `E_p` tokens. Final dimension `(n+1)·m + 2·(n+1)·n`.
- Engineering risk is M5.6 (`Primrec` of the compiler on transported `ℕ` codes, via `Primrec.nat_strong_rec`), not the
  maths. `List.eraseDups` has a thin API; `List.dedup` (Mathlib) is an acceptable substitute if the order is pinned.
