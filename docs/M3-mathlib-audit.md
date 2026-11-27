# M3: what the pinned Mathlib (0df444a) already provides

Audited on 2026-11-27 by listing the Mathlib tree at the formal-conjectures pin. Astra's
docs/M3-design.md assumed no Presburger or semilinear infrastructure exists. That assumption is wrong.

## Present (classical, Prop-level)

- `Mathlib/ModelTheory/Arithmetic/Presburger/Semilinear/Defs.lean`
  - `IsLinearSet` and `IsSemilinearSet`, in any `AddCommMonoid`.
  - Closure under union, `vadd`, set addition, image, projection (`IsSemilinearSet.proj`) and additive closure.
  - Proper (linearly independent) decompositions.
- `.../Semilinear/Basic.lean`
  - `IsSemilinearSet.inter` and `IsSemilinearSet.diff`.
  - `IsSemilinearSet.compl`, in finitely generated monoids.
  - Semilinearity of solution sets of linear equations.
- `.../Presburger/Basic.lean`: `FirstOrder.Language.presburger`, the language (0, 1, +), with `ℕ` as a structure.
- `.../Presburger/Definability.lean`
  - `presburger.definable_iff_isSemilinearSet`, Ginsburg–Spanier over `ℕ`.
  - The 1-dimensional ultimately-periodic characterisation.
  - `mul_not_definable`.
- `Mathlib/Computability/{DFA,NFA,EpsilonNFA,RegularExpressions,MyhillNerode}.lean`: finite automata.
- `Mathlib/ModelTheory/Encoding.lean`: encodings of terms and formulas. Need to check whether these are Primcodable.
- `Mathlib/Order/WellQuasiOrder.lean`, `Data/Finsupp/WellFounded.lean`: wqo and Dickson-type facts, useful for M4.

## Missing (Mathlib's own TODO in Presburger/Basic.lean)

- The theory of Presburger arithmetic, **quantifier elimination**, and **completeness / decidability**.
- Anything effective: there is no computable decision procedure and no `Computable` statement.

## Consequence for the architecture

- **Codes:** take M3's codes to be Presburger formulas with `d` free variables. `Checker.represent` then follows from `IsSemilinearSet.definable`, already in Mathlib.
- **Checker:** the separator test builds four Presburger sentences from a formula, which is easy and syntactic, and decides them.
- **What M3 reduces to:** a computable, correct decision procedure for Presburger sentences over `ℕ`. That fills Mathlib's TODO, so it's also upstreamable.
- **Two candidate algorithms:**
  - Cooper-style quantifier elimination over formulas.
  - Automata, with Mathlib's DFA/NFA used as the semantic target. This is Astra's recommendation.
