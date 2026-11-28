import BvasReach.Ops.Equation
import BvasReach.Ops.Search
import Mathlib.Tactic.Ring

/-!
# M3.2c.4a: the source-equation automaton

For a linear set `l = (c, P)` with `n` periods and a shift `r`, the automaton reads the
coefficient tracks `λ : Fin n` and the vector tracks `w : Fin d` side by side
(tracks `Fin n ⊕ Fin d`). It accepts exactly when, for every coordinate `i`,

  `c_i + r_i + Σ_k P_{k,i} λ_k = w_i`        (`sourceDFA_correct`).

It is the product over `i` of the carry automata with caps `H_i = capAt r l i`, so it has exactly
`stateBound d r l` states (`card_sourceState`), matching the executable bound in `Ops/Search.lean`.
-/

namespace BvasReach

namespace Auto

open scoped BigOperators
open Search

theorem sum_fin_get {M : Type*} [AddCommMonoid M] (ps : List (List ℕ)) (f : List ℕ → M) :
    ∑ k : Fin ps.length, f (ps.get k) = (ps.map f).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      exact Fin.sum_univ_succ (f := fun k : Fin (ps.length + 1) => f ((p :: ps).get k))

theorem list_prod_map_range (d : ℕ) (f : ℕ → ℕ) :
    ((List.range d).map f).prod = ∏ i : Fin d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
      simp

/-- Coefficients of coordinate `i`'s equation: `P_{k,i}` on `λ_k`, and `-1` on `w_i`. -/
def srcCoef (d : ℕ) (l : List ℕ × List (List ℕ)) (i : Fin d) :
    Fin l.2.length ⊕ Fin d → ℤ
  | .inl k => ((l.2.get k).getD i 0 : ℤ)
  | .inr i' => if i' = i then -1 else 0

/-- The constant of coordinate `i`'s equation: `c_i + r_i`. -/
def srcConst (r : List ℤ) (l : List ℕ × List (List ℕ)) (i : ℕ) : ℤ :=
  (l.1.getD i 0 : ℤ) + r.getD i 0

theorem sum_abs_srcCoef (d : ℕ) (l : List ℕ × List (List ℕ)) (i : Fin d) :
    ∑ j, |srcCoef d l i j| = ((l.2.map fun p => p.getD i 0).sum : ℕ) + 1 := by
  rw [Fintype.sum_sum_type]
  simp only [srcCoef, abs_ite, abs_neg, abs_zero, Nat.abs_cast]
  rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i),
    sum_fin_get l.2 (fun p => ((p.getD i 0 : ℕ) : ℤ)), abs_of_nonneg zero_le_one,
    Nat.cast_list_sum, List.map_map]
  rfl

theorem abs_srcConst_le (r : List ℤ) (l : List ℕ × List (List ℕ)) (i : ℕ) :
    |srcConst r l i| ≤ capAt r l i := by
  have h := Int.toNat_sub_toNat_neg (r.getD i 0)
  unfold srcConst capAt
  apply abs_le.2
  constructor <;> omega

theorem sum_abs_srcCoef_le (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ)) (i : Fin d) :
    ∑ j, |srcCoef d l i j| ≤ capAt r l i := by
  rw [sum_abs_srcCoef]
  unfold capAt
  omega

/-- The states of the source automaton. -/
abbrev SourceState (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ)) :=
  ∀ i : Fin d, CarryState (capAt r l i)

/-- The source-equation automaton for `l` shifted by `r`. -/
def sourceDFA (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ)) :
    DFA (Bits (Fin l.2.length ⊕ Fin d)) (SourceState d r l) :=
  piDFA fun i => equationDFA (srcCoef d l i) (srcConst r l i) (capAt r l i)

theorem card_sourceState (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ)) :
    Fintype.card (SourceState d r l) = stateBound d r l := by
  rw [Fintype.card_pi, stateBound, list_prod_map_range]
  exact Finset.prod_congr rfl fun i _ => card_carryState _

theorem srcSum_eq (d : ℕ) (l : List ℕ × List (List ℕ)) (i : Fin d)
    (x : Fin l.2.length ⊕ Fin d → ℕ) :
    ∑ j, srcCoef d l i j * (x j : ℤ) =
      ∑ k, ((l.2.get k).getD i 0 : ℤ) * x (.inl k) - x (.inr i) := by
  rw [Fintype.sum_sum_type]
  simp only [srcCoef, ite_mul, neg_one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  ring

theorem sourceDFA_correct (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (u : List (Bits (Fin l.2.length ⊕ Fin d))) :
    u ∈ (sourceDFA d r l).accepts ↔
      ∀ i : Fin d, srcConst r l i + ∑ k, ((l.2.get k).getD i 0 : ℤ) * wordValue u (.inl k) =
        wordValue u (.inr i) := by
  rw [sourceDFA, mem_accepts_piDFA]
  refine forall_congr' fun i => ?_
  rw [equationDFA_correct _ _ _ (abs_srcConst_le r l i) (sum_abs_srcCoef_le d r l i), srcSum_eq]
  constructor <;> intro h <;> linarith

end Auto

end BvasReach
