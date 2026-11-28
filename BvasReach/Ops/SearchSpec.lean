import BvasReach.Ops.Coefficients
import BvasReach.Ops.Search
import BvasReach.Ops.Assemble

/-!
# M3.2c.2b: the bounded search is correct, given the small-counterexample theorem

`inclShiftSearch` (`Ops/Search.lean`) checks every coefficient vector and shifted vector below
`bound d r l b`. It is a correct `inclShift` decider as soon as every counterexample can be shrunk
below that bound. That is `SmallCounterexample` (plan §2.6), which the automata modules
(M3.2c.3–5) will prove.

So M3 now reduces to exactly one `Prop`:
`reachability_decidable_of_small : SmallCounterexample → Theorem33 → target`.
-/

namespace BvasReach

open BranchingVAS SemilinearCode
open scoped BigOperators

namespace Search

theorem list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
      simp

/-- The list evaluation agrees with `evalLinear`. -/
theorem combo_eq (d : ℕ) (l : LinearCode) (coef : List ℕ) (i : Fin d) :
    l.1.getD i 0 + combo l.2 coef i = evalLinear d l (vecOfListN l.2.length coef) i := by
  simp only [combo, evalLinear, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    list_sum_map_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ j.isLt]
  rfl

theorem shiftEqB_iff_toZ (d : ℕ) (r : List ℤ) (l : LinearCode) (coef w : List ℕ) :
    shiftEqB d r l coef w = true ↔
      toZ (vecOfListN d w) = toZ (evalLinear d l (vecOfListN l.2.length coef)) + vecOfList d r := by
  rw [shiftEqB_iff]
  constructor
  · intro h
    funext i
    have h1 := h i i.isLt
    rw [combo_eq] at h1
    show ((vecOfListN d w i : ℕ) : ℤ) =
      ((evalLinear d l (vecOfListN l.2.length coef) i : ℕ) : ℤ) + r.getD i 0
    exact h1.symm
  · intro h i hi
    have h1 := congrFun h ⟨i, hi⟩
    change ((w.getD i 0 : ℕ) : ℤ) =
      ((evalLinear d l (vecOfListN l.2.length coef) ⟨i, hi⟩ : ℕ) : ℤ) + r.getD i 0 at h1
    have e : l.1.getD i 0 + combo l.2 coef i =
        evalLinear d l (vecOfListN l.2.length coef) ⟨i, hi⟩ :=
      combo_eq d l coef ⟨i, hi⟩
    rw [e]
    exact h1.symm

theorem linEqB_iff_eval (d : ℕ) (l : LinearCode) (μ w : List ℕ) :
    linEqB d l μ w = true ↔ evalLinear d l (vecOfListN l.2.length μ) = vecOfListN d w := by
  rw [linEqB_iff]
  constructor
  · intro h
    funext i
    rw [← combo_eq d l μ i]
    exact h i i.isLt
  · intro h i hi
    have e : l.1.getD i 0 + combo l.2 μ i =
        evalLinear d l (vecOfListN l.2.length μ) ⟨i, hi⟩ :=
      combo_eq d l μ ⟨i, hi⟩
    rw [e, h]
    rfl

theorem ofFn_mem_box {n B : ℕ} (c : Fin n → ℕ) (hc : ∀ j, c j < B) : List.ofFn c ∈ box B n := by
  refine (mem_box_iff _ _ _).2 ⟨by simp, fun x hx => ?_⟩
  simp only [List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hc j

theorem vecOfListN_lt_of_mem_box {d B : ℕ} {w : List ℕ} (hw : w ∈ box B d) (i : Fin d) :
    vecOfListN d w i < B := by
  obtain ⟨hlen, hlt⟩ := (mem_box_iff _ _ _).1 hw
  have hi : (i : ℕ) < w.length := hlen ▸ i.isLt
  show w.getD i 0 < B
  rw [List.getD_eq_getElem _ _ hi]
  exact hlt _ (List.getElem_mem hi)

/-- **The small-counterexample theorem** (plan §2.6): a counterexample to the inclusion for one
linear set `l` can be chosen with all coefficients and coordinates below `bound d r l b`. This
is the one remaining M3 obligation. -/
def SmallCounterexample : Prop :=
  ∀ (d : ℕ) (r : List ℤ) (l : LinearCode) (b : Code) (coef : Fin l.2.length → ℕ)
    (w : Fin d → ℕ),
    toZ w = toZ (evalLinear d l coef) + vecOfList d r → w ∉ denote d b →
    ∃ (coef' : Fin l.2.length → ℕ) (w' : Fin d → ℕ),
      toZ w' = toZ (evalLinear d l coef') + vecOfList d r ∧ w' ∉ denote d b ∧
      (∀ k, coef' k < bound d r l b) ∧ (∀ i, w' i < bound d r l b)

theorem inclShiftSearch_spec (hS : SmallCounterexample) (d : ℕ) (r : List ℤ) (a b : Code) :
    inclShiftSearch d r a b = true ↔
      ∀ v ∈ denote d a, ∀ w, toZ w = toZ v + vecOfList d r → w ∈ denote d b := by
  rw [inclShiftSearch_iff]
  constructor
  · rintro hall v ⟨l, hl, hv⟩ w hw
    by_contra hwb
    obtain ⟨coef, rfl⟩ := (mem_linearDenote_iff_coefficients d l v).1 hv
    obtain ⟨coef', w', hw', hwb', hc', hwlt⟩ := hS d r l b coef w hw hwb
    have hcheck := (checkLinear_iff _ _ _ _ _).1 (hall l hl)
    have hshift : shiftEqB d r l (List.ofFn coef') (List.ofFn w') = true := by
      rw [shiftEqB_iff_toZ, vecOfListN_ofFn, vecOfListN_ofFn]
      exact hw'
    obtain ⟨l', hl', μ, -, hlin⟩ := (memberBelow_iff _ _ _ _).1
      (hcheck _ (ofFn_mem_box coef' hc') _ (ofFn_mem_box w' hwlt) hshift)
    rw [linEqB_iff_eval, vecOfListN_ofFn] at hlin
    exact hwb' ⟨l', hl', (mem_linearDenote_iff_coefficients d l' w').2 ⟨_, hlin⟩⟩
  · intro hincl l hl
    rw [checkLinear_iff]
    intro coef _ wL hwL hshift
    rw [shiftEqB_iff_toZ] at hshift
    obtain ⟨l', hl', hmem⟩ :=
      hincl _ ⟨l, hl, (mem_linearDenote_iff_coefficients d l _).2 ⟨_, rfl⟩⟩ _ hshift
    obtain ⟨μ, hμ, hμb⟩ := (mem_linearDenote_iff_bounded_coefficients d l' _).1 hmem
    have hv : vmax (vecOfListN d wL) < bound d r l b :=
      (Finset.sup_lt_iff (by simpa using bound_pos d r l b)).2 fun i _ =>
        vecOfListN_lt_of_mem_box hwL i
    rw [memberBelow_iff]
    refine ⟨l', hl', List.ofFn μ, ofFn_mem_box μ fun j => lt_of_le_of_lt (hμb j) hv, ?_⟩
    rw [linEqB_iff_eval, vecOfListN_ofFn]
    exact hμ

/-- The `InclShiftDecider`, given the small-counterexample theorem. -/
def inclShiftDeciderOfSmall (hS : SmallCounterexample) : InclShiftDecider where
  f := inclShiftSearch
  computable := computable_inclShiftSearch
  spec := inclShiftSearch_spec hS

end Search

open Search in
/-- **M3 reduced to one `Prop`:** the formal-conjectures target from the small-counterexample
theorem (M3.2c.3–5) and Theorem 3.3 (M4). -/
theorem reachability_decidable_of_small (hS : SmallCounterexample) (h : Theorem33) :
    ComputablePred fun p : Σ d : ℕ, Bvas d × (Fin d → ℤ) => p.2.1.Reachable p.2.2 :=
  reachability_decidable_of_decider (inclShiftDeciderOfSmall hS) h

end BvasReach
