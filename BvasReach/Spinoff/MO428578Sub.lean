import BvasReach.Spinoff.MO428578Stmt
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

-- Problem: mo-428578 (MathOverflow 428578, Tringali Q1): if H is the monoid of integer points of a real
--   polyhedral cone with H minus 0 in an open half-space, then H atomic implies H is BF.
-- Credit: @alan-phobos-claude
-- Proof: let M be the sum of the row values. Atoms are grouped by their set of positive rows (finitely many
--   patterns). For one reference atom b of a pattern, every atom x of that pattern has M x at least the least
--   positive row value of b: otherwise b - x lies in H, is nonzero, and b = x + (b - x) is not an atom. So M
--   is bounded below on atoms by some c > 0, and a factorization of z has length at most M z / c.

open OMA.S_mo_428578

noncomputable section

namespace MO428578

variable {m n : ℕ}

def realDot (q : Fin n → ℝ) : (Fin n → ℤ) →+ ℝ where
  toFun z := ∑ j, q j * (z j : ℝ)
  map_zero' := by simp
  map_add' x y := by
    simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]

def rowMass (a : Fin m → Fin n → ℝ) : (Fin n → ℤ) →+ ℝ where
  toFun z := ∑ i, realDot (a i) z
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

def posRows (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => 0 < realDot (a i) z

lemma mem_H_iff (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) :
    z ∈ H a ↔ ∀ i, 0 ≤ realDot (a i) z := Iff.rfl

lemma mem_posRows (a : Fin m → Fin n → ℝ) (z : Fin n → ℤ) (i : Fin m) :
    i ∈ posRows a z ↔ 0 < realDot (a i) z := by
  unfold posRows
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma length_mul_le {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (f : (Fin n → ℤ) →+ R) (c : R) (l : List (Fin n → ℤ))
    (h : ∀ x ∈ l, c ≤ f x) :
    (l.length : R) * c ≤ f l.sum := by
  induction l with
  | nil => simp
  | cons x s ih =>
    calc
      ((x :: s).length : R) * c = c + (s.length : R) * c := by
        simp [add_mul, add_comm]
      _ ≤ f x + f s.sum :=
        add_le_add (h x List.mem_cons_self)
          (ih fun y hy => h y (List.mem_cons_of_mem x hy))
      _ = f (x :: s).sum := by rw [List.sum_cons, map_add]

lemma unit_iff (a : Fin m → Fin n → ℝ) (ℓ : Fin n → ℝ)
    (hℓ : ∀ z ∈ H a, z ≠ 0 → 0 < realDot ℓ z) (z : Fin n → ℤ) :
    (z ∈ H a ∧ -z ∈ H a) ↔ z = 0 := by
  constructor
  · rintro ⟨hz, hm⟩
    by_contra hn
    have hp := hℓ z hz hn
    have hneg := hℓ (-z) hm (neg_ne_zero.mpr hn)
    rw [map_neg] at hneg
    linarith only [hp, hneg]
  · rintro rfl
    simp [H]

-- Atoms with positive-row set s have row mass at least the least positive row of one reference atom.
lemma gap_on_pattern (a : Fin m → Fin n → ℝ)
    (hred : ∀ z ∈ H a, -z ∈ H a → z = 0) (s : Finset (Fin m)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x, IsAtom a x → posRows a x = s → c ≤ rowMass a x := by
  classical
  by_cases hex : ∃ b, IsAtom a b ∧ posRows a b = s
  swap
  · exact ⟨1, one_pos, fun x hx hxs => (hex ⟨x, hx, hxs⟩).elim⟩
  obtain ⟨b, hb, hbs⟩ := hex
  have hbH := (mem_H_iff a b).1 hb.1
  have hsne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hb.2.1
    apply hred b hb.1
    rw [mem_H_iff]
    intro i
    have hi : i ∉ posRows a b := by simp [hbs]
    rw [mem_posRows] at hi
    rw [map_neg]
    linarith [not_lt.mp hi]
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s (fun i => realDot (a i) b) hsne
  refine ⟨realDot (a i₀) b, ?_, ?_⟩
  · have h : i₀ ∈ posRows a b := by rw [hbs]; exact hi₀
    exact (mem_posRows a b i₀).1 h
  intro x hx hxs
  have hxH := (mem_H_iff a x).1 hx.1
  by_contra hlt
  rw [not_le] at hlt
  have hxrow : ∀ i, realDot (a i) x ≤ rowMass a x := by
    intro i
    have hm : rowMass a x = ∑ k, realDot (a k) x := rfl
    rw [hm]
    exact Finset.single_le_sum (f := fun k => realDot (a k) x)
      (fun k _ => hxH k) (Finset.mem_univ i)
  have hbx : b - x ∈ H a := by
    rw [mem_H_iff]
    intro i
    rw [map_sub, sub_nonneg]
    by_cases hi : i ∈ s
    · have h1 : realDot (a i₀) b ≤ realDot (a i) b := hmin i hi
      linarith [hxrow i]
    · have hnx : ¬ 0 < realDot (a i) x := by
        rw [← mem_posRows, hxs]
        exact hi
      linarith [not_lt.mp hnx, hbH i]
  have hbx0 : b - x ≠ 0 := by
    intro h0
    have h1 : realDot (a i₀) (b - x) = 0 := by rw [h0, map_zero]
    rw [map_sub] at h1
    linarith [hxrow i₀]
  rcases hb.2.2 x hx.1 (b - x) hbx (by abel) with h | h
  · exact hx.2.1 h
  · exact hbx0 h

end MO428578

theorem OMA.solution : type_of% @OMA.S_mo_428578.main := by
  classical
  intro m n a _hn hpos hat
  obtain ⟨ℓ, hℓ⟩ := hpos
  have hred : ∀ z ∈ H a, -z ∈ H a → z = 0 := by
    intro z hz hm
    exact (MO428578.unit_iff a ℓ hℓ z).1 ⟨hz, hm⟩
  choose d hd hb using MO428578.gap_on_pattern a hred
  obtain ⟨s, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Finset (Fin m))) d
      ⟨∅, Finset.mem_univ _⟩
  refine ⟨hat, ?_⟩
  intro z hz
  obtain ⟨N, hN⟩ := exists_nat_ge (MO428578.rowMass a z / d s)
  refine ⟨N, ?_⟩
  intro l hl hs
  have h := MO428578.length_mul_le (MO428578.rowMass a) (d s) l (by
    intro x hx
    let t := MO428578.posRows a x
    exact (hmin t (Finset.mem_univ _)).trans (hb t x (hl x hx) rfl))
  rw [hs] at h
  have hlen : (l.length : ℝ) ≤ (N : ℝ) :=
    ((le_div_iff₀ (hd s)).2 h).trans hN
  exact_mod_cast hlen

end
