import Mathlib.Computability.DFA
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# M3.2c.3: binary words and carry automata for linear equations

These automata appear only in the proof of the small-counterexample bound (docs/M3.2c-plan.md
§§2.2–2.3); nothing here is executed, so no `Primcodable` instances are needed.

* `Bits ι`, `wordValue`: LSB-first words over a type `ι` of tracks and their values. Every length-`t` word
  has values `< 2 ^ t` (`wordValue_lt`), and every tuple below `2 ^ t` has a length-`t` encoding
  (`exists_word_of_lt`).
* `equationDFA a k H`: a DFA with `2H + 2` states (`card_carryState`). When `|k| ≤ H` and
  `Σ |a j| ≤ H`, it accepts exactly the words with `k + Σ a_j · val_j = 0` (`equationDFA_correct`).
* `piDFA`: the product of finitely many DFAs. It accepts the intersection of their languages,
  and its states number the product of theirs.
-/

namespace BvasReach

namespace Auto

open scoped BigOperators

/-! ## Binary words -/

/-- One column: one bit per track. -/
abbrev Bits (ι : Type*) := ι → Bool

/-- The value on each track of an LSB-first word. -/
def wordValue {ι : Type*} : List (Bits ι) → ι → ℕ
  | [] => fun _ => 0
  | c :: u => fun i => (c i).toNat + 2 * wordValue u i

@[simp] theorem wordValue_nil {ι : Type*} (i : ι) : wordValue ([] : List (Bits ι)) i = 0 := rfl

@[simp] theorem wordValue_cons {ι : Type*} (c : Bits ι) (u : List (Bits ι)) (i : ι) :
    wordValue (c :: u) i = (c i).toNat + 2 * wordValue u i := rfl

theorem wordValue_lt {ι : Type*} (u : List (Bits ι)) (i : ι) : wordValue u i < 2 ^ u.length := by
  induction u with
  | nil => simp
  | cons c u ih =>
      have hc := Bool.toNat_le (c i)
      rw [wordValue_cons, List.length_cons, pow_succ]
      omega

/-- The low bit of `x`. -/
def lowBit (x : ℕ) : Bool := decide (x % 2 = 1)

theorem lowBit_toNat (x : ℕ) : (lowBit x).toNat = x % 2 := by
  unfold lowBit
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem exists_word_of_lt {ι : Type*} (t : ℕ) (x : ι → ℕ) (hx : ∀ i, x i < 2 ^ t) :
    ∃ u : List (Bits ι), u.length = t ∧ wordValue u = x := by
  induction t generalizing x with
  | zero =>
      refine ⟨[], rfl, funext fun i => ?_⟩
      have := hx i
      simp at this
      simp [this]
  | succ t ih =>
      obtain ⟨u, hlen, hu⟩ := ih (fun i => x i / 2) fun i => by
        have := hx i
        rw [pow_succ] at this
        omega
      refine ⟨(fun i => lowBit (x i)) :: u, by simp [hlen], funext fun i => ?_⟩
      rw [wordValue_cons, lowBit_toNat, hu]
      dsimp only
      omega

theorem exists_word {ι : Type*} [Fintype ι] (x : ι → ℕ) : ∃ u : List (Bits ι), wordValue u = x := by
  obtain ⟨u, -, hu⟩ := exists_word_of_lt (∑ i, x i) x fun i =>
    lt_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide)
        (Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  exact ⟨u, hu⟩

/-- Selecting or reindexing tracks commutes with decoding. -/
theorem wordValue_map_comp {κ ι : Type*} (f : κ → ι) (u : List (Bits ι)) :
    wordValue (u.map fun c => c ∘ f) = fun i => wordValue u (f i) := by
  induction u with
  | nil => rfl
  | cons c u ih =>
      funext i
      simp only [List.map_cons, wordValue_cons, ih, Function.comp]

/-! ## Carry automata -/

/-- Carries `-H, …, H` (as `some q`, meaning `q - H`), plus a rejecting sink `none`. -/
abbrev CarryState (H : ℕ) := Option (Fin (2 * H + 1))

theorem card_carryState (H : ℕ) : Fintype.card (CarryState H) = 2 * H + 2 := by
  simp [CarryState, Fintype.card_option, Fintype.card_fin]

/-- The integer carry represented by a state index. -/
def carryVal (H : ℕ) (q : Fin (2 * H + 1)) : ℤ := (q : ℤ) - H

/-- The state for carry `z`, or the sink if `z` is out of range. -/
def carryOf (H : ℕ) (z : ℤ) : CarryState H :=
  if h : -(H : ℤ) ≤ z ∧ z ≤ H then some ⟨(z + H).toNat, by omega⟩ else none

theorem carryOf_of_le {H : ℕ} {z : ℤ} (hz : |z| ≤ H) :
    ∃ q, carryOf H z = some q ∧ carryVal H q = z := by
  have h := abs_le.1 hz
  refine ⟨⟨(z + H).toNat, by omega⟩, ?_, ?_⟩
  · unfold carryOf
    rw [dif_pos ⟨h.1, h.2⟩]
  · unfold carryVal
    simp only
    omega

theorem carryOf_inj {H : ℕ} {z z' : ℤ} (hz : |z| ≤ H) (hz' : |z'| ≤ H) :
    carryOf H z = carryOf H z' ↔ z = z' := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨q, hq, rfl⟩ := carryOf_of_le hz
  obtain ⟨q', hq', rfl⟩ := carryOf_of_le hz'
  rw [hq, hq'] at h
  cases h
  rfl

/-- The column sum `Σ a_j ε_j`. -/
def colSum {ι : Type*} [Fintype ι] (a : ι → ℤ) (c : Bits ι) : ℤ :=
  ∑ j, a j * ((c j).toNat : ℤ)

theorem abs_colSum_le {ι : Type*} [Fintype ι] (a : ι → ℤ) (c : Bits ι) : |colSum a c| ≤ ∑ j, |a j| := by
  unfold colSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  cases c j <;> simp

/-- Read a column: add `Σ a_j ε_j` to the carry; reject if odd, otherwise halve. -/
def carryStep {ι : Type*} [Fintype ι] (a : ι → ℤ) (H : ℕ) : CarryState H → Bits ι → CarryState H
  | none, _ => none
  | some q, c =>
      if (carryVal H q + colSum a c) % 2 = 0 then carryOf H ((carryVal H q + colSum a c) / 2)
      else none

/-- The automaton for `k + Σ a_j x_j = 0` over LSB-first words. -/
def equationDFA {ι : Type*} [Fintype ι] (a : ι → ℤ) (k : ℤ) (H : ℕ) : DFA (Bits ι) (CarryState H) where
  step := carryStep a H
  start := carryOf H k
  accept := {carryOf H 0}

theorem evalFrom_none {ι : Type*} [Fintype ι] (a : ι → ℤ) (k : ℤ) (H : ℕ) (u : List (Bits ι)) :
    (equationDFA a k H).evalFrom none u = none := by
  induction u with
  | nil => rfl
  | cons c u ih => exact ih

theorem none_not_accept {ι : Type*} [Fintype ι] (a : ι → ℤ) (k : ℤ) (H : ℕ) :
    (none : CarryState H) ∉ (equationDFA a k H).accept := by
  intro h
  change (none : CarryState H) = carryOf H 0 at h
  obtain ⟨q, hq, -⟩ := carryOf_of_le (H := H) (z := 0) (by simp)
  rw [hq] at h
  cases h

theorem sum_wordValue_cons {ι : Type*} [Fintype ι] (a : ι → ℤ) (c : Bits ι) (u : List (Bits ι)) :
    ∑ j, a j * (wordValue (c :: u) j : ℤ) = colSum a c + 2 * ∑ j, a j * (wordValue u j : ℤ) := by
  simp only [wordValue_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add, colSum,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_left_comm _ _ _

/-- Correctness from any in-range carry. -/
theorem evalFrom_carryOf {ι : Type*} [Fintype ι] (a : ι → ℤ) (k : ℤ) (H : ℕ) (ha : ∑ j, |a j| ≤ H)
    (u : List (Bits ι)) (v : ℤ) (hv : |v| ≤ H) :
    (equationDFA a k H).evalFrom (carryOf H v) u ∈ (equationDFA a k H).accept ↔
      v + ∑ j, a j * (wordValue u j : ℤ) = 0 := by
  induction u generalizing v with
  | nil =>
      simp only [DFA.evalFrom_nil, wordValue_nil, Nat.cast_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      change carryOf H v = carryOf H 0 ↔ v = 0
      exact carryOf_inj hv (by simp)
  | cons c u ih =>
      obtain ⟨q, hq, hqv⟩ := carryOf_of_le hv
      have hstep : (equationDFA a k H).evalFrom (carryOf H v) (c :: u) =
          (equationDFA a k H).evalFrom (carryStep a H (carryOf H v) c) u := rfl
      rw [hstep, sum_wordValue_cons, hq]
      simp only [carryStep, hqv]
      have hcs := abs_le.1 ((abs_colSum_le a c).trans ha)
      have hvb := abs_le.1 hv
      split_ifs with hz
      · have hz2 : |(v + colSum a c) / 2| ≤ H := by
          apply abs_le.2
          constructor <;> omega
        rw [ih _ hz2]
        omega
      · rw [evalFrom_none]
        simp only [none_not_accept, false_iff]
        omega

theorem equationDFA_correct {ι : Type*} [Fintype ι] (a : ι → ℤ) (k : ℤ) (H : ℕ) (hk : |k| ≤ H)
    (ha : ∑ j, |a j| ≤ H) (u : List (Bits ι)) :
    u ∈ (equationDFA a k H).accepts ↔ k + ∑ j, a j * (wordValue u j : ℤ) = 0 := by
  rw [DFA.mem_accepts]
  exact evalFrom_carryOf a k H ha u k hk

/-! ## Finite products of automata -/

section Pi

variable {α : Type*} {ι : Type*} {σ : ι → Type*}

/-- Run finitely many DFAs in parallel; accept when all accept. -/
def piDFA (M : ∀ i, DFA α (σ i)) : DFA α (∀ i, σ i) where
  step s c := fun i => (M i).step (s i) c
  start := fun i => (M i).start
  accept := {s | ∀ i, s i ∈ (M i).accept}

theorem piDFA_evalFrom (M : ∀ i, DFA α (σ i)) (s : ∀ i, σ i) (u : List α) :
    (piDFA M).evalFrom s u = fun i => (M i).evalFrom (s i) u := by
  induction u generalizing s with
  | nil => rfl
  | cons c u ih => exact ih _

theorem mem_accepts_piDFA (M : ∀ i, DFA α (σ i)) (u : List α) :
    u ∈ (piDFA M).accepts ↔ ∀ i, u ∈ (M i).accepts := by
  simp only [DFA.mem_accepts]
  change (piDFA M).evalFrom (piDFA M).start u ∈ {s | ∀ i, s i ∈ (M i).accept} ↔ _
  rw [piDFA_evalFrom]
  rfl

theorem card_piDFA_states [Fintype ι] [DecidableEq ι] [∀ i, Fintype (σ i)] :
    Fintype.card (∀ i, σ i) = ∏ i, Fintype.card (σ i) :=
  Fintype.card_pi

end Pi

end Auto

end BvasReach
