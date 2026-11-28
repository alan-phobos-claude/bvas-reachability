import BvasReach.Ops.Membership
import Mathlib.Data.Fintype.Powerset

/-!
# M3.2c.5a: the counterexample automaton and the small-counterexample bound, in coordinates

For a left linear set `l` (shift `r`) and a right code `b`, the counterexample DFA `badDFA d r l b`
reads coefficient tracks `λ` and vector tracks `w`, and accepts exactly when

* `w = c + P λ + r` (the source automaton), and
* for every right linear set `b_j`, the visible word is *not* accepted by `memberNFA d b_j`
  (complements of the determinised membership automata, run in parallel).

It has `stateBound d r l * 2 ^ rhsStateBound d b` states (`card_badState`). A nonempty DFA
language contains a word shorter than the number of states (`exists_short_word`, from Mathlib's
pumping lemma). So every counterexample can be replaced by one whose values are all
`< bound d r l b` (`small_bad`).
-/

namespace BvasReach

namespace Auto

open scoped BigOperators
open Search

section Generic

variable {α β σ σ₁ σ₂ : Type*}

/-- Two DFAs in parallel; accept when both accept. -/
def prodDFA (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) : DFA α (σ₁ × σ₂) where
  step s a := (M₁.step s.1 a, M₂.step s.2 a)
  start := (M₁.start, M₂.start)
  accept := {s | s.1 ∈ M₁.accept ∧ s.2 ∈ M₂.accept}

theorem prodDFA_evalFrom (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) (s : σ₁ × σ₂) (u : List α) :
    (prodDFA M₁ M₂).evalFrom s u = (M₁.evalFrom s.1 u, M₂.evalFrom s.2 u) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih _

theorem mem_accepts_prodDFA (M₁ : DFA α σ₁) (M₂ : DFA α σ₂) (u : List α) :
    u ∈ (prodDFA M₁ M₂).accepts ↔ u ∈ M₁.accepts ∧ u ∈ M₂.accepts := by
  simp only [DFA.mem_accepts]
  change (prodDFA M₁ M₂).evalFrom (M₁.start, M₂.start) u ∈ {s | s.1 ∈ M₁.accept ∧ s.2 ∈ M₂.accept} ↔ _
  rw [prodDFA_evalFrom]
  rfl

/-- Read each letter through `f`. -/
def comapDFA (f : β → α) (M : DFA α σ) : DFA β σ where
  step s b := M.step s (f b)
  start := M.start
  accept := M.accept

theorem comapDFA_evalFrom (f : β → α) (M : DFA α σ) (s : σ) (u : List β) :
    (comapDFA f M).evalFrom s u = M.evalFrom s (u.map f) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => exact ih _

theorem mem_accepts_comapDFA (f : β → α) (M : DFA α σ) (u : List β) :
    u ∈ (comapDFA f M).accepts ↔ u.map f ∈ M.accepts := by
  simp only [DFA.mem_accepts]
  change (comapDFA f M).evalFrom M.start u ∈ M.accept ↔ _
  rw [comapDFA_evalFrom]
  rfl

/-- Swap accepting and rejecting states. -/
def complDFA (M : DFA α σ) : DFA α σ where
  step := M.step
  start := M.start
  accept := M.acceptᶜ

theorem mem_accepts_complDFA (M : DFA α σ) (u : List α) :
    u ∈ (complDFA M).accepts ↔ u ∉ M.accepts := by
  simp only [DFA.mem_accepts]
  rfl

/-- **Short words.** A DFA that accepts something accepts a word shorter than its state count. -/
theorem exists_short_word [Fintype σ] (M : DFA α σ) (u : List α) (hu : u ∈ M.accepts) :
    ∃ v ∈ M.accepts, v.length < Fintype.card σ := by
  suffices H : ∀ n, ∀ u : List α, u.length = n → u ∈ M.accepts →
      ∃ v ∈ M.accepts, v.length < Fintype.card σ from H _ u rfl hu
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro u hn hu
      by_cases hlt : u.length < Fintype.card σ
      · exact ⟨u, hu, hlt⟩
      · obtain ⟨a, b, c, rfl, -, hb, hsub⟩ := M.pumping_lemma hu (not_lt.1 hlt)
        have hac : a ++ c ∈ M.accepts := by
          apply hsub
          refine Language.mem_mul.2 ⟨a ++ [], Language.mem_mul.2
            ⟨a, Set.mem_singleton a, [], Language.nil_mem_kstar _, rfl⟩, c, Set.mem_singleton c, ?_⟩
          simp
        have hb' := List.length_pos_iff.2 hb
        have hlen : (a ++ c).length < n := by
          rw [← hn]
          simp only [List.length_append]
          omega
        exact ih _ hlen (a ++ c) rfl hac

end Generic

/-! ## The counterexample automaton -/

/-- States: the source carries, and a determinised membership state for each right linear set. -/
abbrev BadState (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) :=
  SourceState d r l × ∀ j : Fin b.length, Set (SourceState d [] (b.get j))

/-- The counterexample automaton for `l` (shifted by `r`) against `b`. -/
def badDFA (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) :
    DFA (Bits (Fin l.2.length ⊕ Fin d)) (BadState d r l b) :=
  prodDFA (sourceDFA d r l)
    (comapDFA visible (piDFA fun j => complDFA (memberNFA d (b.get j)).toDFA))

theorem mem_accepts_badDFA (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) (u : List (Bits (Fin l.2.length ⊕ Fin d))) :
    u ∈ (badDFA d r l b).accepts ↔
      u ∈ (sourceDFA d r l).accepts ∧
        ∀ j : Fin b.length, ¬ InLin d (b.get j) (fun i => wordValue u (.inr i)) := by
  rw [badDFA, mem_accepts_prodDFA, mem_accepts_comapDFA, mem_accepts_piDFA]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [mem_accepts_complDFA, NFA.toDFA_correct, memberNFA_correct, wordValue_map_visible]

theorem card_badState (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) :
    Fintype.card (BadState d r l b) = stateBound d r l * 2 ^ rhsStateBound d b := by
  rw [Fintype.card_prod, card_sourceState, Fintype.card_pi]
  congr 1
  simp only [Fintype.card_set, card_sourceState]
  rw [Finset.prod_pow_eq_pow_sum, rhsStateBound, sum_fin_get b (fun l => stateBound d [] l)]

/-- **Small counterexamples, in coordinates.** -/
theorem small_bad (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) (x : Fin l.2.length ⊕ Fin d → ℕ)
    (hsrc : ∀ i : Fin d, srcConst r l i + ∑ k, ((l.2.get k).getD i 0 : ℤ) * x (.inl k) =
      x (.inr i))
    (hnot : ∀ j : Fin b.length, ¬ InLin d (b.get j) (fun i => x (.inr i))) :
    ∃ x' : Fin l.2.length ⊕ Fin d → ℕ,
      (∀ i : Fin d, srcConst r l i + ∑ k, ((l.2.get k).getD i 0 : ℤ) * x' (.inl k) =
        x' (.inr i)) ∧
      (∀ j : Fin b.length, ¬ InLin d (b.get j) (fun i => x' (.inr i))) ∧
      ∀ y, x' y < bound d r l b := by
  obtain ⟨u, rfl⟩ := exists_word x
  have hu : u ∈ (badDFA d r l b).accepts :=
    (mem_accepts_badDFA d r l b u).2 ⟨(sourceDFA_correct d r l u).2 hsrc, hnot⟩
  obtain ⟨v, hv, hlen⟩ := exists_short_word _ u hu
  rw [card_badState] at hlen
  obtain ⟨hvs, hvn⟩ := (mem_accepts_badDFA d r l b v).1 hv
  refine ⟨wordValue v, (sourceDFA_correct d r l v).1 hvs, hvn, fun y => ?_⟩
  exact (wordValue_lt v y).trans (Nat.pow_lt_pow_right (by decide) hlen)

end Auto

end BvasReach
