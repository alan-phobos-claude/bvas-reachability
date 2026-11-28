import BvasReach.Ops.SourceAuto
import Mathlib.Computability.NFA

/-!
# M3.2c.4b: membership automata by same-width projection

For a right-hand linear set `l' = (c', Q)`, the source automaton `sourceDFA d [] l'` reads hidden
coefficient tracks `μ` beside the visible tracks `w`. Projecting the hidden tracks away
(`projNFA`) yields an NFA over the visible tracks. Ordinary projection only gives "some hidden word
*of the same length* works", but since the periods are nonnegative, a member whose coordinates are
`< 2 ^ t` has coefficients `< 2 ^ t` (`same_width_pure`). So the projection recognises exactly the
encodings of members (`memberNFA_correct`), with no padding.
-/

namespace BvasReach

namespace Auto

open scoped BigOperators
open Search

/-! ## Words of equal length are determined by their values -/

theorem wordValue_inj {ι : Type*} :
    ∀ {u v : List (Bits ι)}, u.length = v.length → wordValue u = wordValue v → u = v
  | [], [], _, _ => rfl
  | c :: u, c' :: v, hl, h => by
      have hc : c = c' := funext fun i => by
        have := congrFun h i
        simp only [wordValue_cons] at this
        cases hci : c i <;> cases hc'i : c' i <;> simp [hci, hc'i] at this ⊢ <;> omega
      subst hc
      have hu : wordValue u = wordValue v := funext fun i => by
        have := congrFun h i
        simp only [wordValue_cons] at this
        omega
      rw [wordValue_inj (by simpa using hl) hu]

/-! ## Projection of a DFA to an NFA -/

section Proj

variable {γ α σ : Type*}

/-- Forget part of each letter: a transition on `a` is any transition on a letter `g` with
`π g = a`. -/
def projNFA (M : DFA γ σ) (π : γ → α) : NFA α σ where
  step s a := {s' | ∃ g, π g = a ∧ M.step s g = s'}
  start := {M.start}
  accept := M.accept

theorem projNFA_evalFrom (M : DFA γ σ) (π : γ → α) (S : Set σ) (u : List α) (s' : σ) :
    s' ∈ (projNFA M π).evalFrom S u ↔
      ∃ s ∈ S, ∃ v : List γ, v.map π = u ∧ M.evalFrom s v = s' := by
  induction u generalizing S with
  | nil =>
      constructor
      · intro h
        exact ⟨s', h, [], rfl, rfl⟩
      · rintro ⟨s, hs, v, hv, rfl⟩
        rw [List.map_eq_nil_iff] at hv
        subst hv
        exact hs
  | cons a u ih =>
      change s' ∈ (projNFA M π).evalFrom ((projNFA M π).stepSet S a) u ↔ _
      rw [ih]
      constructor
      · rintro ⟨t, ht, v, rfl, hv⟩
        obtain ⟨s, hs, g, hg, rfl⟩ := (NFA.mem_stepSet).1 ht
        exact ⟨s, hs, g :: v, by simp [hg], hv⟩
      · rintro ⟨s, hs, v, hv, rfl⟩
        cases v with
        | nil => simp at hv
        | cons g v =>
            simp only [List.map_cons, List.cons.injEq] at hv
            exact ⟨M.step s g, (NFA.mem_stepSet).2 ⟨s, hs, g, hv.1, rfl⟩, v, hv.2, rfl⟩

theorem mem_accepts_projNFA (M : DFA γ σ) (π : γ → α) (u : List α) :
    u ∈ (projNFA M π).accepts ↔ ∃ v : List γ, v.map π = u ∧ v ∈ M.accepts := by
  change (∃ S ∈ (projNFA M π).accept, S ∈ (projNFA M π).evalFrom {M.start} u) ↔ _
  constructor
  · rintro ⟨s', hs', hev⟩
    obtain ⟨s, hs, v, hv, rfl⟩ := (projNFA_evalFrom M π _ u s').1 hev
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact ⟨v, hv, (DFA.mem_accepts M).2 hs'⟩
  · rintro ⟨v, hv, hacc⟩
    exact ⟨_, (DFA.mem_accepts M).1 hacc,
      (projNFA_evalFrom M π _ u _).2 ⟨M.start, rfl, v, hv, rfl⟩⟩

end Proj

/-! ## Same-width coefficients, in coordinates -/

theorem same_width_pure {d m : ℕ} (c : Fin d → ℕ) (Q : Fin m → Fin d → ℕ) (μ : Fin m → ℕ)
    (w : Fin d → ℕ) (t : ℕ) (h : ∀ i, (c i : ℤ) + ∑ k, (Q k i : ℤ) * μ k = w i)
    (hw : ∀ i, w i < 2 ^ t) :
    ∃ μ' : Fin m → ℕ, (∀ i, (c i : ℤ) + ∑ k, (Q k i : ℤ) * μ' k = w i) ∧ ∀ k, μ' k < 2 ^ t := by
  classical
  refine ⟨fun k => if ∀ i, Q k i = 0 then 0 else μ k, fun i => ?_, fun k => ?_⟩
  · rw [← h i]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    split_ifs with hk
    · simp [hk i]
    · rfl
  · dsimp only
    split_ifs with hk
    · exact Nat.two_pow_pos t
    · push_neg at hk
      obtain ⟨i, hi⟩ := hk
      have hle : (Q k i : ℤ) * μ k ≤ ∑ k', (Q k' i : ℤ) * μ k' :=
        Finset.single_le_sum (f := fun k' => (Q k' i : ℤ) * μ k')
          (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ k)
      have hQ : (1 : ℤ) ≤ Q k i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
      have hμ : (μ k : ℤ) ≤ (Q k i : ℤ) * μ k := le_mul_of_one_le_left (Nat.cast_nonneg _) hQ
      have hwi : (w i : ℤ) < ((2 ^ t : ℕ) : ℤ) := Nat.cast_lt.2 (hw i)
      have hc : (0 : ℤ) ≤ c i := Nat.cast_nonneg _
      have hfin : (μ k : ℤ) < ((2 ^ t : ℕ) : ℤ) := by linarith [h i]
      exact_mod_cast hfin

/-! ## Membership automata -/

/-- `w` lies in the linear set `l = (c, Q)`, in coordinates. -/
def InLin (d : ℕ) (l : List ℕ × List (List ℕ)) (w : Fin d → ℕ) : Prop :=
  ∃ μ : Fin l.2.length → ℕ,
    ∀ i : Fin d, (l.1.getD i 0 : ℤ) + ∑ k, ((l.2.get k).getD i 0 : ℤ) * μ k = w i

/-- Keep the visible tracks. -/
def visible {m d : ℕ} (g : Bits (Fin m ⊕ Fin d)) : Bits (Fin d) := g ∘ Sum.inr

theorem wordValue_map_visible {m d : ℕ} (v : List (Bits (Fin m ⊕ Fin d))) :
    wordValue (v.map visible) = fun i => wordValue v (.inr i) :=
  wordValue_map_comp Sum.inr v

/-- The NFA for the linear set `l`, over the visible tracks. -/
def memberNFA (d : ℕ) (l : List ℕ × List (List ℕ)) :
    NFA (Bits (Fin d)) (SourceState d [] l) :=
  projNFA (sourceDFA d [] l) visible

theorem sourceDFA_nil_correct (d : ℕ) (l : List ℕ × List (List ℕ))
    (v : List (Bits (Fin l.2.length ⊕ Fin d))) :
    v ∈ (sourceDFA d [] l).accepts ↔
      ∀ i : Fin d, (l.1.getD i 0 : ℤ) + ∑ k, ((l.2.get k).getD i 0 : ℤ) * wordValue v (.inl k) =
        wordValue v (.inr i) := by
  rw [sourceDFA_correct]
  simp only [srcConst, List.getD_nil, add_zero]

theorem memberNFA_correct (d : ℕ) (l : List ℕ × List (List ℕ)) (u : List (Bits (Fin d))) :
    u ∈ (memberNFA d l).accepts ↔ InLin d l (wordValue u) := by
  rw [memberNFA, mem_accepts_projNFA]
  constructor
  · rintro ⟨v, rfl, hv⟩
    rw [sourceDFA_nil_correct] at hv
    refine ⟨fun k => wordValue v (.inl k), fun i => ?_⟩
    rw [hv i, wordValue_map_visible]
  · rintro ⟨μ, hμ⟩
    obtain ⟨μ', hμ', hlt⟩ := same_width_pure (fun i : Fin d => l.1.getD i 0)
      (fun k i => (l.2.get k).getD i 0) μ (wordValue u) u.length hμ (wordValue_lt u)
    obtain ⟨v, hlen, hv⟩ := exists_word_of_lt u.length (Sum.elim μ' (wordValue u)) fun x => by
      cases x with
      | inl k => exact hlt k
      | inr i => exact wordValue_lt u i
    have hmap : v.map visible = u := by
      refine wordValue_inj (by simp [hlen]) ?_
      rw [wordValue_map_visible, hv]
      rfl
    refine ⟨v, hmap, (sourceDFA_nil_correct d l v).2 fun i => ?_⟩
    rw [hv]
    exact hμ' i

end Auto

end BvasReach
