import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kruskal's theorem for ordered trees of arity at most two

Root matches preserve arity and the order of children. An embedding may also
descend into any one child of its target.

The WQO theorem uses a size-minimal bad sequence. Its immediate subtrees are
well-quasi-ordered: otherwise, a suitable subsequence of a bad sequence of
children could replace a suffix of the minimal bad sequence.

After extracting a subsequence of constant arity, finite products of the
label relation and the child relation give a contradiction.

The WQO theorem does not require the label relation to be transitive.
Reflexivity and transitivity of embeddings are proved separately under the
corresponding hypotheses.
-/

namespace BvasReach.M4

universe u v

/-- Finite rooted, ordered trees with zero, one, or two children. -/
inductive BTree (α : Type u) : Type u
  | leaf (a : α)
  | node1 (a : α) (t : BTree α)
  | node2 (a : α) (t₁ t₂ : BTree α)

namespace BTree

variable {α : Type u} {r : α → α → Prop}

/--
Ordered homeomorphic embedding with arity-preserving root matches.

The last three constructors allow the source to embed into a child of the
target. They impose no comparison with the label of the skipped root.
-/
inductive Emb (r : α → α → Prop) : BTree α → BTree α → Prop
  | leaf {a b : α} :
      r a b → Emb r (.leaf a) (.leaf b)
  | unary {a b : α} {s t : BTree α} :
      r a b → Emb r s t → Emb r (.node1 a s) (.node1 b t)
  | binary {a b : α} {s₁ s₂ t₁ t₂ : BTree α} :
      r a b → Emb r s₁ t₁ → Emb r s₂ t₂ →
      Emb r (.node2 a s₁ s₂) (.node2 b t₁ t₂)
  | intoUnary {a : α} {s t : BTree α} :
      Emb r s t → Emb r s (.node1 a t)
  | intoLeft {a : α} {s t₁ t₂ : BTree α} :
      Emb r s t₁ → Emb r s (.node2 a t₁ t₂)
  | intoRight {a : α} {s t₁ t₂ : BTree α} :
      Emb r s t₂ → Emb r s (.node2 a t₁ t₂)

/-- Number of nodes, including leaves. -/
def size : BTree α → ℕ
  | .leaf _ => 1
  | .node1 _ t => size t + 1
  | .node2 _ t₁ t₂ => size t₁ + size t₂ + 1

/-- Root arity, regarded as an element of a finite type. -/
def arity : BTree α → Fin 3
  | .leaf _ => 0
  | .node1 _ _ => 1
  | .node2 _ _ _ => 2

/-- The first tree occurs as an immediate child of the second. -/
inductive Child : BTree α → BTree α → Prop
  | unary {a : α} {t : BTree α} :
      Child t (.node1 a t)
  | left {a : α} {t₁ t₂ : BTree α} :
      Child t₁ (.node2 a t₁ t₂)
  | right {a : α} {t₁ t₂ : BTree α} :
      Child t₂ (.node2 a t₁ t₂)

theorem size_pos (t : BTree α) : 0 < size t := by
  cases t <;> simp only [size] <;> linarith

theorem Child.size_lt {s t : BTree α} (h : Child s t) :
    size s < size t := by
  cases h <;> simp only [size] <;> linarith

theorem emb_refl (hr : Reflexive r) : Reflexive (Emb r) := by
  intro t
  induction t with
  | leaf a =>
      exact Emb.leaf (hr a)
  | node1 a t ih =>
      exact Emb.unary (hr a) ih
  | node2 a t₁ t₂ ih₁ ih₂ =>
      exact Emb.binary (hr a) ih₁ ih₂

theorem emb_trans (hr : Transitive r) : Transitive (Emb r) := by
  intro s t u hst htu
  induction htu generalizing s with
  | leaf hbc =>
      cases hst with
      | leaf hab =>
          exact Emb.leaf (hr hab hbc)
  | unary hbc htu ih =>
      cases hst with
      | unary hab hst =>
          exact Emb.unary (hr hab hbc) (ih hst)
      | intoUnary hst =>
          exact Emb.intoUnary (ih hst)
  | binary hbc hleft hright ihleft ihright =>
      cases hst with
      | binary hab hsleft hsright =>
          exact Emb.binary (hr hab hbc) (ihleft hsleft) (ihright hsright)
      | intoLeft hst =>
          exact Emb.intoLeft (ihleft hst)
      | intoRight hst =>
          exact Emb.intoRight (ihright hst)
  | intoUnary htu ih =>
      exact Emb.intoUnary (ih hst)
  | intoLeft htu ih =>
      exact Emb.intoLeft (ih hst)
  | intoRight htu ih =>
      exact Emb.intoRight (ih hst)

/-- An embedding into an immediate child lifts to its parent. -/
theorem emb_child {s t u : BTree α}
    (h : Emb r s t) (hc : Child t u) : Emb r s u := by
  cases hc with
  | unary => exact Emb.intoUnary h
  | left => exact Emb.intoLeft h
  | right => exact Emb.intoRight h

theorem emb_child1 {a : α} {s t : BTree α}
    (h : Emb r s t) : Emb r s (.node1 a t) :=
  Emb.intoUnary h

theorem emb_child2_left {a : α} {s t₁ t₂ : BTree α}
    (h : Emb r s t₁) : Emb r s (.node2 a t₁ t₂) :=
  Emb.intoLeft h

theorem emb_child2_right {a : α} {s t₁ t₂ : BTree α}
    (h : Emb r s t₂) : Emb r s (.node2 a t₁ t₂) :=
  Emb.intoRight h

theorem child_emb (hr : Reflexive r) {s t : BTree α}
    (h : Child s t) : Emb r s t :=
  emb_child (emb_refl hr s) h

private theorem exists_leaf_of_arity {t : BTree α}
    (h : arity t = 0) : ∃ a, t = .leaf a := by
  cases t with
  | leaf a => exact ⟨a, rfl⟩
  | node1 a t => simp [arity] at h
  | node2 a t₁ t₂ => simp [arity] at h

private theorem exists_node1_of_arity {t : BTree α}
    (h : arity t = 1) : ∃ a s, t = .node1 a s := by
  cases t with
  | leaf a => simp [arity] at h
  | node1 a s => exact ⟨a, s, rfl⟩
  | node2 a t₁ t₂ => simp [arity] at h

private theorem exists_node2_of_arity {t : BTree α}
    (h : arity t = 2) : ∃ a s₁ s₂, t = .node2 a s₁ s₂ := by
  cases t with
  | leaf a => simp [arity] at h
  | node1 a t => simp [arity] at h
  | node2 a s₁ s₂ => exact ⟨a, s₁, s₂, rfl⟩

/--
The strict-index version of monotone subsequence extraction needs no
preorder hypotheses.
-/
private theorem wqo_strict_subsequence
    {γ : Type*} {q : γ → γ → Prop}
    (hq : WellQuasiOrdered q) (htq : ∀ a b c : γ, q a b → q b c → q a c) (f : ℕ → γ) :
    ∃ g : ℕ ↪o ℕ, ∀ i j, i < j → q (f (g i)) (f (g j)) := by
  haveI : IsTrans γ q := ⟨htq⟩
  obtain ⟨g, hgood | hbad⟩ :=
    exists_increasing_or_nonincreasing_subseq q f
  · exact ⟨g, hgood⟩
  · obtain ⟨i, j, hij, hrel⟩ := hq (fun n => f (g n))
    exact False.elim (hbad i j hij hrel)

/-- A product lemma that also works for relations without transitivity. -/
private theorem wqo_prod
    {γ δ : Type*} {q : γ → γ → Prop} {p : δ → δ → Prop}
    (hq : WellQuasiOrdered q) (htq : ∀ a b c : γ, q a b → q b c → q a c) (hp : WellQuasiOrdered p) :
    WellQuasiOrdered
      (fun x y : γ × δ => q x.1 y.1 ∧ p x.2 y.2) := by
  intro f
  obtain ⟨g, hg⟩ :=
    wqo_strict_subsequence hq htq (fun n => (f n).1)
  obtain ⟨i, j, hij, hpij⟩ := hp (fun n => (f (g n)).2)
  exact ⟨g i, g j, g.strictMono hij, hg i j hij, hpij⟩

/-- All immediate subtrees occurring in a sequence of trees. -/
def immediateSubtrees (f : ℕ → BTree α) : Set (BTree α) :=
  {t | ∃ n, Child t (f n)}

open Set.PartiallyWellOrderedOn

/--
The immediate subtrees of a size-minimal bad sequence are well-quasi-ordered.

For a hypothetical bad sequence of children, select parent indices and take
a subsequence on which those indices are nondecreasing. Splice these children
into the original sequence at the first selected parent index.
-/
private theorem minimal_bad_children_wqo
    (f : ℕ → BTree α)
    (hf : IsBadSeq (Emb r) Set.univ f)
    (hmin : ∀ n, IsMinBadSeq (Emb r) size Set.univ n f) :
    WellQuasiOrdered
      (fun s t : ↥(immediateSubtrees f) => Emb r s.val t.val) := by
  classical
  intro c
  by_contra hpair
  have hbad :
      ∀ i j, i < j → ¬ Emb r (c i).val (c j).val := by
    intro i j hij hemb
    exact hpair ⟨i, j, hij, hemb⟩

  have hparents : ∀ n, ∃ k, Child (c n).val (f k) :=
    fun n => (c n).property
  let p : ℕ → ℕ := fun n => Classical.choose (hparents n)
  have hp : ∀ n, Child (c n).val (f (p n)) :=
    fun n => Classical.choose_spec (hparents n)

  -- CHECK: the imported modules supply the standard Nat WQO instance.
  obtain ⟨g, hg⟩ :=
    (wellQuasiOrdered_le (α := ℕ)).exists_monotone_subseq p

  let k : ℕ := p (g 0)
  let splice : ℕ → BTree α :=
    fun n => if n < k then f n else (c (g (n - k))).val

  have hprefix : ∀ n, n < k → f n = splice n := by
    intro n hn
    simp only [splice, if_pos hn]

  have hsmaller : size (splice k) < size (f k) := by
    simpa only [splice, if_neg (lt_irrefl k), Nat.sub_self, k] using
      (hp (g 0)).size_lt

  apply hmin k splice hprefix hsmaller
  refine ⟨fun n => Set.mem_univ _, ?_⟩
  intro i j hij hemb
  by_cases hj : j < k
  · have hi : i < k := lt_trans hij hj
    apply hf.2 i j hij
    simpa only [splice, if_pos hi, if_pos hj] using hemb
  · by_cases hi : i < k
    · have hparent : k ≤ p (g (j - k)) :=
        hg 0 (j - k) (Nat.zero_le _)
      have hchild :
          Emb r (f i) (c (g (j - k))).val := by
        simpa only [splice, if_pos hi, if_neg hj] using hemb
      exact hf.2 i (p (g (j - k))) (lt_of_lt_of_le hi hparent)
        (emb_child hchild (hp (g (j - k))))
    · have hik : k ≤ i := le_of_not_gt hi
      have hjk : k ≤ j := le_of_not_gt hj
      have hisub : i - k + k = i := Nat.sub_add_cancel hik
      have hjsub : j - k + k = j := Nat.sub_add_cancel hjk
      have hsub : i - k < j - k := by
        linarith
      apply hbad (g (i - k)) (g (j - k)) (g.strictMono hsub)
      simpa only [splice, if_neg hi, if_neg hj] using hemb

/--
If the labels and the immediate subtrees of a sequence are WQO, the
sequence contains an embedded pair.

First restrict to one arity. The remaining comparisons are products of
one label comparison and zero, one, or two child comparisons.
-/
private theorem pair_of_children_wqo
    (hrt : Transitive r)
    (hr : WellQuasiOrdered r)
    (f : ℕ → BTree α)
    (hchildren : WellQuasiOrdered
      (fun s t : ↥(immediateSubtrees f) => Emb r s.val t.val)) :
    ∃ i j, i < j ∧ Emb r (f i) (f j) := by
  classical
  have harity : WellQuasiOrdered (fun i j : Fin 3 => i = j) :=
    Finite.wellQuasiOrdered _

  obtain ⟨g, hg⟩ :=
    wqo_strict_subsequence harity (fun _ _ _ h1 h2 => h1.trans h2) (fun n => arity (f n))
  have hconstant :
      ∀ n, arity (f (g n)) = arity (f (g 0)) := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
        exact (hg 0 (n + 1) (Nat.zero_lt_succ n)).symm

  let C := ↥(immediateSubtrees f)
  let q : C → C → Prop := fun s t => Emb r s.val t.val
  have hC : WellQuasiOrdered q := hchildren

  cases hzero : f (g 0) with
  | leaf a₀ =>
      have hshape : ∀ n, ∃ a, f (g n) = .leaf a := by
        intro n
        apply exists_leaf_of_arity
        simpa only [hzero, arity] using hconstant n

      let a : ℕ → α := fun n => Classical.choose (hshape n)
      have ha : ∀ n, f (g n) = .leaf (a n) :=
        fun n => Classical.choose_spec (hshape n)

      obtain ⟨i, j, hij, hab⟩ := hr a
      refine ⟨g i, g j, g.strictMono hij, ?_⟩
      rw [ha i, ha j]
      exact Emb.leaf hab

  | node1 a₀ t₀ =>
      have hshape :
          ∀ n, ∃ x : α × C,
            f (g n) = .node1 x.1 x.2.val := by
        intro n
        have hn : arity (f (g n)) = 1 := by
          simpa only [hzero, arity] using hconstant n
        obtain ⟨a, t, ht⟩ := exists_node1_of_arity hn
        have htmem : t ∈ immediateSubtrees f := by
          refine ⟨g n, ?_⟩
          rw [ht]
          exact Child.unary
        exact ⟨(a, ⟨t, htmem⟩), ht⟩

      let d : ℕ → α × C := fun n => Classical.choose (hshape n)
      have hd :
          ∀ n, f (g n) = .node1 (d n).1 (d n).2.val :=
        fun n => Classical.choose_spec (hshape n)

      obtain ⟨i, j, hij, hab, hchild⟩ := (wqo_prod hr (fun _ _ _ h1 h2 => hrt h1 h2) hC) d
      refine ⟨g i, g j, g.strictMono hij, ?_⟩
      rw [hd i, hd j]
      exact Emb.unary hab hchild

  | node2 a₀ t₀ u₀ =>
      have hshape :
          ∀ n, ∃ x : α × (C × C),
            f (g n) = .node2 x.1 x.2.1.val x.2.2.val := by
        intro n
        have hn : arity (f (g n)) = 2 := by
          simpa only [hzero, arity] using hconstant n
        obtain ⟨a, t, u, htu⟩ := exists_node2_of_arity hn
        have htmem : t ∈ immediateSubtrees f := by
          refine ⟨g n, ?_⟩
          rw [htu]
          exact Child.left
        have humem : u ∈ immediateSubtrees f := by
          refine ⟨g n, ?_⟩
          rw [htu]
          exact Child.right
        exact ⟨(a, (⟨t, htmem⟩, ⟨u, humem⟩)), htu⟩

      let d : ℕ → α × (C × C) :=
        fun n => Classical.choose (hshape n)
      have hd :
          ∀ n, f (g n) =
            .node2 (d n).1 (d n).2.1.val (d n).2.2.val :=
        fun n => Classical.choose_spec (hshape n)

      obtain ⟨i, j, hij, hab, hleft, hright⟩ :=
        (wqo_prod hr (fun _ _ _ h1 h2 => hrt h1 h2)
          (wqo_prod hC (fun _ _ _ h1 h2 => emb_trans hrt h1 h2) hC)) d
      refine ⟨g i, g j, g.strictMono hij, ?_⟩
      rw [hd i, hd j]
      exact Emb.binary hab hleft hright

/--
Kruskal's theorem for ranked, ordered trees with at most two children.

This uses Mathlib's sequence-based definition of `WellQuasiOrdered`;
the label relation `r` must be transitive (a quasi-order), as in Kruskal's theorem.
-/
theorem wellQuasiOrdered_emb (hrt : Transitive r) (hr : WellQuasiOrdered r) :
    WellQuasiOrdered (Emb r) := by
  classical
  intro seq
  by_contra hpair
  have hbad : IsBadSeq (Emb r) Set.univ seq := by
    refine ⟨fun n => Set.mem_univ _, ?_⟩
    intro i j hij hemb
    exact hpair ⟨i, j, hij, hemb⟩

  obtain ⟨f, hf, hmin⟩ :=
    exists_min_bad_of_exists_bad (Emb r) size Set.univ ⟨seq, hbad⟩
  have hchildren := minimal_bad_children_wqo f hf hmin
  obtain ⟨i, j, hij, hemb⟩ := pair_of_children_wqo hrt hr f hchildren
  exact hf.2 i j hij hemb

/--
Transfer the tree WQO along a map that reflects tree embeddings into the
desired relation. The map need not be injective or surjective.
-/
theorem wellQuasiOrdered_of_tree_map
    {β : Type v} {s : β → β → Prop}
    (hrt : Transitive r)
    (hr : WellQuasiOrdered r)
    (f : β → BTree α)
    (hf : ∀ x y, Emb r (f x) (f y) → s x y) :
    WellQuasiOrdered s := by
  intro seq
  obtain ⟨i, j, hij, hemb⟩ :=
    wellQuasiOrdered_emb hrt hr (fun n => f (seq n))
  exact ⟨i, j, hij, hf (seq i) (seq j) hemb⟩

end BTree

end BvasReach.M4
