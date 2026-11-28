import BvasReach.M4.Runs
import BvasReach.M4.Kruskal

namespace BvasReach.M4

open BranchingVAS

/-!
Run order, its decorated-tree characterization, and occurrence-sensitive
replacement.

This file implements items 1–3 and item 5 of the brief. It also proves the
node-count identity for replacement, which is needed for size-preserving
amalgamation. The full amalgamation theorem is intentionally deferred under
the brief's fallback provision; no amalgamation theorem is assumed here.

`RunEmb` is defined through decorated trees and an explicit outer target
comparison. The theorem `runEmb_iff` proves that this definition is exactly
the matched-subrun definition from Appendix B. In particular, skipped
ancestors need not satisfy intermediate target comparisons.
-/

variable {d : ℕ}

/-! ## Labels -/

abbrev InitialLabel (b : Bvas d) :=
  {x : NVec d // x ∈ Initial b}

abbrev UnaryRule (b : Bvas d) :=
  {r : ZVec d // r ∈ b.unaryRules}

abbrev BinaryRule (b : Bvas d) :=
  {r : ZVec d // r ∈ b.binaryRules}

/-- A parameterized leaf alphabet lets us distinguish unrestricted runs
from initialized runs without changing the internal-node decorations. -/
abbrev RunLabel (b : Bvas d) (L : Type*) :=
  L ⊕
    ((NVec d × UnaryRule b × NVec d) ⊕
      (NVec d × BinaryRule b × NVec d × NVec d))

abbrev RawDecoration (b : Bvas d) :=
  RunLabel b (NVec d)

/-- The arity-zero component is essential: initial leaves carry their
initial configuration as an equality label. -/
abbrev Decoration (b : Bvas d) :=
  RunLabel b (InitialLabel b)

variable {b : Bvas d}

/-- Internal labels compare the root target and every child target.
Rules, arities, and leaf labels must agree. -/
def LabelLE {L : Type*} :
    RunLabel b L → RunLabel b L → Prop
  | .inl a, .inl c => a = c
  | .inr (.inl a), .inr (.inl c) =>
      a.1 ≤ c.1 ∧
        a.2.1 = c.2.1 ∧
        a.2.2 ≤ c.2.2
  | .inr (.inr a), .inr (.inr c) =>
      a.1 ≤ c.1 ∧
        a.2.1 = c.2.1 ∧
        a.2.2.1 ≤ c.2.2.1 ∧
        a.2.2.2 ≤ c.2.2.2
  | _, _ => False

theorem labelLE_refl {L : Type*} :
    Reflexive (LabelLE (b := b) (L := L)) := by
  intro a
  rcases a with a | (a | a) <;> simp [LabelLE]

theorem labelLE_trans {L : Type*} :
    Transitive (LabelLE (b := b) (L := L)) := by
  intro a c e hac hce
  rcases a with a | (a | a) <;>
    rcases c with c | (c | c) <;>
    rcases e with e | (e | e) <;>
    simp only [LabelLE] at hac hce ⊢
  · exact hac.trans hce
  · exact ⟨le_trans hac.1 hce.1,
      hac.2.1.trans hce.2.1,
      le_trans hac.2.2 hce.2.2⟩
  · exact ⟨le_trans hac.1 hce.1,
      hac.2.1.trans hce.2.1,
      le_trans hac.2.2.1 hce.2.2.1,
      le_trans hac.2.2.2 hce.2.2.2⟩

def forgetDecoration : Decoration b → RawDecoration b
  | .inl a => .inl a.val
  | .inr a => .inr a

theorem forgetDecoration_le_iff (a c : Decoration b) :
    LabelLE (forgetDecoration a) (forgetDecoration c) ↔
      LabelLE a c := by
  -- CHECK: `Subtype.ext_iff`.
  rcases a with a | (a | a) <;>
    rcases c with c | (c | c) <;>
    simp [LabelLE, forgetDecoration, Subtype.ext_iff]

/-! ## Relabeling binary trees -/

namespace BTree

variable {A B : Type*}

/-- Relabeling, named separately from any future general tree-map API. -/
def mapLabels (f : A → B) : BTree A → BTree B
  | .leaf a => .leaf (f a)
  | .node1 a t => .node1 (f a) (mapLabels f t)
  | .node2 a t u => .node2 (f a) (mapLabels f t) (mapLabels f u)

theorem emb_mapLabels
    {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B)
    (hf : ∀ a c, r a c → s (f a) (f c))
    {t u : BTree A} (h : Emb r t u) :
    Emb s (mapLabels f t) (mapLabels f u) := by
  induction h with
  | leaf h =>
      exact .leaf (hf _ _ h)
  | unary h _ ih =>
      exact .unary (hf _ _ h) ih
  | binary h _ _ ih₁ ih₂ =>
      exact .binary (hf _ _ h) ih₁ ih₂
  | intoUnary _ ih =>
      exact .intoUnary ih
  | intoLeft _ ih =>
      exact .intoLeft ih
  | intoRight _ ih =>
      exact .intoRight ih

/-- Relabeling reflects embedding whenever it reflects the label relation.
Injectivity of the relabeling function is not separately needed. -/
theorem emb_mapLabels_iff
    {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B)
    (hf : ∀ a c, s (f a) (f c) ↔ r a c)
    (t u : BTree A) :
    Emb s (mapLabels f t) (mapLabels f u) ↔ Emb r t u := by
  constructor
  · induction u generalizing t with
    | leaf c =>
        intro h
        cases t with
        | leaf a =>
            simp only [mapLabels] at h
            cases h with
            | leaf hac =>
                exact .leaf ((hf _ _).mp hac)
        | node1 a t =>
            simp only [mapLabels] at h
            cases h
        | node2 a t₁ t₂ =>
            simp only [mapLabels] at h
            cases h
    | node1 c u ih =>
        intro h
        cases t with
        | leaf a =>
            simp only [mapLabels] at h
            cases h with
            | intoUnary h =>
                exact .intoUnary (ih _ h)
        | node1 a t =>
            simp only [mapLabels] at h
            cases h with
            | unary hac htu =>
                exact .unary ((hf _ _).mp hac) (ih _ htu)
            | intoUnary h =>
                exact .intoUnary (ih _ h)
        | node2 a t₁ t₂ =>
            simp only [mapLabels] at h
            cases h with
            | intoUnary h =>
                exact .intoUnary (ih _ h)
    | node2 c u₁ u₂ ih₁ ih₂ =>
        intro h
        cases t with
        | leaf a =>
            simp only [mapLabels] at h
            cases h with
            | intoLeft h =>
                exact .intoLeft (ih₁ _ h)
            | intoRight h =>
                exact .intoRight (ih₂ _ h)
        | node1 a t =>
            simp only [mapLabels] at h
            cases h with
            | intoLeft h =>
                exact .intoLeft (ih₁ _ h)
            | intoRight h =>
                exact .intoRight (ih₂ _ h)
        | node2 a t₁ t₂ =>
            simp only [mapLabels] at h
            cases h with
            | binary hac h₁ h₂ =>
                exact .binary ((hf _ _).mp hac)
                  (ih₁ _ h₁) (ih₂ _ h₂)
            | intoLeft h =>
                exact .intoLeft (ih₁ _ h)
            | intoRight h =>
                exact .intoRight (ih₂ _ h)
  · intro h
    exact emb_mapLabels f (fun a c hac => (hf a c).mpr hac) h

theorem Emb.size_le
    {r : A → A → Prop} {t u : BTree A}
    (h : Emb r t u) :
    size t ≤ size u := by
  induction h <;> simp_all only [size] <;> omega

end BTree

/-! ## Decorating runs -/

/-- The index, exposed as a function for use in recursive definitions. -/
def Derivation.rootTarget {x : NVec d} (_ : Derivation b x) :
    NVec d :=
  x

def Derivation.tree :
    {x : NVec d} → Derivation b x → BTree (RawDecoration b)
  | _, .leaf c =>
      .leaf (.inl c)
  | w, .unary r hr ρ _ =>
      .node1 (.inr (.inl (w, ⟨r, hr⟩, ρ.rootTarget))) ρ.tree
  | w, .binary r hr ρ₁ ρ₂ _ =>
      .node2
        (.inr (.inr (w, ⟨r, hr⟩, ρ₁.rootTarget, ρ₂.rootTarget)))
        ρ₁.tree ρ₂.tree

def Run.tree (ρ : Run b) : BTree (RawDecoration b) :=
  ρ.2.tree

def Derivation.initializedTree :
    {x : NVec d} → (ρ : Derivation b x) →
      LeavesIn (Initial b) ρ.src → BTree (Decoration b)
  | _, .leaf c, h =>
      .leaf (.inl ⟨c, h c (by simp [Derivation.src])⟩)
  | w, .unary r hr ρ _, h =>
      .node1
        (.inr (.inl (w, ⟨r, hr⟩, ρ.rootTarget)))
        (ρ.initializedTree h)
  | w, .binary r hr ρ₁ ρ₂ _, h =>
      .node2
        (.inr (.inr (w, ⟨r, hr⟩, ρ₁.rootTarget, ρ₂.rootTarget)))
        (ρ₁.initializedTree
          ((leavesIn_append (Initial b) ρ₁.src ρ₂.src).mp h).1)
        (ρ₂.initializedTree
          ((leavesIn_append (Initial b) ρ₁.src ρ₂.src).mp h).2)

def IRun.tree (ρ : IRun b) : BTree (Decoration b) :=
  ρ.val.2.initializedTree ρ.property

theorem Derivation.erase_initializedTree
    {x : NVec d} (ρ : Derivation b x) :
    ∀ h : LeavesIn (Initial b) ρ.src,
      BTree.mapLabels forgetDecoration (ρ.initializedTree h) =
        ρ.tree := by
  induction ρ with
  | leaf c =>
      intro h
      rfl
  | unary r hr ρ hw ih =>
      intro h
      simp only [Derivation.initializedTree, BTree.mapLabels,
        forgetDecoration, Derivation.tree]
      rw [ih h]
  | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro h
      simp only [Derivation.initializedTree, BTree.mapLabels,
        forgetDecoration, Derivation.tree, ih₁, ih₂]

theorem IRun.erase_tree (ρ : IRun b) :
    BTree.mapLabels forgetDecoration (IRun.tree ρ) = ρ.val.tree :=
  ρ.val.2.erase_initializedTree ρ.property

/-! ## Occurrences and subruns -/

/-- A subrun is witnessed by an actual one-hole context. Thus a witness
selects an occurrence even when equal subtrees occur several times. -/
def Subrun (ρ σ : Run b) : Prop :=
  ∃ C : Context b ρ.tgt σ.tgt, C.plug ρ.2 = σ.2

theorem subrun_refl : Reflexive (@Subrun d b) := by
  intro ρ
  exact ⟨.hole, rfl⟩

theorem subrun_trans : Transitive (@Subrun d b) := by
  intro ρ σ τ hρσ hστ
  obtain ⟨C, hC⟩ := hρσ
  obtain ⟨D, hD⟩ := hστ
  refine ⟨D.comp C, ?_⟩
  exact (Context.plug_comp D C ρ.2).trans (by rw [hC]; exact hD)

theorem subrun_unary
    {v w : NVec d} {r : ZVec d}
    {hr : r ∈ b.unaryRules} {ρ : Derivation b v}
    {hw : toZ w = toZ v + r} :
    Subrun ⟨v, ρ⟩ ⟨w, .unary r hr ρ hw⟩ := by
  exact ⟨.unary r hr .hole hw, rfl⟩

theorem subrun_left
    {v₁ v₂ w : NVec d} {r : ZVec d}
    {hr : r ∈ b.binaryRules}
    {ρ₁ : Derivation b v₁} {ρ₂ : Derivation b v₂}
    {hw : toZ w = toZ v₁ + toZ v₂ + r} :
    Subrun ⟨v₁, ρ₁⟩ ⟨w, .binary r hr ρ₁ ρ₂ hw⟩ := by
  exact ⟨.left r hr .hole ρ₂ hw, rfl⟩

theorem subrun_right
    {v₁ v₂ w : NVec d} {r : ZVec d}
    {hr : r ∈ b.binaryRules}
    {ρ₁ : Derivation b v₁} {ρ₂ : Derivation b v₂}
    {hw : toZ w = toZ v₁ + toZ v₂ + r} :
    Subrun ⟨v₂, ρ₂⟩ ⟨w, .binary r hr ρ₁ ρ₂ hw⟩ := by
  exact ⟨.right r hr ρ₁ .hole hw, rfl⟩

theorem Subrun.intoUnary
    {α : Run b} {v w : NVec d} {r : ZVec d}
    {hr : r ∈ b.unaryRules} {ρ : Derivation b v}
    {hw : toZ w = toZ v + r}
    (h : Subrun α ⟨v, ρ⟩) :
    Subrun α ⟨w, .unary r hr ρ hw⟩ :=
  subrun_trans h subrun_unary

theorem Subrun.intoLeft
    {α : Run b} {v₁ v₂ w : NVec d} {r : ZVec d}
    {hr : r ∈ b.binaryRules}
    {ρ₁ : Derivation b v₁} {ρ₂ : Derivation b v₂}
    {hw : toZ w = toZ v₁ + toZ v₂ + r}
    (h : Subrun α ⟨v₁, ρ₁⟩) :
    Subrun α ⟨w, .binary r hr ρ₁ ρ₂ hw⟩ :=
  subrun_trans h subrun_left

theorem Subrun.intoRight
    {α : Run b} {v₁ v₂ w : NVec d} {r : ZVec d}
    {hr : r ∈ b.binaryRules}
    {ρ₁ : Derivation b v₁} {ρ₂ : Derivation b v₂}
    {hw : toZ w = toZ v₁ + toZ v₂ + r}
    (h : Subrun α ⟨v₂, ρ₂⟩) :
    Subrun α ⟨w, .binary r hr ρ₁ ρ₂ hw⟩ :=
  subrun_trans h subrun_right

theorem Context.tree_emb_plug
    {x y : NVec d} (C : Context b x y) (ρ : Derivation b x) :
    BTree.Emb LabelLE ρ.tree (C.plug ρ).tree := by
  induction C with
  | hole =>
      exact BTree.emb_refl labelLE_refl _
  | unary r hr C hw ih =>
      exact .intoUnary ih
  | left r hr C σ hw ih =>
      exact .intoLeft ih
  | right r hr σ C hw ih =>
      exact .intoRight ih

theorem Subrun.tree_emb
    {ρ σ : Run b} (h : Subrun ρ σ) :
    BTree.Emb LabelLE ρ.tree σ.tree := by
  obtain ⟨C, hC⟩ := h
  change BTree.Emb LabelLE ρ.2.tree σ.2.tree
  rw [← hC]
  exact C.tree_emb_plug ρ.2

/-! ## The run order and its exact matched-subrun characterization -/

/-- The outer comparison is separate from the comparisons at matched
nodes. The theorem `runEmb_iff` below gives the Appendix B definition. -/
def RunEmb (ρ σ : Run b) : Prop :=
  ρ.tgt ≤ σ.tgt ∧ BTree.Emb LabelLE ρ.tree σ.tree

def IRunEmb (ρ σ : IRun b) : Prop :=
  RunEmb ρ.val σ.val

theorem RunEmb.tgt_le {ρ σ : Run b} (h : RunEmb ρ σ) :
    ρ.tgt ≤ σ.tgt :=
  h.1

theorem runEmb_refl : Reflexive (@RunEmb d b) := by
  intro ρ
  exact ⟨le_rfl, BTree.emb_refl labelLE_refl _⟩

theorem runEmb_trans : Transitive (@RunEmb d b) := by
  intro ρ σ τ hρσ hστ
  exact ⟨le_trans hρσ.1 hστ.1,
    BTree.emb_trans labelLE_trans hρσ.2 hστ.2⟩

theorem irunEmb_refl : Reflexive (@IRunEmb d b) := by
  intro ρ
  exact runEmb_refl ρ.val

theorem irunEmb_trans : Transitive (@IRunEmb d b) := by
  intro ρ σ τ hρσ hστ
  exact runEmb_trans hρσ hστ

/-- Root matching explicitly preserves arity and action. The target
comparison here concerns the matched subrun, not the whole ambient run. -/
inductive RootMatch (R : Run b → Run b → Prop) :
    Run b → Run b → Prop
  | leaf (c : NVec d) :
      RootMatch R ⟨c, .leaf c⟩ ⟨c, .leaf c⟩
  | unary
      {v w v' w' : NVec d} {r : ZVec d}
      {hr : r ∈ b.unaryRules}
      {ρ : Derivation b v} {σ : Derivation b v'}
      {hw : toZ w = toZ v + r}
      {hw' : toZ w' = toZ v' + r} :
      w ≤ w' →
      R ⟨v, ρ⟩ ⟨v', σ⟩ →
      RootMatch R
        ⟨w, .unary r hr ρ hw⟩
        ⟨w', .unary r hr σ hw'⟩
  | binary
      {v₁ v₂ w v₁' v₂' w' : NVec d} {r : ZVec d}
      {hr : r ∈ b.binaryRules}
      {ρ₁ : Derivation b v₁} {ρ₂ : Derivation b v₂}
      {σ₁ : Derivation b v₁'} {σ₂ : Derivation b v₂'}
      {hw : toZ w = toZ v₁ + toZ v₂ + r}
      {hw' : toZ w' = toZ v₁' + toZ v₂' + r} :
      w ≤ w' →
      R ⟨v₁, ρ₁⟩ ⟨v₁', σ₁⟩ →
      R ⟨v₂, ρ₂⟩ ⟨v₂', σ₂⟩ →
      RootMatch R
        ⟨w, .binary r hr ρ₁ ρ₂ hw⟩
        ⟨w', .binary r hr σ₁ σ₂ hw'⟩

theorem RootMatch.tgt_le
    {R : Run b → Run b → Prop} {ρ σ : Run b}
    (h : RootMatch R ρ σ) :
    ρ.tgt ≤ σ.tgt := by
  cases h with
  | leaf c => exact le_rfl
  | unary ht _ => exact ht
  | binary ht _ _ => exact ht

theorem RootMatch.tree_emb
    {ρ σ : Run b} (h : RootMatch RunEmb ρ σ) :
    BTree.Emb LabelLE ρ.tree σ.tree := by
  cases h with
  | leaf c =>
      exact .leaf rfl
  | unary ht hc =>
      exact .unary ⟨ht, rfl, hc.1⟩ hc.2
  | binary ht h₁ h₂ =>
      exact .binary ⟨ht, rfl, h₁.1, h₂.1⟩ h₁.2 h₂.2

/--
Corrected Fact B.3.

Equal root targets and embedded children alone do not imply embedding:
the root rules may differ. `RootMatch` includes equality of the rule and
arity, and permits the root target to increase.
-/
theorem runEmb_of_rootMatch
    {ρ σ : Run b} (h : RootMatch RunEmb ρ σ) :
    RunEmb ρ σ :=
  ⟨h.tgt_le, h.tree_emb⟩

/-- Extract the matched occurrence. Crucially, this theorem imposes no
comparison with roots skipped while descending through the target. -/
theorem tree_emb_has_rootMatch (σ : Run b) :
    ∀ ρ : Run b, BTree.Emb LabelLE ρ.tree σ.tree →
      ∃ τ : Run b, Subrun τ σ ∧ RootMatch RunEmb ρ τ := by
  rcases σ with ⟨y, q⟩
  induction q with
  | leaf c =>
      intro ρ h
      rcases ρ with ⟨x, p⟩
      cases p with
      | leaf a =>
          simp only [Run.tree, Derivation.tree] at h
          cases h with
          | leaf hac =>
              change x = c at hac
              subst hac
              exact ⟨_, subrun_refl _, .leaf _⟩
      | unary r hr p hw =>
          simp only [Run.tree, Derivation.tree] at h
          cases h
      | binary r hr p₁ p₂ hw =>
          simp only [Run.tree, Derivation.tree] at h
          cases h
  | @unary v w r hr q hw ih =>
      intro ρ h
      rcases ρ with ⟨x, p⟩
      cases p with
      | leaf a =>
          simp only [Run.tree, Derivation.tree] at h
          cases h with
          | intoUnary h =>
              obtain ⟨τ, hτ, hm⟩ := ih ⟨x, .leaf x⟩ h
              exact ⟨τ, hτ.intoUnary, hm⟩
      | @unary v' w' r' hr' p hw' =>
          simp only [Run.tree, Derivation.tree] at h
          cases h with
          | unary hl hc =>
              simp only [LabelLE] at hl
              have heq : r' = r := congrArg Subtype.val hl.2.1
              subst r'
              exact ⟨_, subrun_refl _,
                .unary hl.1 ⟨hl.2.2, hc⟩⟩
          | intoUnary h =>
              obtain ⟨τ, hτ, hm⟩ := ih ⟨_, .unary r' hr' p hw'⟩ h
              exact ⟨τ, hτ.intoUnary, hm⟩
      | binary r' hr' p₁ p₂ hw' =>
          simp only [Run.tree, Derivation.tree] at h
          cases h with
          | intoUnary h =>
              obtain ⟨τ, hτ, hm⟩ := ih ⟨_, .binary r' hr' p₁ p₂ hw'⟩ h
              exact ⟨τ, hτ.intoUnary, hm⟩
  | @binary v₁ v₂ w r hr q₁ q₂ hw ih₁ ih₂ =>
      intro ρ h
      rcases ρ with ⟨x, p⟩
      cases p with
      | leaf a =>
          simp only [Run.tree, Derivation.tree] at h
          cases h with
          | intoLeft h =>
              obtain ⟨τ, hτ, hm⟩ := ih₁ ⟨x, .leaf x⟩ h
              exact ⟨τ, hτ.intoLeft, hm⟩
          | intoRight h =>
              obtain ⟨τ, hτ, hm⟩ := ih₂ ⟨x, .leaf x⟩ h
              exact ⟨τ, hτ.intoRight, hm⟩
      | unary r' hr' p hw' =>
          simp only [Run.tree, Derivation.tree] at h
          cases h with
          | intoLeft h =>
              obtain ⟨τ, hτ, hm⟩ := ih₁ ⟨_, .unary r' hr' p hw'⟩ h
              exact ⟨τ, hτ.intoLeft, hm⟩
          | intoRight h =>
              obtain ⟨τ, hτ, hm⟩ := ih₂ ⟨_, .unary r' hr' p hw'⟩ h
              exact ⟨τ, hτ.intoRight, hm⟩
      | @binary v₁' v₂' w' r' hr' p₁ p₂ hw' =>
          simp only [Run.tree, Derivation.tree] at h
          cases h with
          | binary hl h₁ h₂ =>
              simp only [LabelLE] at hl
              have heq : r' = r := congrArg Subtype.val hl.2.1
              subst r'
              exact ⟨_, subrun_refl _,
                .binary hl.1
                  ⟨hl.2.2.1, h₁⟩
                  ⟨hl.2.2.2, h₂⟩⟩
          | intoLeft h =>
              obtain ⟨τ, hτ, hm⟩ := ih₁ ⟨_, .binary r' hr' p₁ p₂ hw'⟩ h
              exact ⟨τ, hτ.intoLeft, hm⟩
          | intoRight h =>
              obtain ⟨τ, hτ, hm⟩ := ih₂ ⟨_, .binary r' hr' p₁ p₂ hw'⟩ h
              exact ⟨τ, hτ.intoRight, hm⟩

theorem tree_emb_iff_rootMatch (ρ σ : Run b) :
    BTree.Emb LabelLE ρ.tree σ.tree ↔
      ∃ τ : Run b, Subrun τ σ ∧ RootMatch RunEmb ρ τ := by
  constructor
  · exact tree_emb_has_rootMatch σ ρ
  · rintro ⟨τ, hsub, hm⟩
    exact BTree.emb_trans labelLE_trans hm.tree_emb hsub.tree_emb

/--
The Appendix B characterization, retaining both target comparisons.

The first conjunct compares with the entire larger run.
`RootMatch.tgt_le` supplies the comparison with the matched subrun.
Its constructors require equal arity and equal rule, and embed children
into the corresponding children.
-/
theorem runEmb_iff (ρ σ : Run b) :
    RunEmb ρ σ ↔
      ρ.tgt ≤ σ.tgt ∧
        ∃ τ : Run b, Subrun τ σ ∧ RootMatch RunEmb ρ τ := by
  constructor
  · intro h
    exact ⟨h.1, (tree_emb_iff_rootMatch ρ σ).mp h.2⟩
  · rintro ⟨ht, hm⟩
    exact ⟨ht, (tree_emb_iff_rootMatch ρ σ).mpr hm⟩

/-- Fact B.4, with the necessary comparison against the whole target. -/
theorem runEmb_of_subrun
    {ρ σ τ : Run b}
    (hρσ : RunEmb ρ σ) (hsub : Subrun σ τ)
    (ht : ρ.tgt ≤ τ.tgt) :
    RunEmb ρ τ :=
  ⟨ht, BTree.emb_trans labelLE_trans hρσ.2 hsub.tree_emb⟩

/-- The corrected decoration characterization for initialized runs. -/
theorem irunEmb_iff_decoration (ρ σ : IRun b) :
    IRunEmb ρ σ ↔
      ρ.val.tgt ≤ σ.val.tgt ∧
        BTree.Emb LabelLE (IRun.tree ρ) (IRun.tree σ) := by
  have hm :
      BTree.Emb LabelLE ρ.val.tree σ.val.tree ↔
        BTree.Emb LabelLE (IRun.tree ρ) (IRun.tree σ) := by
    simpa only [IRun.erase_tree] using
      (BTree.emb_mapLabels_iff
        (forgetDecoration (b := b))
        (fun a c => forgetDecoration_le_iff a c)
        (IRun.tree ρ) (IRun.tree σ))
  constructor
  · intro h
    exact ⟨h.1, hm.mp h.2⟩
  · rintro ⟨ht, he⟩
    exact ⟨ht, hm.mpr he⟩

/-! ## Elementary subsequence lemmas

We prove the finite-dimensional Dickson argument here. This keeps the
WQO proof independent of names for Mathlib's product and Pi WQO APIs.
-/

/-- A convenient stronger sequential property, used only to build the
decoration WQO and to impose the final outer target comparison. -/
private def SequenceWQO {A : Type*} (r : A → A → Prop) : Prop :=
  ∀ f : ℕ → A,
    ∃ g : ℕ → ℕ, StrictMono g ∧
      ∀ i j, i ≤ j → r (f (g i)) (f (g j))

private theorem cofinal_subsequence
    (P : ℕ → Prop)
    (hP : ∀ n, ∃ k, n ≤ k ∧ P k) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, P (g n) := by
  classical
  choose next hnext using hP
  let g : ℕ → ℕ :=
    fun n => Nat.rec (next 0) (fun _ k => next (k + 1)) n
  have hstep : ∀ n, g n < g (n + 1) := by
    intro n
    change g n < next (g n + 1)
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (hnext _).1
  -- CHECK: `strictMono_nat_of_lt_succ`.
  refine ⟨g, strictMono_nat_of_lt_succ hstep, ?_⟩
  intro n
  cases n with
  | zero =>
      exact (hnext 0).2
  | succ n =>
      exact (hnext (g n + 1)).2

private theorem nat_sequenceWQO :
    SequenceWQO ((· ≤ ·) : ℕ → ℕ → Prop) := by
  classical
  intro f
  have hmin :
      ∀ n, ∃ k, n ≤ k ∧ ∀ l, k ≤ l → f k ≤ f l := by
    intro n
    let P : ℕ → Prop := fun v => ∃ k, n ≤ k ∧ f k = v
    have hex : ∃ v, P v := ⟨f n, n, le_rfl, rfl⟩
    obtain ⟨k, hnk, hk⟩ := Nat.find_spec hex
    refine ⟨k, hnk, ?_⟩
    intro l hkl
    rw [hk]
    -- CHECK: `Nat.find_min'`.
    exact Nat.find_min' hex ⟨l, le_trans hnk hkl, rfl⟩
  obtain ⟨g, hg, hgood⟩ :=
    cofinal_subsequence
      (fun k => ∀ l, k ≤ l → f k ≤ f l) hmin
  exact ⟨g, hg, fun i j hij => hgood i (g j) (hg.monotone hij)⟩

private theorem finite_eq_sequenceWQO
    {A : Type*} [Fintype A] :
    SequenceWQO ((· = ·) : A → A → Prop) := by
  classical
  intro f
  have hrec :
      ∃ a : A, ∀ n, ∃ k, n ≤ k ∧ f k = a := by
    by_contra h
    push_neg at h
    choose bound hbound using h
    let N : ℕ := ∑ a : A, bound a
    have hle : bound (f N) ≤ N := by
      -- CHECK: `Finset.single_le_sum`.
      exact Finset.single_le_sum
        (fun a _ => Nat.zero_le (bound a))
        (Finset.mem_univ (f N))
    exact hbound (f N) N hle rfl
  obtain ⟨a, ha⟩ := hrec
  obtain ⟨g, hg, hga⟩ :=
    cofinal_subsequence (fun k => f k = a) ha
  exact ⟨g, hg, fun i j _ => (hga i).trans (hga j).symm⟩

private theorem sequenceWQO_prod
    {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (hr : SequenceWQO r) (hs : SequenceWQO s) :
    SequenceWQO
      (fun x y : A × B => r x.1 y.1 ∧ s x.2 y.2) := by
  intro f
  obtain ⟨g, hg, hrg⟩ := hr (fun n => (f n).1)
  obtain ⟨k, hk, hsk⟩ := hs (fun n => (f (g n)).2)
  refine ⟨fun n => g (k n), hg.comp hk, ?_⟩
  intro i j hij
  exact ⟨hrg _ _ (hk.monotone hij), hsk _ _ hij⟩

private theorem sequenceWQO_of_map
    {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (hs : SequenceWQO s)
    (f : A → B)
    (hf : ∀ a c, s (f a) (f c) → r a c) :
    SequenceWQO r := by
  intro u
  obtain ⟨g, hg, h⟩ := hs (fun n => f (u n))
  exact ⟨g, hg, fun i j hij => hf _ _ (h i j hij)⟩

private theorem nvec_sequenceWQO :
    ∀ n : ℕ,
      SequenceWQO
        ((· ≤ ·) : (Fin n → ℕ) → (Fin n → ℕ) → Prop)
  | 0 => by
      intro f
      refine ⟨id, ?_, ?_⟩
      · intro i j hij
        exact hij
      · intro i j hij k
        exact Fin.elim0 k
  | n + 1 => by
      have hp := sequenceWQO_prod nat_sequenceWQO
        (nvec_sequenceWQO n)
      apply sequenceWQO_of_map hp
        (fun x : Fin (n + 1) → ℕ =>
          (x 0, fun i : Fin n => x i.succ))
      intro x y h i
      exact Fin.cases h.1 (fun j => h.2 j) i

private theorem sequenceWQO_wqo
    {A : Type*} {r : A → A → Prop}
    (h : SequenceWQO r) :
    WellQuasiOrdered r := by
  -- CHECK: the sequence formulation of `WellQuasiOrdered`.
  change ∀ f : ℕ → A, ∃ i j, i < j ∧ r (f i) (f j)
  intro f
  obtain ⟨g, hg, hgood⟩ := h f
  exact ⟨g 0, g 1, hg (by omega), hgood 0 1 (by omega)⟩

/-! ## The decoration alphabet is a transitive WQO -/

/-- Finite information: the constructor and its initial label or rule. -/
abbrev DecorationKey (b : Bvas d) :=
  Option (InitialLabel b) ×
    Option (UnaryRule b) × Option (BinaryRule b)

def decorationKey : Decoration b → DecorationKey b
  | .inl c => (some c, none, none)
  | .inr (.inl a) => (none, some a.2.1, none)
  | .inr (.inr a) => (none, none, some a.2.1)

/-- Three vectors suffice for a binary node; unused entries are zero. -/
def decorationCoordinates :
    Decoration b → NVec d × NVec d × NVec d
  | .inl _ => (0, 0, 0)
  | .inr (.inl a) => (a.1, a.2.2, 0)
  | .inr (.inr a) => (a.1, a.2.2.1, a.2.2.2)

theorem decorationLE_code (a c : Decoration b) :
    LabelLE a c ↔
      decorationKey a = decorationKey c ∧
        (decorationCoordinates a).1 ≤
          (decorationCoordinates c).1 ∧
        (decorationCoordinates a).2.1 ≤
          (decorationCoordinates c).2.1 ∧
        (decorationCoordinates a).2.2 ≤
          (decorationCoordinates c).2.2 := by
  rcases a with a | (a | a) <;>
    rcases c with c | (c | c) <;>
    simp [LabelLE, decorationKey, decorationCoordinates,
      and_assoc, and_left_comm, and_comm]

theorem decoration_wqo :
    WellQuasiOrdered
      (LabelLE (b := b) (L := InitialLabel b)) := by
  classical
  -- CHECK: `Set.Finite.fintype`.
  letI : Fintype (InitialLabel b) := (initial_finite b).fintype
  -- CHECK: `Fintype.ofFinite` and the finite-subtype instances for the
  -- finite rule collections in `Bvas`.
  letI : Fintype (UnaryRule b) := Fintype.ofFinite (UnaryRule b)
  letI : Fintype (BinaryRule b) := Fintype.ofFinite (BinaryRule b)
  have hv :
      SequenceWQO ((· ≤ ·) : NVec d → NVec d → Prop) :=
    nvec_sequenceWQO d
  have hcoords :
      SequenceWQO
        (fun x y : NVec d × NVec d × NVec d =>
          x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ y.2.2) :=
    sequenceWQO_prod hv (sequenceWQO_prod hv hv)
  have hcode :
      SequenceWQO
        (fun x y :
            DecorationKey b × (NVec d × NVec d × NVec d) =>
          x.1 = y.1 ∧
            x.2.1 ≤ y.2.1 ∧
            x.2.2.1 ≤ y.2.2.1 ∧
            x.2.2.2 ≤ y.2.2.2) :=
    sequenceWQO_prod
      (finite_eq_sequenceWQO (A := DecorationKey b))
      hcoords
  have hlabels :
      SequenceWQO
        (LabelLE (b := b) (L := InitialLabel b)) :=
    sequenceWQO_of_map hcode
      (fun a => (decorationKey a, decorationCoordinates a))
      (fun a c h => (decorationLE_code a c).mpr h)
  exact sequenceWQO_wqo hlabels

/--
Kruskal first supplies the WQO of decorated-tree embedding. A monotone
subsequence of outer targets then supplies the additional comparison that
tree embedding alone cannot recover.
-/
theorem irunEmb_wqo :
    WellQuasiOrdered (@IRunEmb d b) := by
  have htree :
      WellQuasiOrdered
        (fun ρ σ : IRun b =>
          BTree.Emb LabelLE (IRun.tree ρ) (IRun.tree σ)) :=
    BTree.wellQuasiOrdered_of_tree_map
      labelLE_trans decoration_wqo
      (IRun.tree (b := b))
      (fun _ _ h => h)
  -- CHECK: the sequence formulation of `WellQuasiOrdered`.
  change ∀ f : ℕ → IRun b,
    ∃ i j, i < j ∧ IRunEmb (f i) (f j)
  intro f
  obtain ⟨g, hg, htargets⟩ :=
    nvec_sequenceWQO d (fun n => (f n).val.tgt)
  obtain ⟨i, j, hij, he⟩ := htree (fun n => f (g n))
  refine ⟨g i, g j, hg hij, ?_⟩
  exact (irunEmb_iff_decoration _ _).mpr
    ⟨htargets i j (le_of_lt hij), he⟩

/-! ## Node counts -/

def Derivation.size {x : NVec d} (ρ : Derivation b x) : ℕ :=
  BTree.size ρ.tree

def Run.size (ρ : Run b) : ℕ :=
  ρ.2.size

def IRun.size (ρ : IRun b) : ℕ :=
  ρ.val.size

def IRun.tgt (ρ : IRun b) : NVec d :=
  ρ.val.tgt

theorem RunEmb.size_le {ρ σ : Run b} (h : RunEmb ρ σ) :
    ρ.size ≤ σ.size :=
  h.2.size_le

theorem IRunEmb.size_le {ρ σ : IRun b} (h : IRunEmb ρ σ) :
    ρ.size ≤ σ.size :=
  RunEmb.size_le h

/-- The hole contributes zero nodes; side branches contribute all nodes. -/
def Context.nodeCount {x : NVec d} :
    {y : NVec d} → Context b x y → ℕ
  | _, .hole => 0
  | _, .unary _ _ C _ => C.nodeCount + 1
  | _, .left _ _ C σ _ => C.nodeCount + σ.size + 1
  | _, .right _ _ σ C _ => σ.size + C.nodeCount + 1

theorem Context.size_plug
    {x y : NVec d} (C : Context b x y) (ρ : Derivation b x) :
    (C.plug ρ).size = ρ.size + C.nodeCount := by
  induction C with
  | hole =>
      change ρ.size = ρ.size + 0
      exact (Nat.add_zero _).symm
  | unary r hr C hw ih =>
      change (C.plug ρ).size + 1 =
        ρ.size + (C.nodeCount + 1)
      rw [ih]
      omega
  | left r hr C σ hw ih =>
      change (C.plug ρ).size + σ.size + 1 =
        ρ.size + (C.nodeCount + σ.size + 1)
      rw [ih]
      omega
  | right r hr σ C hw ih =>
      change σ.size + (C.plug ρ).size + 1 =
        ρ.size + (σ.size + C.nodeCount + 1)
      rw [ih]
      omega

theorem Context.nodeCount_raise
    {x y : NVec d} (C : Context b x y) (a : NVec d) :
    (C.raise a).nodeCount = C.nodeCount := by
  induction C with
  | hole =>
      simp only [Context.raise, Context.nodeCount]
  | unary r hr C hw ih =>
      simp only [Context.raise, Context.nodeCount, ih]
  | left r hr C σ hw ih =>
      simp only [Context.raise, Context.nodeCount, ih]
  | right r hr σ C hw ih =>
      simp only [Context.raise, Context.nodeCount, ih]

/-! ## Context lifting and replacement

The context is an explicit occurrence witness. Raising it keeps every
rule and side branch unchanged and raises each ancestor target by the
same natural vector. Nonnegativity is therefore built into the indices.
-/

private theorem nvec_le_add (x a : NVec d) :
    x ≤ x + a := by
  intro i
  change x i ≤ x i + a i
  omega

private theorem nvec_exists_add
    {x y : NVec d} (h : x ≤ y) :
    ∃ a : NVec d, y = x + a := by
  refine ⟨y - x, ?_⟩
  funext i
  have hi : x i ≤ y i := h i
  change y i = x i + (y i - x i)
  omega

/-- The original and raised contexts use exactly the same actions.
Corresponding side branches are embedded reflexively. -/
theorem Context.plug_raise_embedding
    {x y : NVec d} (C : Context b x y)
    (a : NVec d)
    (ρ : Derivation b x) (σ : Derivation b (x + a))
    (h : RunEmb ⟨x, ρ⟩ ⟨x + a, σ⟩) :
    RunEmb
      ⟨y, C.plug ρ⟩
      ⟨y + a, (C.raise a).plug σ⟩ := by
  induction C with
  | hole =>
      simpa only [Context.raise, Context.plug] using h
  | unary r hr C hw ih =>
      simp only [Context.raise, Context.plug]
      apply runEmb_of_rootMatch
      exact .unary (nvec_le_add _ _) ih
  | left r hr C τ hw ih =>
      simp only [Context.raise, Context.plug]
      apply runEmb_of_rootMatch
      exact .binary (nvec_le_add _ _) ih (runEmb_refl _)
  | right r hr τ C hw ih =>
      simp only [Context.raise, Context.plug]
      apply runEmb_of_rootMatch
      exact .binary (nvec_le_add _ _) (runEmb_refl _) ih

/-- Initialization of a plugged context implies initialization of all
its side branches. -/
theorem Context.sideIn_of_leavesIn_plug
    {x y : NVec d} (C : Context b x y)
    (ρ : Derivation b x) {I : Set (NVec d)}
    (h : LeavesIn I (C.plug ρ).src) :
    C.SideIn I := by
  apply (C.sideIn_iff I).mpr
  rw [Context.src_plug] at h
  simp only [leavesIn_append] at h
  tauto

/--
Occurrence-sensitive replacement, including the node-count identity.

Only the designated occurrence is replaced. The inserted target increase
is propagated to every ancestor, which preserves every rule equation and
keeps every ancestor target nonnegative.
-/
theorem replace_subrun_embedding_size
    {α β α' : IRun b}
    (hsub : Subrun α.val β.val)
    (hemb : IRunEmb α α') :
    ∃ β' : IRun b,
      IRunEmb β β' ∧
        toZ β'.val.tgt - toZ β.val.tgt =
          toZ α'.val.tgt - toZ α.val.tgt ∧
        α.size + β'.size = α'.size + β.size := by
  rcases α with ⟨⟨x, p⟩, hp⟩
  rcases β with ⟨⟨y, q⟩, hq⟩
  rcases α' with ⟨⟨x', p'⟩, hp'⟩
  change Subrun ⟨x, p⟩ ⟨y, q⟩ at hsub
  change RunEmb ⟨x, p⟩ ⟨x', p'⟩ at hemb
  obtain ⟨a, ha⟩ := nvec_exists_add hemb.1
  change x' = x + a at ha
  subst x'
  change ∃ C : Context b x y, C.plug p = q at hsub
  obtain ⟨C, hC⟩ := hsub
  subst hC
  have hside : C.SideIn (Initial b) :=
    C.sideIn_of_leavesIn_plug p hq
  have hside' : (C.raise a).SideIn (Initial b) :=
    (C.sideIn_raise a (Initial b)).mpr hside
  let β' : IRun b :=
    ⟨⟨y + a, (C.raise a).plug p'⟩,
      (C.raise a).leavesIn_plug hside' p' hp'⟩
  refine ⟨β', ?_, ?_, ?_⟩
  · change RunEmb
      ⟨y, C.plug p⟩
      ⟨y + a, (C.raise a).plug p'⟩
    exact C.plug_raise_embedding a p p' hemb
  · change toZ (y + a) - toZ y =
      toZ (x + a) - toZ x
    rw [toZ_add, toZ_add]
    abel
  · change p.size + ((C.raise a).plug p').size =
      p'.size + (C.plug p).size
    rw [Context.size_plug, Context.size_plug,
      Context.nodeCount_raise]
    omega

theorem replace_subrun_embedding
    {α β α' : IRun b}
    (hsub : Subrun α.val β.val)
    (hemb : IRunEmb α α') :
    ∃ β' : IRun b,
      IRunEmb β β' ∧
        toZ β'.val.tgt - toZ β.val.tgt =
          toZ α'.val.tgt - toZ α.val.tgt := by
  obtain ⟨β', hβ', hdiff, _⟩ :=
    replace_subrun_embedding_size hsub hemb
  exact ⟨β', hβ', hdiff⟩

/-!
Remaining work: size-preserving amalgamation.

The replacement theorem above is not itself amalgamation. The remaining
construction must recursively amalgamate matched children, build their
common root using the common action, and compose the two raised
occurrence contexts. Its target and node-count identities must both be
proved. No `irun_amalgamation` or antisymmetry theorem is claimed here.
-/

end BvasReach.M4
