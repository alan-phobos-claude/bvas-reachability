import BvasReach.Invariant
import BvasReach.M4.Periodic

/-!
# Binary runs, contexts, and attractors

Unrestricted runs have arbitrary natural-vector leaves. Initialization is a
separate predicate; axioms are never encoded as nullary actions.

## Frozen context representation

`Context b x y` is an ordered, target-indexed, one-hole tree. Its hole expects
a derivation with target exactly `x`, and plugging produces a derivation with
target exactly `y`. Binary constructors record whether the hole is in the
left or right child. The other child is an unrestricted derivation.

`Context.SideIn I` restricts all side leaves to `I`; `IContext` specializes
this to initial leaves. Thus contexts identify occurrences even when labels
or entire subtrees are repeated. Plugging needs no `Option`: its indices
express admissibility. `Context.raise` increases the hole and every ancestor
by the same natural vector, keeping all side branches unchanged.

`Derivation.Replacements` independently assigns a replacement derivation to
each leaf occurrence. It is the occurrence-sensitive interface for grafting.

## Specialized source languages

* `ReachAll b X` represents `Reach(X⁺)`.
* `ReachOne b X I` represents `Reach(I* X I*)`, equivalently
  `Reach(X ⧢ I*)`, with one designated occurrence from `X`.
* `ReachMany b X I` represents `Reach(X⁺ ⧢ I*)`.

“Designated” matters: when `X` and `I` overlap, other leaf values may also
belong to `X`. `OneSource` records one position, not uniqueness of a value.
The source-language adapters below use ordered lists and do not identify
runs whose sources are permutations of one another.
-/

namespace BvasReach.M4

open BranchingVAS

-- M4.1's Periodic.lean defines the same abbreviations in this namespace.
-- They are repeated here deliberately; deduplicate when integrating M4.1.

variable {d : ℕ}

section Vectors

/-- Natural-vector coercion is injective. -/
theorem toZ_injective :
    Function.Injective (BvasReach.toZ : NVec d → ZVec d) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change (x i : ℤ) = (y i : ℤ) at hi
  exact_mod_cast hi

@[simp]
theorem toN_toZ (x : NVec d) :
    BvasReach.toN (BvasReach.toZ x) = x := by
  funext i
  simp [BvasReach.toN, BvasReach.toZ]

theorem toZ_nonneg (x : NVec d) :
    0 ≤ BvasReach.toZ x := by
  intro i
  change (0 : ℤ) ≤ (x i : ℤ)
  exact_mod_cast Nat.zero_le (x i)

@[simp]
theorem toZ_add (x y : NVec d) :
    BvasReach.toZ (x + y) =
      BvasReach.toZ x + BvasReach.toZ y := by
  funext i
  simp [BvasReach.toZ]

/-- A unary rule survives an equal increase of its input and output. -/
theorem unary_raise_eq {v w : NVec d} {r : ZVec d}
    (h : BvasReach.toZ w = BvasReach.toZ v + r)
    (a : NVec d) :
    BvasReach.toZ (w + a) = BvasReach.toZ (v + a) + r := by
  simp only [toZ_add]
  rw [h]
  abel

/-- A binary output increases by the sum of the input increases. -/
theorem binary_raise_eq {v₁ v₂ w : NVec d} {r : ZVec d}
    (h : BvasReach.toZ w =
      BvasReach.toZ v₁ + BvasReach.toZ v₂ + r)
    (a₁ a₂ : NVec d) :
    BvasReach.toZ (w + (a₁ + a₂)) =
      BvasReach.toZ (v₁ + a₁) +
        BvasReach.toZ (v₂ + a₂) + r := by
  simp only [toZ_add]
  rw [h]
  abel

end Vectors

section SourcePredicates

/-- Every occurrence in a source list has its label in `X`. -/
def LeavesIn (X : Set (NVec d)) (xs : List (NVec d)) : Prop :=
  ∀ x ∈ xs, x ∈ X

/-- Some occurrence in a source list has its label in `X`. -/
def LeavesHit (X : Set (NVec d)) (xs : List (NVec d)) : Prop :=
  ∃ x ∈ xs, x ∈ X

@[simp]
theorem leavesIn_nil (X : Set (NVec d)) :
    LeavesIn X [] := by
  simp [LeavesIn]

@[simp]
theorem leavesIn_cons (X : Set (NVec d)) (x : NVec d)
    (xs : List (NVec d)) :
    LeavesIn X (x :: xs) ↔ x ∈ X ∧ LeavesIn X xs := by
  simp [LeavesIn, or_imp, forall_and]

@[simp]
theorem leavesIn_singleton (X : Set (NVec d)) (x : NVec d) :
    LeavesIn X [x] ↔ x ∈ X := by
  simp

@[simp]
theorem leavesIn_append (X : Set (NVec d))
    (xs ys : List (NVec d)) :
    LeavesIn X (xs ++ ys) ↔ LeavesIn X xs ∧ LeavesIn X ys := by
  simp [LeavesIn, or_imp, forall_and]

@[simp]
theorem leavesHit_nil (X : Set (NVec d)) :
    ¬ LeavesHit X [] := by
  simp [LeavesHit]

@[simp]
theorem leavesHit_cons (X : Set (NVec d)) (x : NVec d)
    (xs : List (NVec d)) :
    LeavesHit X (x :: xs) ↔ x ∈ X ∨ LeavesHit X xs := by
  simp [LeavesHit, or_and_right, exists_or]

@[simp]
theorem leavesHit_singleton (X : Set (NVec d)) (x : NVec d) :
    LeavesHit X [x] ↔ x ∈ X := by
  simp

@[simp]
theorem leavesHit_append (X : Set (NVec d))
    (xs ys : List (NVec d)) :
    LeavesHit X (xs ++ ys) ↔ LeavesHit X xs ∨ LeavesHit X ys := by
  simp [LeavesHit, or_and_right, exists_or]

theorem LeavesIn.mono {X Y : Set (NVec d)} {xs : List (NVec d)}
    (h : LeavesIn X xs) (hXY : X ⊆ Y) :
    LeavesIn Y xs := by
  intro x hx
  exact hXY (h x hx)

theorem LeavesHit.mono {X Y : Set (NVec d)} {xs : List (NVec d)}
    (h : LeavesHit X xs) (hXY : X ⊆ Y) :
    LeavesHit Y xs := by
  obtain ⟨x, hx, hX⟩ := h
  exact ⟨x, hx, hXY hX⟩

theorem LeavesIn.resolve_left {X Y : Set (NVec d)}
    {xs : List (NVec d)}
    (h : LeavesIn (X ∪ Y) xs) (hn : ¬ LeavesHit X xs) :
    LeavesIn Y xs := by
  intro x hx
  rcases h x hx with hX | hY
  · exact False.elim (hn ⟨x, hx, hX⟩)
  · exact hY

/--
One designated `X` occurrence, with every other occurrence in `I`.
The recursive disjunction records the position of the designated occurrence.
-/
def OneSource (X I : Set (NVec d)) : List (NVec d) → Prop
  | [] => False
  | x :: xs =>
      (x ∈ X ∧ LeavesIn I xs) ∨
        (x ∈ I ∧ OneSource X I xs)

@[simp]
theorem oneSource_nil (X I : Set (NVec d)) :
    ¬ OneSource X I [] := by
  simp [OneSource]

@[simp]
theorem oneSource_singleton (X I : Set (NVec d)) (x : NVec d) :
    OneSource X I [x] ↔ x ∈ X := by
  simp [OneSource]

/-- A designated occurrence in a concatenation is in exactly one component. -/
theorem oneSource_append (X I : Set (NVec d))
    (xs ys : List (NVec d)) :
    OneSource X I (xs ++ ys) ↔
      (OneSource X I xs ∧ LeavesIn I ys) ∨
        (LeavesIn I xs ∧ OneSource X I ys) := by
  induction xs with
  | nil =>
      simp [OneSource]
  | cons x xs ih =>
      simp only [List.cons_append, OneSource, leavesIn_append,
        leavesIn_cons, ih]
      tauto

/-- The occurrence predicate is precisely an ordered list-splitting witness. -/
theorem oneSource_iff_split (X I : Set (NVec d))
    (xs : List (NVec d)) :
    OneSource X I xs ↔
      ∃ pre x post,
        xs = pre ++ x :: post ∧
          x ∈ X ∧ LeavesIn I pre ∧ LeavesIn I post := by
  induction xs with
  | nil =>
      constructor
      · intro h
        exact False.elim h
      · rintro ⟨pre, x, post, h, _, _, _⟩
        cases pre <;> simp at h
  | cons c cs ih =>
      constructor
      · intro h
        rcases h with ⟨hc, hcs⟩ | ⟨hc, hcs⟩
        · exact ⟨[], c, cs, rfl, hc, leavesIn_nil I, hcs⟩
        · obtain ⟨pre, x, post, heq, hx, hpre, hpost⟩ := ih.mp hcs
          refine ⟨c :: pre, x, post, ?_, hx, ?_, hpost⟩
          · simpa only [List.cons_append] using
              congrArg (List.cons c) heq
          · exact (leavesIn_cons I c pre).mpr ⟨hc, hpre⟩
      · rintro ⟨pre, x, post, heq, hx, hpre, hpost⟩
        cases pre with
        | nil =>
            have hh : c = x ∧ cs = post := List.cons.inj heq
            rcases hh with ⟨rfl, rfl⟩
            exact Or.inl ⟨hx, hpost⟩
        | cons a pre =>
            have hh : c = a ∧ cs = pre ++ x :: post :=
              List.cons.inj heq
            rcases hh with ⟨rfl, htail⟩
            obtain ⟨ha, hpre'⟩ := (leavesIn_cons I _ pre).mp hpre
            exact Or.inr
              ⟨ha, ih.mpr ⟨pre, x, post, htail, hx, hpre', hpost⟩⟩

theorem OneSource.mono {X X' I I' : Set (NVec d)}
    {xs : List (NVec d)}
    (h : OneSource X I xs) (hX : X ⊆ X') (hI : I ⊆ I') :
    OneSource X' I' xs := by
  obtain ⟨pre, x, post, heq, hx, hpre, hpost⟩ :=
    (oneSource_iff_split X I xs).mp h
  exact (oneSource_iff_split X' I' xs).mpr
    ⟨pre, x, post, heq, hX hx,
      LeavesIn.mono hpre hI, LeavesIn.mono hpost hI⟩

/--
Choosing one of the positive number of `X` positions leaves all remaining
positions in `X ∪ I`. This is the specialized positive-shuffle adapter.
-/
theorem oneSource_union_iff (X I : Set (NVec d))
    (xs : List (NVec d)) :
    OneSource X (X ∪ I) xs ↔
      LeavesIn (X ∪ I) xs ∧ LeavesHit X xs := by
  induction xs with
  | nil =>
      simp [OneSource]
  | cons x xs ih =>
      simp only [OneSource, leavesIn_cons, leavesHit_cons,
        ih, Set.mem_union]
      tauto

end SourcePredicates

section Runs

/-- Nonnegative axioms, viewed as natural-vector configurations. -/
def Initial (b : Bvas d) : Set (NVec d) :=
  {x | BvasReach.toZ x ∈ b.axioms}

/-- Discarding negative axioms preserves finiteness. -/
theorem initial_finite (b : Bvas d) : (Initial b).Finite := by
  -- CHECK: List.finite_toSet and Set.Finite.image.
  have hfin : Set.Finite {z : ZVec d | z ∈ b.axioms} :=
    b.axioms.finite_toSet
  apply (hfin.image BvasReach.toN).subset
  intro x hx
  exact ⟨BvasReach.toZ x, hx, toN_toZ x⟩

/-- An unrestricted run, indexed by its natural-vector target. -/
inductive Derivation (b : Bvas d) : NVec d → Type
  | leaf (c : NVec d) : Derivation b c
  | unary {v w : NVec d}
      (r : ZVec d) (hr : r ∈ b.unaryRules)
      (ρ : Derivation b v)
      (hw : BvasReach.toZ w = BvasReach.toZ v + r) :
      Derivation b w
  | binary {v₁ v₂ w : NVec d}
      (r : ZVec d) (hr : r ∈ b.binaryRules)
      (ρ₁ : Derivation b v₁)
      (ρ₂ : Derivation b v₂)
      (hw : BvasReach.toZ w =
        BvasReach.toZ v₁ + BvasReach.toZ v₂ + r) :
      Derivation b w

variable {b : Bvas d}

/-- Ordered leaf list, read from left to right. -/
def Derivation.src :
    {x : NVec d} → Derivation b x → List (NVec d)
  | _, .leaf c => [c]
  | _, .unary _ _ ρ _ => ρ.src
  | _, .binary _ _ ρ₁ ρ₂ _ => ρ₁.src ++ ρ₂.src

/-- Every run has at least one leaf. -/
theorem Derivation.exists_leaf {x : NVec d} (ρ : Derivation b x) :
    ∃ c, c ∈ ρ.src := by
  induction ρ with
  | leaf c =>
      exact ⟨c, by simp [Derivation.src]⟩
  | unary r hr ρ hw ih =>
      exact ih
  | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      obtain ⟨c, hc⟩ := ih₁
      exact ⟨c, List.mem_append.mpr (Or.inl hc)⟩

theorem Derivation.src_ne_nil {x : NVec d} (ρ : Derivation b x) :
    ρ.src ≠ [] := by
  intro h
  obtain ⟨c, hc⟩ := ρ.exists_leaf
  simp [h] at hc

abbrev Run (b : Bvas d) := Σ x : NVec d, Derivation b x

def Run.src (ρ : Run b) : List (NVec d) :=
  ρ.2.src

def Run.tgt (ρ : Run b) : NVec d :=
  ρ.1

/-- Initialization constrains leaves, not internal rule constructors. -/
def Initialized (ρ : Run b) : Prop :=
  LeavesIn (Initial b) ρ.src

abbrev IRun (b : Bvas d) := {ρ : Run b // Initialized ρ}

theorem Run.src_ne_nil (ρ : Run b) : ρ.src ≠ [] :=
  ρ.2.src_ne_nil

/-- Initialized derivations are reachable in the existing inductive semantics. -/
theorem Derivation.reachable {x : NVec d} (ρ : Derivation b x) :
    LeavesIn (Initial b) ρ.src →
      b.Reachable (BvasReach.toZ x) := by
  induction ρ with
  | leaf c =>
      intro h
      have hc : c ∈ Initial b := by
        simpa only [Derivation.src, leavesIn_singleton] using h
      exact .base hc (toZ_nonneg c)
  | @unary v w r hr ρ hw ih =>
      intro h
      exact .unary (ih h) hr (toZ_nonneg w) hw
  | @binary v₁ v₂ w r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro h
      obtain ⟨h₁, h₂⟩ :=
        (leavesIn_append (Initial b) ρ₁.src ρ₂.src).mp h
      exact .binary (ih₁ h₁) (ih₂ h₂) hr (toZ_nonneg w) hw

/-- Build a natural-vector derivation from formal-conjectures reachability. -/
theorem reachable_has_derivation {z : ZVec d} (h : b.Reachable z) :
    ∃ x : NVec d, ∃ ρ : Derivation b x,
      BvasReach.toZ x = z ∧ LeavesIn (Initial b) ρ.src := by
  induction h with
  | @base v hmem hcfg =>
      refine ⟨BvasReach.toN v, .leaf (BvasReach.toN v),
        BvasReach.toZ_toN hcfg, ?_⟩
      change LeavesIn (Initial b) [BvasReach.toN v]
      apply (leavesIn_singleton _ _).mpr
      change BvasReach.toZ (BvasReach.toN v) ∈ b.axioms
      rw [BvasReach.toZ_toN hcfg]
      exact hmem
  | @unary v r w hv hr hcfg hw ih =>
      obtain ⟨x, ρ, hx, hρ⟩ := ih
      have heq :
          BvasReach.toZ (BvasReach.toN w) =
            BvasReach.toZ x + r := by
        rw [BvasReach.toZ_toN hcfg, hx]
        exact hw
      exact ⟨BvasReach.toN w, .unary r hr ρ heq,
        BvasReach.toZ_toN hcfg, hρ⟩
  | @binary v₁ v₂ r w hv₁ hv₂ hr hcfg hw ih₁ ih₂ =>
      obtain ⟨x₁, ρ₁, hx₁, hρ₁⟩ := ih₁
      obtain ⟨x₂, ρ₂, hx₂, hρ₂⟩ := ih₂
      have heq :
          BvasReach.toZ (BvasReach.toN w) =
            BvasReach.toZ x₁ + BvasReach.toZ x₂ + r := by
        rw [BvasReach.toZ_toN hcfg, hx₁, hx₂]
        exact hw
      refine ⟨BvasReach.toN w, .binary r hr ρ₁ ρ₂ heq,
        BvasReach.toZ_toN hcfg, ?_⟩
      exact (leavesIn_append _ _ _).mpr ⟨hρ₁, hρ₂⟩

/-- The principal adapter to formal-conjectures' `Bvas.Reachable`. -/
theorem reachable_iff_irun {x : NVec d} :
    b.Reachable (BvasReach.toZ x) ↔
      ∃ ρ : IRun b, ρ.val.tgt = x := by
  constructor
  · intro h
    obtain ⟨y, ρ, hy, hρ⟩ := reachable_has_derivation h
    refine ⟨⟨⟨y, ρ⟩, hρ⟩, ?_⟩
    exact toZ_injective hy
  · rintro ⟨ρ, ht⟩
    have h := ρ.val.2.reachable ρ.property
    change b.Reachable (BvasReach.toZ ρ.val.tgt) at h
    simpa only [ht] using h

theorem reachable_nonneg {z : ZVec d} (h : b.Reachable z) :
    0 ≤ z := by
  cases h with
  | base hmem hcfg => exact hcfg
  | unary hv hr hcfg hw => exact hcfg
  | binary hv₁ hv₂ hr hcfg hw => exact hcfg

/-- A negative coordinate excludes reachability, including in dimension zero. -/
theorem not_reachable_of_negative {z : ZVec d} {i : Fin d}
    (hi : z i < 0) :
    ¬ b.Reachable z := by
  intro h
  exact (not_lt_of_ge (reachable_nonneg h i)) hi

theorem not_reachable_of_exists_negative {z : ZVec d}
    (h : ∃ i, z i < 0) :
    ¬ b.Reachable z := by
  obtain ⟨i, hi⟩ := h
  exact not_reachable_of_negative hi

end Runs

section Grafting

variable {b : Bvas d}

/--
A replacement for every leaf occurrence. The binary product keeps equal
leaf labels, and even equal subtrees, independently replaceable.
-/
def Derivation.Replacements :
    {x : NVec d} → Derivation b x → Type
  | _, .leaf c => Derivation b c
  | _, .unary _ _ ρ _ => ρ.Replacements
  | _, .binary _ _ ρ₁ ρ₂ _ => ρ₁.Replacements × ρ₂.Replacements

/-- Simultaneous grafting preserves the target and every original rule. -/
def Derivation.graft :
    {x : NVec d} → (ρ : Derivation b x) →
      ρ.Replacements → Derivation b x
  | _, .leaf _, σ => σ
  | _, .unary r hr ρ hw, s =>
      .unary r hr (ρ.graft s) hw
  | _, .binary r hr ρ₁ ρ₂ hw, s =>
      .binary r hr (ρ₁.graft s.1) (ρ₂.graft s.2) hw

/-- The ordered concatenation of all replacement sources. -/
def Derivation.replacementSrc :
    {x : NVec d} → (ρ : Derivation b x) →
      ρ.Replacements → List (NVec d)
  | _, .leaf _, σ => σ.src
  | _, .unary _ _ ρ _, s => ρ.replacementSrc s
  | _, .binary _ _ ρ₁ ρ₂ _, s =>
      ρ₁.replacementSrc s.1 ++ ρ₂.replacementSrc s.2

theorem Derivation.src_graft {x : NVec d} (ρ : Derivation b x) :
    ∀ s : ρ.Replacements,
      (ρ.graft s).src = ρ.replacementSrc s := by
  induction ρ with
  | leaf c =>
      intro s
      rfl
  | unary r hr ρ hw ih =>
      intro s
      exact ih s
  | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro s
      change (ρ₁.graft s.1).src ++ (ρ₂.graft s.2).src =
        ρ₁.replacementSrc s.1 ++ ρ₂.replacementSrc s.2
      rw [ih₁, ih₂]

/--
Choose replacements satisfying a source condition and preserving a marked
leaf. This is the common substitution argument for `ReachAll` and `ReachMany`.
-/
theorem Derivation.graft_exists
    {P Q R : Set (NVec d)} {x : NVec d} (ρ : Derivation b x) :
    (∀ c ∈ ρ.src, ∃ σ : Derivation b c,
      LeavesIn Q σ.src ∧ (c ∈ P → LeavesHit R σ.src)) →
    ∃ s : ρ.Replacements,
      LeavesIn Q (ρ.graft s).src ∧
        (LeavesHit P ρ.src → LeavesHit R (ρ.graft s).src) := by
  induction ρ with
  | leaf c =>
      intro h
      obtain ⟨σ, hσ, hmark⟩ := h c (by simp [Derivation.src])
      refine ⟨σ, hσ, ?_⟩
      intro hp
      apply hmark
      simpa only [Derivation.src, leavesHit_singleton] using hp
  | unary r hr ρ hw ih =>
      intro h
      exact ih h
  | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro h
      have h₁ :
          ∀ c ∈ ρ₁.src, ∃ σ : Derivation b c,
            LeavesIn Q σ.src ∧ (c ∈ P → LeavesHit R σ.src) := by
        intro c hc
        exact h c (List.mem_append.mpr (Or.inl hc))
      have h₂ :
          ∀ c ∈ ρ₂.src, ∃ σ : Derivation b c,
            LeavesIn Q σ.src ∧ (c ∈ P → LeavesHit R σ.src) := by
        intro c hc
        exact h c (List.mem_append.mpr (Or.inr hc))
      obtain ⟨s₁, hs₁, hm₁⟩ := ih₁ h₁
      obtain ⟨s₂, hs₂, hm₂⟩ := ih₂ h₂
      refine ⟨(s₁, s₂), ?_, ?_⟩
      · exact (leavesIn_append _ _ _).mpr ⟨hs₁, hs₂⟩
      · intro hm
        rcases (leavesHit_append _ _ _).mp hm with hm | hm
        · exact (leavesHit_append _ _ _).mpr (Or.inl (hm₁ hm))
        · exact (leavesHit_append _ _ _).mpr (Or.inr (hm₂ hm))

/-- Existential form of occurrence-sensitive grafting. -/
theorem Derivation.substitute
    {P Q R : Set (NVec d)} {x : NVec d} (ρ : Derivation b x)
    (h : ∀ c ∈ ρ.src, ∃ σ : Derivation b c,
      LeavesIn Q σ.src ∧ (c ∈ P → LeavesHit R σ.src)) :
    ∃ σ : Derivation b x,
      LeavesIn Q σ.src ∧
        (LeavesHit P ρ.src → LeavesHit R σ.src) := by
  obtain ⟨s, hs, hm⟩ := ρ.graft_exists h
  exact ⟨ρ.graft s, hs, hm⟩

end Grafting

section Raising

/-- Split a list at prescribed lengths without a take/drop API dependency. -/
private theorem split_list_lengths {α : Type*} (m n : ℕ)
    (xs : List α) (h : xs.length = m + n) :
    ∃ as bs : List α,
      xs = as ++ bs ∧ as.length = m ∧ bs.length = n := by
  induction m generalizing xs with
  | zero =>
      exact ⟨[], xs, rfl, rfl, by simpa using h⟩
  | succ m ih =>
      cases xs with
      | nil =>
          exact absurd h (by simp only [List.length_nil]; omega)
      | cons x xs =>
          have ht : xs.length = m + n := by
            simp only [List.length_cons] at h
            omega
          obtain ⟨as, bs, heq, ha, hb⟩ := ih xs ht
          refine ⟨x :: as, bs, ?_, ?_, hb⟩
          · simpa only [List.cons_append] using
              congrArg (List.cons x) heq
          · simp [ha]

/-- Equal first-block lengths prevent `zipWith` from crossing the split. -/
private theorem zipWith_append_of_length
    {α β γ : Type*} (f : α → β → γ)
    (as bs : List α) (xs ys : List β)
    (h : xs.length = as.length) :
    List.zipWith f (as ++ bs) (xs ++ ys) =
      List.zipWith f as xs ++ List.zipWith f bs ys := by
  induction as generalizing xs with
  | nil =>
      cases xs with
      | nil => rfl
      | cons x xs => simp at h
  | cons a as ih =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
          have ht : xs.length = as.length := by
            simpa only [List.length_cons, Nat.add_right_cancel_iff] using h
          simpa only [List.cons_append, List.zipWith_cons_cons] using
            congrArg (List.cons (f a x)) (ih xs ht)

variable {b : Bvas d}

/-- Target-indexed form of Fact 3.2. -/
theorem Derivation.raise_leaves {x : NVec d} (ρ : Derivation b x) :
    ∀ xs : List (NVec d), xs.length = ρ.src.length →
      ∃ σ : Derivation b (x + xs.sum),
        σ.src = List.zipWith (fun c a => c + a) ρ.src xs := by
  induction ρ with
  | leaf c =>
      intro xs hlen
      cases xs with
      | nil =>
          simp [Derivation.src] at hlen
      | cons a xs =>
          have ht : xs = [] := by
            simpa [Derivation.src] using hlen
          subst xs
          have hs : c + [a].sum = c + a := by simp
          rw [hs]
          exact ⟨.leaf (c + a), by simp [Derivation.src]⟩
  | @unary v w r hr ρ hw ih =>
      intro xs hlen
      obtain ⟨σ, hσ⟩ := ih xs hlen
      exact ⟨.unary r hr σ (unary_raise_eq hw xs.sum), hσ⟩
  | @binary v₁ v₂ w r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro xs hlen
      have hlen' : xs.length = ρ₁.src.length + ρ₂.src.length := by
        simpa only [Derivation.src, List.length_append] using hlen
      obtain ⟨as, bs, heq, ha, hb⟩ :=
        split_list_lengths ρ₁.src.length ρ₂.src.length xs hlen'
      subst xs
      obtain ⟨σ₁, hσ₁⟩ := ih₁ as ha
      obtain ⟨σ₂, hσ₂⟩ := ih₂ bs hb
      rw [List.sum_append]
      refine ⟨.binary r hr σ₁ σ₂
        (binary_raise_eq hw as.sum bs.sum), ?_⟩
      change σ₁.src ++ σ₂.src =
        List.zipWith (fun c a => c + a)
          (ρ₁.src ++ ρ₂.src) (as ++ bs)
      rw [hσ₁, hσ₂]
      exact (zipWith_append_of_length
        (fun c a : NVec d => c + a)
        ρ₁.src ρ₂.src as bs ha).symm

/-- **Fact 3.2:** independently raise all leaf occurrences. -/
theorem run_raise_leaves
    (ρ : Run b) (xs : List (NVec d))
    (hlen : xs.length = ρ.src.length) :
    ∃ σ : Run b,
      σ.src = List.zipWith (fun c a => c + a) ρ.src xs ∧
        σ.tgt = ρ.tgt + xs.sum := by
  obtain ⟨σ, hσ⟩ := ρ.2.raise_leaves xs hlen
  exact ⟨⟨ρ.tgt + xs.sum, σ⟩, hσ, rfl⟩

end Raising

section ReachabilitySets

/-- Targets of runs whose nonempty source consists entirely of `X` leaves. -/
def ReachAll (b : Bvas d) (X : Set (NVec d)) : Set (NVec d) :=
  {x | ∃ ρ : Derivation b x, LeavesIn X ρ.src}

/-- Targets of runs with one designated `X` leaf and all other leaves in `I`. -/
def ReachOne (b : Bvas d) (X I : Set (NVec d)) : Set (NVec d) :=
  {x | ∃ ρ : Derivation b x, OneSource X I ρ.src}

/-- Targets of runs with a positive number of designated `X` leaves. -/
def ReachMany (b : Bvas d) (X I : Set (NVec d)) : Set (NVec d) :=
  {x | ∃ ρ : Derivation b x,
    LeavesIn (X ∪ I) ρ.src ∧ LeavesHit X ρ.src}

/-- The initialized reachability set in the natural-vector ambient space. -/
def ReachSet (b : Bvas d) : Set (NVec d) :=
  ReachAll b (Initial b)

variable {b : Bvas d}
variable {X X' Y Y' I : Set (NVec d)}

theorem subset_reachAll (b : Bvas d) (X : Set (NVec d)) :
    X ⊆ ReachAll b X := by
  intro x hx
  exact ⟨.leaf x, (leavesIn_singleton X x).mpr hx⟩

theorem subset_reachOne (b : Bvas d) (X I : Set (NVec d)) :
    X ⊆ ReachOne b X I := by
  intro x hx
  exact ⟨.leaf x, (oneSource_singleton X I x).mpr hx⟩

theorem subset_reachMany (b : Bvas d) (X I : Set (NVec d)) :
    X ⊆ ReachMany b X I := by
  intro x hx
  refine ⟨.leaf x, ?_, ?_⟩
  · exact (leavesIn_singleton _ _).mpr (Or.inl hx)
  · exact (leavesHit_singleton _ _).mpr hx

theorem reachAll_mono (h : X ⊆ X') :
    ReachAll b X ⊆ ReachAll b X' := by
  rintro x ⟨ρ, hρ⟩
  exact ⟨ρ, LeavesIn.mono hρ h⟩

theorem reachOne_mono (hX : X ⊆ X') (hY : Y ⊆ Y') :
    ReachOne b X Y ⊆ ReachOne b X' Y' := by
  rintro x ⟨ρ, hρ⟩
  exact ⟨ρ, OneSource.mono hρ hX hY⟩

theorem reachMany_mono (hX : X ⊆ X') (hY : Y ⊆ Y') :
    ReachMany b X Y ⊆ ReachMany b X' Y' := by
  rintro x ⟨ρ, hρ, hm⟩
  refine ⟨ρ, ?_, LeavesHit.mono hm hX⟩
  intro c hc
  rcases hρ c hc with hc | hc
  · exact Or.inl (hX hc)
  · exact Or.inr (hY hc)

/-- Explicit ordered-source adapter for the one-hole language. -/
theorem mem_reachOne_iff_split {x : NVec d} :
    x ∈ ReachOne b X I ↔
      ∃ ρ : Derivation b x, ∃ pre c post,
        ρ.src = pre ++ c :: post ∧
          c ∈ X ∧ LeavesIn I pre ∧ LeavesIn I post := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ, (oneSource_iff_split X I ρ.src).mp hρ⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨ρ, (oneSource_iff_split X I ρ.src).mpr hρ⟩

/--
The positive shuffle language can be represented by choosing one marked
occurrence and allowing `X ∪ I` at all other positions.
-/
theorem reachMany_eq_reachOne :
    ReachMany b X I = ReachOne b X (X ∪ I) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ρ, hρ, hm⟩
    exact ⟨ρ, (oneSource_union_iff X I ρ.src).mpr ⟨hρ, hm⟩⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨hall, hhit⟩ := (oneSource_union_iff X I ρ.src).mp hρ
    exact ⟨ρ, hall, hhit⟩

theorem reachAll_subset_reachMany :
    ReachAll b X ⊆ ReachMany b X I := by
  rintro x ⟨ρ, hρ⟩
  obtain ⟨c, hc⟩ := ρ.exists_leaf
  refine ⟨ρ, ?_, c, hc, hρ c hc⟩
  exact LeavesIn.mono hρ (fun _ h => Or.inl h)

theorem mem_reachSet_iff_irun {x : NVec d} :
    x ∈ ReachSet b ↔ ∃ ρ : IRun b, ρ.val.tgt = x := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨⟨⟨x, ρ⟩, hρ⟩, rfl⟩
  · rintro ⟨⟨⟨y, ρ⟩, hρ⟩, ht⟩
    change y = x at ht
    subst y
    exact ⟨ρ, hρ⟩

theorem mem_reachSet_iff_reachable {x : NVec d} :
    x ∈ ReachSet b ↔ b.Reachable (BvasReach.toZ x) :=
  mem_reachSet_iff_irun.trans reachable_iff_irun.symm

theorem initial_subset_reachSet :
    Initial b ⊆ ReachSet b :=
  subset_reachAll b (Initial b)

/-- Flatten a tree of runs by substituting a run for every leaf. -/
theorem reachAll_idempotent :
    ReachAll b (ReachAll b X) = ReachAll b X := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ρ, hρ⟩
    have hrep :
        ∀ c ∈ ρ.src, ∃ σ : Derivation b c,
          LeavesIn X σ.src ∧
            (c ∈ (∅ : Set (NVec d)) →
              LeavesHit (∅ : Set (NVec d)) σ.src) := by
      intro c hc
      obtain ⟨σ, hσ⟩ := hρ c hc
      exact ⟨σ, hσ, fun h => False.elim h⟩
    obtain ⟨σ, hσ, _⟩ := ρ.substitute hrep
    exact ⟨σ, hσ⟩
  · exact fun h => reachAll_mono (subset_reachAll b X) h

@[simp]
theorem reachAll_reachSet :
    ReachAll b (ReachSet b) = ReachSet b :=
  reachAll_idempotent

/--
Marked substitution: each marked outer leaf supplies at least one marked
inner leaf; unmarked outer leaves may expand to arbitrary `Y` runs.
-/
theorem reachMany_substitute :
    ReachMany b (ReachMany b X Y) (ReachAll b Y) ⊆
      ReachMany b X Y := by
  classical
  rintro x ⟨ρ, hρ, hm⟩
  have hrep :
      ∀ c ∈ ρ.src, ∃ σ : Derivation b c,
        LeavesIn (X ∪ Y) σ.src ∧
          (c ∈ ReachMany b X Y → LeavesHit X σ.src) := by
    intro c hc
    by_cases hmarked : c ∈ ReachMany b X Y
    · obtain ⟨σ, hσ, hhit⟩ := hmarked
      exact ⟨σ, hσ, fun _ => hhit⟩
    · have hy : c ∈ ReachAll b Y := by
        rcases hρ c hc with hp | hy
        · exact False.elim (hmarked hp)
        · exact hy
      obtain ⟨σ, hσ⟩ := hy
      exact ⟨σ, LeavesIn.mono hσ (fun _ h => Or.inr h),
        fun hp => False.elim (hmarked hp)⟩
  obtain ⟨σ, hσ, hmark⟩ := ρ.substitute hrep
  exact ⟨σ, hσ, hmark hm⟩

/-- A convenient special case, leaving unmarked `Y` leaves as leaves. -/
theorem reachMany_flatten :
    ReachMany b (ReachMany b X Y) Y ⊆ ReachMany b X Y := by
  intro x hx
  apply reachMany_substitute
  exact reachMany_mono (fun _ h => h) (subset_reachAll b Y) hx

/--
Restricted Fact 3.6: reachable side leaves can be replaced by initialized
runs, preserving a positive number of designated `X` leaves.
-/
theorem reachMany_reachSet_eq :
    ReachMany b X (ReachSet b) = ReachMany b X (Initial b) := by
  classical
  apply Set.ext
  intro x
  constructor
  · rintro ⟨ρ, hρ, hm⟩
    have hrep :
        ∀ c ∈ ρ.src, ∃ σ : Derivation b c,
          LeavesIn (X ∪ Initial b) σ.src ∧
            (c ∈ X → LeavesHit X σ.src) := by
      intro c hc
      by_cases hX : c ∈ X
      · refine ⟨.leaf c, ?_, ?_⟩
        · exact (leavesIn_singleton _ _).mpr (Or.inl hX)
        · intro _
          exact (leavesHit_singleton _ _).mpr hX
      · have hcR : c ∈ ReachSet b := by
          rcases hρ c hc with hx | hr
          · exact False.elim (hX hx)
          · exact hr
        obtain ⟨σ, hσ⟩ := hcR
        exact ⟨σ, LeavesIn.mono hσ (fun _ h => Or.inr h),
          fun hx => False.elim (hX hx)⟩
    obtain ⟨σ, hσ, hmark⟩ := ρ.substitute hrep
    exact ⟨σ, hσ, hmark hm⟩
  · exact fun h => reachMany_mono (fun _ h => h) initial_subset_reachSet h

end ReachabilitySets

section Contexts

/--
An ordered one-hole context. The fixed index `x` is the hole target; the
varying index is the context target.
-/
inductive Context (b : Bvas d) (x : NVec d) : NVec d → Type
  | hole : Context b x x
  | unary {v w : NVec d}
      (r : ZVec d) (hr : r ∈ b.unaryRules)
      (C : Context b x v)
      (hw : BvasReach.toZ w = BvasReach.toZ v + r) :
      Context b x w
  | left {v₁ v₂ w : NVec d}
      (r : ZVec d) (hr : r ∈ b.binaryRules)
      (C : Context b x v₁)
      (σ : Derivation b v₂)
      (hw : BvasReach.toZ w =
        BvasReach.toZ v₁ + BvasReach.toZ v₂ + r) :
      Context b x w
  | right {v₁ v₂ w : NVec d}
      (r : ZVec d) (hr : r ∈ b.binaryRules)
      (σ : Derivation b v₁)
      (C : Context b x v₂)
      (hw : BvasReach.toZ w =
        BvasReach.toZ v₁ + BvasReach.toZ v₂ + r) :
      Context b x w

variable {b : Bvas d}

/-- Plug at the designated occurrence; the indices guarantee admissibility. -/
def Context.plug {x : NVec d} :
    {y : NVec d} → Context b x y →
      Derivation b x → Derivation b y
  | _, .hole, ρ => ρ
  | _, .unary r hr C hw, ρ =>
      .unary r hr (C.plug ρ) hw
  | _, .left r hr C σ hw, ρ =>
      .binary r hr (C.plug ρ) σ hw
  | _, .right r hr σ C hw, ρ =>
      .binary r hr σ (C.plug ρ) hw

/-- The ordered source strictly before the hole. -/
def Context.before {x : NVec d} :
    {y : NVec d} → Context b x y → List (NVec d)
  | _, .hole => []
  | _, .unary _ _ C _ => C.before
  | _, .left _ _ C _ _ => C.before
  | _, .right _ _ σ C _ => σ.src ++ C.before

/-- The ordered source strictly after the hole. -/
def Context.after {x : NVec d} :
    {y : NVec d} → Context b x y → List (NVec d)
  | _, .hole => []
  | _, .unary _ _ C _ => C.after
  | _, .left _ _ C σ _ => C.after ++ σ.src
  | _, .right _ _ _ C _ => C.after

/-- Every side branch has all its leaves in `I`. -/
def Context.SideIn {x : NVec d} :
    {y : NVec d} → Context b x y → Set (NVec d) → Prop
  | _, .hole, _ => True
  | _, .unary _ _ C _, I => C.SideIn I
  | _, .left _ _ C σ _, I => C.SideIn I ∧ LeavesIn I σ.src
  | _, .right _ _ σ C _, I => LeavesIn I σ.src ∧ C.SideIn I

abbrev IContext (b : Bvas d) (x y : NVec d) :=
  {C : Context b x y // C.SideIn (Initial b)}

theorem Context.src_plug {x y : NVec d} (C : Context b x y)
    (ρ : Derivation b x) :
    (C.plug ρ).src = C.before ++ ρ.src ++ C.after := by
  induction C with
  | hole =>
      simp [Context.plug, Context.before, Context.after]
  | unary r hr C hw ih =>
      simpa only [Context.plug, Derivation.src,
        Context.before, Context.after] using ih
  | left r hr C σ hw ih =>
      simp only [Context.plug, Derivation.src, Context.before,
        Context.after, ih, List.append_assoc]
  | right r hr σ C hw ih =>
      simp only [Context.plug, Derivation.src, Context.before,
        Context.after, ih, List.append_assoc]

theorem Context.sideIn_iff {x y : NVec d} (C : Context b x y)
    (I : Set (NVec d)) :
    C.SideIn I ↔ LeavesIn I C.before ∧ LeavesIn I C.after := by
  induction C <;>
    simp_all [Context.SideIn, Context.before, Context.after, and_assoc]

theorem Context.sideIn_mono {x y : NVec d} (C : Context b x y)
    {I J : Set (NVec d)} (h : C.SideIn I) (hIJ : I ⊆ J) :
    C.SideIn J := by
  obtain ⟨hpre, hpost⟩ := (C.sideIn_iff I).mp h
  exact (C.sideIn_iff J).mpr
    ⟨LeavesIn.mono hpre hIJ, LeavesIn.mono hpost hIJ⟩

theorem Context.leavesIn_plug {x y : NVec d} (C : Context b x y)
    {I : Set (NVec d)} (hC : C.SideIn I)
    (ρ : Derivation b x) (hρ : LeavesIn I ρ.src) :
    LeavesIn I (C.plug ρ).src := by
  obtain ⟨hpre, hpost⟩ := (C.sideIn_iff I).mp hC
  rw [C.src_plug]
  exact (leavesIn_append _ _ _).mpr
    ⟨(leavesIn_append _ _ _).mpr ⟨hpre, hρ⟩, hpost⟩

theorem Context.oneSource_plug_leaf {x y : NVec d}
    (C : Context b x y) {X I : Set (NVec d)}
    (hx : x ∈ X) (hC : C.SideIn I) :
    OneSource X I (C.plug (.leaf x)).src := by
  obtain ⟨hpre, hpost⟩ := (C.sideIn_iff I).mp hC
  apply (oneSource_iff_split X I _).mpr
  refine ⟨C.before, x, C.after, ?_, hx, hpre, hpost⟩
  simpa only [Derivation.src, List.append_assoc,
    List.singleton_append] using C.src_plug (.leaf x)

/-- Extract the context of the designated leaf occurrence. -/
theorem Derivation.context_of_oneSource
    {X I : Set (NVec d)} {y : NVec d} (ρ : Derivation b y) :
    OneSource X I ρ.src →
      ∃ x ∈ X, ∃ C : Context b x y, C.SideIn I := by
  induction ρ with
  | leaf c =>
      intro h
      have hc : c ∈ X := by
        simpa only [Derivation.src, oneSource_singleton] using h
      exact ⟨c, hc, .hole, True.intro⟩
  | unary r hr ρ hw ih =>
      intro h
      obtain ⟨x, hx, C, hC⟩ := ih h
      exact ⟨x, hx, .unary r hr C hw, hC⟩
  | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro h
      rcases (oneSource_append X I ρ₁.src ρ₂.src).mp h with h | h
      · obtain ⟨x, hx, C, hC⟩ := ih₁ h.1
        exact ⟨x, hx, .left r hr C ρ₂ hw, hC, h.2⟩
      · obtain ⟨x, hx, C, hC⟩ := ih₂ h.2
        exact ⟨x, hx, .right r hr ρ₁ C hw, h.1, hC⟩

theorem reachOne_iff_context {X I : Set (NVec d)} {y : NVec d} :
    y ∈ ReachOne b X I ↔
      ∃ x ∈ X, ∃ C : Context b x y, C.SideIn I := by
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ρ.context_of_oneSource hρ
  · rintro ⟨x, hx, C, hC⟩
    exact ⟨C.plug (.leaf x), C.oneSource_plug_leaf hx hC⟩

/-- The paper's initialized one-hole reachability relation. -/
def ContextReach (b : Bvas d) (x y : NVec d) : Prop :=
  y ∈ ReachOne b {x} (Initial b)

theorem contextReach_iff_context {x y : NVec d} :
    ContextReach b x y ↔
      ∃ C : Context b x y, C.SideIn (Initial b) := by
  change y ∈ ReachOne b {x} (Initial b) ↔ _
  rw [reachOne_iff_context]
  constructor
  · rintro ⟨a, ha, C, hC⟩
    have heq : a = x := ha
    subst a
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨x, rfl, C, hC⟩

/-- Compose contexts by replacing the outer hole with the inner context. -/
def Context.comp {x y : NVec d} :
    {z : NVec d} → Context b y z → Context b x y → Context b x z
  | _, .hole, D => D
  | _, .unary r hr C hw, D => .unary r hr (C.comp D) hw
  | _, .left r hr C σ hw, D => .left r hr (C.comp D) σ hw
  | _, .right r hr σ C hw, D => .right r hr σ (C.comp D) hw

theorem Context.sideIn_comp {x y z : NVec d}
    (C : Context b y z) (D : Context b x y)
    {I : Set (NVec d)} :
    C.SideIn I → D.SideIn I → (C.comp D).SideIn I := by
  induction C with
  | hole =>
      intro _ hD
      exact hD
  | unary r hr C hw ih =>
      exact ih
  | left r hr C σ hw ih =>
      rintro ⟨hC, hσ⟩ hD
      exact ⟨ih hC hD, hσ⟩
  | right r hr σ C hw ih =>
      rintro ⟨hσ, hC⟩ hD
      exact ⟨hσ, ih hC hD⟩

theorem Context.plug_comp {x y z : NVec d}
    (C : Context b y z) (D : Context b x y) (ρ : Derivation b x) :
    (C.comp D).plug ρ = C.plug (D.plug ρ) := by
  induction C <;> simp_all [Context.comp, Context.plug]

theorem contextReach_refl (x : NVec d) : ContextReach b x x :=
  contextReach_iff_context.mpr ⟨.hole, True.intro⟩

theorem contextReach_trans {x y z : NVec d}
    (hxy : ContextReach b x y) (hyz : ContextReach b y z) :
    ContextReach b x z := by
  obtain ⟨D, hD⟩ := contextReach_iff_context.mp hxy
  obtain ⟨C, hC⟩ := contextReach_iff_context.mp hyz
  exact contextReach_iff_context.mpr
    ⟨C.comp D, C.sideIn_comp D hC hD⟩

/--
Raise the hole and all its ancestors. All configurations remain natural,
all rule actions remain unchanged, and all side branches are preserved.
-/
def Context.raise :
    {x y : NVec d} → Context b x y →
      (a : NVec d) → Context b (x + a) (y + a)
  | _, _, .hole, _ => .hole
  | _, _, .unary r hr C hw, a =>
      .unary r hr (C.raise a) (unary_raise_eq hw a)
  | _, _, .left r hr C σ hw, a =>
      .left r hr (C.raise a) σ
        (by simpa only [add_zero] using binary_raise_eq hw a 0)
  | _, _, .right r hr σ C hw, a =>
      .right r hr σ (C.raise a)
        (by simpa only [zero_add, add_zero] using binary_raise_eq hw 0 a)

theorem Context.sideIn_raise {x y : NVec d} (C : Context b x y)
    (a : NVec d) (I : Set (NVec d)) :
    (C.raise a).SideIn I ↔ C.SideIn I := by
  induction C <;> simp_all [Context.raise, Context.SideIn]

/-- Raising a context preserves initialization of its side branches. -/
def IContext.raise {x y : NVec d} (C : IContext b x y)
    (a : NVec d) : IContext b (x + a) (y + a) :=
  ⟨C.val.raise a, (C.val.sideIn_raise a (Initial b)).mpr C.property⟩

/--
Substitute runs into every side leaf while preserving the distinguished
hole occurrence and both endpoint configurations.
-/
theorem Context.substituteSides {x y : NVec d}
    (C : Context b x y) {Y : Set (NVec d)} :
    C.SideIn (ReachAll b Y) →
      ∃ D : Context b x y, D.SideIn Y := by
  induction C with
  | hole =>
      intro _
      exact ⟨.hole, True.intro⟩
  | unary r hr C hw ih =>
      intro h
      obtain ⟨D, hD⟩ := ih h
      exact ⟨.unary r hr D hw, hD⟩
  | @left v₁ v₂ w r hr C σ hw ih =>
      rintro ⟨hC, hσ⟩
      obtain ⟨D, hD⟩ := ih hC
      have hs : v₂ ∈ ReachAll b (ReachAll b Y) := ⟨σ, hσ⟩
      rw [reachAll_idempotent] at hs
      obtain ⟨τ, hτ⟩ := hs
      exact ⟨.left r hr D τ hw, hD, hτ⟩
  | @right v₁ v₂ w r hr σ C hw ih =>
      rintro ⟨hσ, hC⟩
      obtain ⟨D, hD⟩ := ih hC
      have hs : v₁ ∈ ReachAll b (ReachAll b Y) := ⟨σ, hσ⟩
      rw [reachAll_idempotent] at hs
      obtain ⟨τ, hτ⟩ := hs
      exact ⟨.right r hr τ D hw, hτ, hD⟩

/-- Restricted Fact 3.6 with exactly one designated hole occurrence. -/
theorem reachOne_reachSet_eq {X : Set (NVec d)} :
    ReachOne b X (ReachSet b) = ReachOne b X (Initial b) := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx, C, hC⟩ := reachOne_iff_context.mp hy
    obtain ⟨D, hD⟩ := C.substituteSides hC
    exact reachOne_iff_context.mpr ⟨x, hx, D, hD⟩
  · exact fun h => reachOne_mono (fun _ h => h) initial_subset_reachSet h

end Contexts

section Inductivity

variable {b : Bvas d} {I : Set (NVec d)}

theorem initial_subset_of_inductive
    (hI : BvasReach.IsInductive b I) :
    Initial b ⊆ I := by
  intro x hx
  exact hI.1 (BvasReach.toZ x) hx x rfl

/-- Rule closure propagates membership from every leaf to the root. -/
theorem Derivation.mem_of_leaves
    (hI : BvasReach.IsInductive b I)
    {x : NVec d} (ρ : Derivation b x) :
    LeavesIn I ρ.src → x ∈ I := by
  induction ρ with
  | leaf c =>
      intro h
      exact (leavesIn_singleton I c).mp h
  | @unary v w r hr ρ hw ih =>
      intro h
      exact hI.2.1 v (ih h) r hr w hw
  | @binary v₁ v₂ w r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
      intro h
      obtain ⟨h₁, h₂⟩ := (leavesIn_append _ _ _).mp h
      exact hI.2.2 v₁ (ih₁ h₁) v₂ (ih₂ h₂) r hr w hw

theorem reachAll_subset_of_inductive
    (hI : BvasReach.IsInductive b I) :
    ReachAll b I ⊆ I := by
  rintro x ⟨ρ, hρ⟩
  exact ρ.mem_of_leaves hI hρ

/-- The paper's natural-vector characterization of inductivity. -/
theorem isInductive_iff_initial_reachAll :
    BvasReach.IsInductive b I ↔
      Initial b ⊆ I ∧ ReachAll b I ⊆ I := by
  constructor
  · intro hI
    exact ⟨initial_subset_of_inductive hI,
      reachAll_subset_of_inductive hI⟩
  · rintro ⟨hinit, hclosed⟩
    refine ⟨?_, ?_, ?_⟩
    · intro a ha w hw
      apply hinit
      change BvasReach.toZ w ∈ b.axioms
      rw [hw]
      exact ha
    · intro v hv r hr w hw
      apply hclosed
      refine ⟨.unary r hr (.leaf v) hw, ?_⟩
      exact (leavesIn_singleton I v).mpr hv
    · intro v₁ hv₁ v₂ hv₂ r hr w hw
      apply hclosed
      refine ⟨.binary r hr (.leaf v₁) (.leaf v₂) hw, ?_⟩
      exact (leavesIn_append _ _ _).mpr
        ⟨(leavesIn_singleton _ _).mpr hv₁,
          (leavesIn_singleton _ _).mpr hv₂⟩

/-- Reachability is itself inductive. -/
theorem reachSet_inductive (b : Bvas d) :
    BvasReach.IsInductive b (ReachSet b) := by
  apply isInductive_iff_initial_reachAll.mpr
  refine ⟨initial_subset_reachSet, ?_⟩
  intro x hx
  rw [reachAll_reachSet] at hx
  exact hx

/-- Reachability is contained in every inductive invariant. -/
theorem reachSet_subset_of_inductive
    (hI : BvasReach.IsInductive b I) :
    ReachSet b ⊆ I := by
  intro x hx
  apply reachAll_subset_of_inductive hI
  exact reachAll_mono (initial_subset_of_inductive hI) hx

end Inductivity

section Attractors

/-- The paper's condition `Reach(A⁺ ⧢ Δ₀*) ⊆ A`. -/
def Attractor (b : Bvas d) (A : Set (NVec d)) : Prop :=
  ReachMany b A (Initial b) ⊆ A

variable {b : Bvas d}
variable {A I X : Set (NVec d)}

theorem attractor_empty (b : Bvas d) :
    Attractor b ∅ := by
  rintro x ⟨ρ, _, hhit⟩
  obtain ⟨c, _, hc⟩ := hhit
  exact False.elim hc

theorem attractor_univ (b : Bvas d) :
    Attractor b Set.univ := by
  intro x _
  trivial

/-- The restricted Fact 3.6 permits reachable side leaves in an attractor. -/
theorem attractor_iff_reachSet :
    Attractor b A ↔ ReachMany b A (ReachSet b) ⊆ A := by
  unfold Attractor
  rw [reachMany_reachSet_eq]

theorem attractor_of_inductive (hI : BvasReach.IsInductive b I) :
    Attractor b I := by
  rintro x ⟨ρ, hρ, _⟩
  apply ρ.mem_of_leaves hI
  intro c hc
  rcases hρ c hc with hI' | hinit
  · exact hI'
  · exact initial_subset_of_inductive hI hinit

/-- An attractor is inductive exactly when it contains the initial set. -/
theorem attractor_inductive_iff (hA : Attractor b A) :
    BvasReach.IsInductive b A ↔ Initial b ⊆ A := by
  constructor
  · exact initial_subset_of_inductive
  · intro hinit
    apply isInductive_iff_initial_reachAll.mpr
    refine ⟨hinit, ?_⟩
    intro x hx
    exact hA (reachAll_subset_reachMany hx)

/-- Every attractor becomes inductive after adjoining all reachable points. -/
theorem attractor_union_reach_inductive
    (hA : Attractor b A) :
    BvasReach.IsInductive b (A ∪ ReachSet b) := by
  classical
  apply isInductive_iff_initial_reachAll.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    exact Or.inr (initial_subset_reachSet hx)
  · rintro x ⟨ρ, hρ⟩
    by_cases hhit : LeavesHit A ρ.src
    · apply Or.inl
      apply (attractor_iff_reachSet.mp hA)
      exact ⟨ρ, hρ, hhit⟩
    · apply Or.inr
      have hall : LeavesIn (ReachSet b) ρ.src :=
        LeavesIn.resolve_left hρ hhit
      have hx : x ∈ ReachAll b (ReachSet b) := ⟨ρ, hall⟩
      rw [reachAll_reachSet] at hx
      exact hx

/--
**Lemma 3.7.** Extend an attractor by runs with a positive number of `X`
leaves and all remaining leaves in a containing inductive invariant.
-/
theorem attractor_extend
    (hA : Attractor b A)
    (hI : BvasReach.IsInductive b I)
    (hAI : A ⊆ I) :
    Attractor b (A ∪ ReachMany b X I) := by
  classical
  rintro x ⟨ρ, hρ, hhit⟩
  by_cases hnew : LeavesHit (ReachMany b X I) ρ.src
  · apply Or.inr
    apply reachMany_flatten
    refine ⟨ρ, ?_, hnew⟩
    intro c hc
    rcases hρ c hc with hE | hinit
    · rcases hE with hA' | hnew'
      · exact Or.inr (hAI hA')
      · exact Or.inl hnew'
    · exact Or.inr (initial_subset_of_inductive hI hinit)
  · apply Or.inl
    apply hA
    refine ⟨ρ, ?_, ?_⟩
    · intro c hc
      rcases hρ c hc with hE | hinit
      · rcases hE with hA' | hnew'
        · exact Or.inl hA'
        · exact False.elim (hnew ⟨c, hc, hnew'⟩)
      · exact Or.inr hinit
    · obtain ⟨c, hc, hE⟩ := hhit
      rcases hE with hA' | hnew'
      · exact ⟨c, hc, hA'⟩
      · exact False.elim (hnew ⟨c, hc, hnew'⟩)

end Attractors

section PaperInductive

/-- The natural orthant inside the integer-vector ambient space. -/
def Nonnegative : Set (ZVec d) :=
  {z | 0 ≤ z}

/--
The paper's invariant condition in the integer ambient space.

The initial clause is guarded by the complement of the natural orthant,
so negative axioms impose no requirement. The unary and binary clauses
use input-sum-plus-action order, equal to the paper's action-plus-sum
order by commutativity.
-/
def PaperInductive (b : Bvas d) (J : Set (ZVec d)) : Prop :=
  J ⊆ Nonnegative ∧
    (∀ a ∈ b.axioms, a ∈ J ∪ Nonnegativeᶜ) ∧
    (∀ v ∈ J, ∀ r ∈ b.unaryRules,
      v + r ∈ J ∪ Nonnegativeᶜ) ∧
    (∀ v₁ ∈ J, ∀ v₂ ∈ J, ∀ r ∈ b.binaryRules,
      v₁ + v₂ + r ∈ J ∪ Nonnegativeᶜ)

/-- The paper's union with the negative region is a nonnegativity guard. -/
theorem mem_image_union_negative_iff
    (I : Set (NVec d)) (z : ZVec d) :
    z ∈ (BvasReach.toZ '' I) ∪ Nonnegativeᶜ ↔
      (0 ≤ z → ∃ w ∈ I, BvasReach.toZ w = z) := by
  classical
  change
    ((∃ w, w ∈ I ∧ BvasReach.toZ w = z) ∨ ¬ 0 ≤ z) ↔
      (0 ≤ z → ∃ w, w ∈ I ∧ BvasReach.toZ w = z)
  constructor
  · rintro (h | h) hz
    · exact h
    · exact absurd hz h
  · intro h
    by_cases hz : 0 ≤ z
    · exact Or.inl (h hz)
    · exact Or.inr hz

/-- At a natural-vector point, the paper's guarded membership is membership. -/
theorem toZ_mem_image_union_negative_iff
    (I : Set (NVec d)) (w : NVec d) :
    BvasReach.toZ w ∈ (BvasReach.toZ '' I) ∪ Nonnegativeᶜ ↔
      w ∈ I := by
  rw [mem_image_union_negative_iff]
  constructor
  · intro h
    obtain ⟨u, hu, heq⟩ := h (toZ_nonneg w)
    have huw : u = w := toZ_injective heq
    simpa only [huw] using hu
  · intro hw _
    exact ⟨w, hw, rfl⟩

/-- The existing guarded definition agrees with the paper's integer-set one. -/
theorem isInductive_iff_paper
    (b : Bvas d) (I : Set (NVec d)) :
    BvasReach.IsInductive b I ↔
      PaperInductive b (BvasReach.toZ '' I) := by
  constructor
  · intro hI
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro z ⟨w, _, rfl⟩
      exact toZ_nonneg w
    · intro a ha
      apply (mem_image_union_negative_iff I a).mpr
      intro hcfg
      refine ⟨BvasReach.toN a, ?_, BvasReach.toZ_toN hcfg⟩
      exact hI.1 a ha (BvasReach.toN a) (BvasReach.toZ_toN hcfg)
    · rintro v ⟨x, hx, rfl⟩ r hr
      apply (mem_image_union_negative_iff I _).mpr
      intro hcfg
      refine ⟨BvasReach.toN (BvasReach.toZ x + r), ?_,
        BvasReach.toZ_toN hcfg⟩
      exact hI.2.1 x hx r hr
        (BvasReach.toN (BvasReach.toZ x + r))
        (BvasReach.toZ_toN hcfg)
    · rintro v₁ ⟨x₁, hx₁, rfl⟩ v₂ ⟨x₂, hx₂, rfl⟩ r hr
      apply (mem_image_union_negative_iff I _).mpr
      intro hcfg
      refine
        ⟨BvasReach.toN
          (BvasReach.toZ x₁ + BvasReach.toZ x₂ + r),
          ?_, BvasReach.toZ_toN hcfg⟩
      exact hI.2.2 x₁ hx₁ x₂ hx₂ r hr
        (BvasReach.toN
          (BvasReach.toZ x₁ + BvasReach.toZ x₂ + r))
        (BvasReach.toZ_toN hcfg)
  · intro hJ
    refine ⟨?_, ?_, ?_⟩
    · intro a ha w hw
      apply (toZ_mem_image_union_negative_iff I w).mp
      rw [hw]
      exact hJ.2.1 a ha
    · intro v hv r hr w hw
      apply (toZ_mem_image_union_negative_iff I w).mp
      rw [hw]
      exact hJ.2.2.1 (BvasReach.toZ v) ⟨v, hv, rfl⟩ r hr
    · intro v₁ hv₁ v₂ hv₂ r hr w hw
      apply (toZ_mem_image_union_negative_iff I w).mp
      rw [hw]
      exact hJ.2.2.2
        (BvasReach.toZ v₁) ⟨v₁, hv₁, rfl⟩
        (BvasReach.toZ v₂) ⟨v₂, hv₂, rfl⟩ r hr

end PaperInductive

end BvasReach.M4
