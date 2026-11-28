import BvasReach.M4.Runs

/-!
# Well-structured VAS and amalgamation

Milestone M4.8a: §5.1 and Appendix C.

Runs are represented by endpoint-indexed, proof-carrying lists of steps.
`WPath.nil` represents a zero-transition run, which still contains one
configuration. `WPath.cons` records one transition and its semantic equation.
`WRun` packages a path with its endpoints.

This representation avoids `Fin` arithmetic. Concatenation is structural
recursion, and decomposition finds the first matched transition.

We define run embedding using the characterization in Lemma C.1.
`WPath.emb_nil_iff` and `WPath.emb_cons_iff` prove that this definition has
exactly the recursive gap decomposition used in the paper.

`ListEmbedding` is a small inductive wrapper for subsequence embedding.
Its equivalence with Mathlib's `List.SublistForall₂` is the only adapter
needed for Higman's lemma.

`Diamond` is polymorphic in its additive codomain. Its specialization to
integer vectors is the definition in the brief; the generality also lets
us state the diamond property of the pair-valued map `WRun.dirZ`.

This file is an uncompiled draft. Uncertain Mathlib interfaces are marked
with `-- CHECK:`.
-/

namespace BvasReach.M4

variable {d : ℕ}

/-- The additive diamond property. No order on the codomain is needed. -/
def Diamond {T A : Type*} [Add A]
    (r : T → T → Prop) (f : T → A) : Prop :=
  ∀ x a b, r x a → r x b →
    ∃ y, r a y ∧ r b y ∧ f x + f y = f a + f b

/-- A well-structured vector addition system. -/
structure WSVAS (d : ℕ) where
  Transition : Type
  le : Transition → Transition → Prop
  refl : Reflexive le
  trans : Transitive le
  wqo : WellQuasiOrdered le
  action : Transition → ZVec d
  action_mono : ∀ {s t}, le s t → action s ≤ action t
  action_diamond : Diamond le action

instance WSVAS.transitionIsPreorder (V : WSVAS d) :
    IsPreorder V.Transition V.le where
  refl := V.refl
  trans := fun _ _ _ hab hbc => V.trans hab hbc

/-! ## An explicit subsequence-embedding wrapper -/

/--
Occurrence-sensitive subsequence embedding.

`skip` skips an occurrence on the right; `cons` matches two occurrences.
The empty list embeds into every list.
-/
inductive ListEmbedding {α β : Type*} (r : α → β → Prop) :
    List α → List β → Prop where
  | nil (ys : List β) : ListEmbedding r [] ys
  | skip {xs : List α} {y : β} {ys : List β} :
      ListEmbedding r xs ys → ListEmbedding r xs (y :: ys)
  | cons {x : α} {xs : List α} {y : β} {ys : List β} :
      r x y →
      ListEmbedding r xs ys →
      ListEmbedding r (x :: xs) (y :: ys)

namespace ListEmbedding

variable {α β : Type*}
variable {r : α → β → Prop}
variable {xs : List α} {ys : List β}

theorem eq_nil_of_right_nil
    (h : ListEmbedding r xs []) : xs = [] := by
  cases h
  rfl

theorem prepend (pre : List β) (h : ListEmbedding r xs ys) :
    ListEmbedding r xs (pre ++ ys) := by
  induction pre with
  | nil =>
      exact h
  | cons y pre ih =>
      exact .skip ih

theorem append
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : ListEmbedding r xs₁ ys₁)
    (h₂ : ListEmbedding r xs₂ ys₂) :
    ListEmbedding r (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil ys₁ =>
      simpa only [List.nil_append] using prepend ys₁ h₂
  | skip h ih =>
      exact .skip ih
  | cons hxy h ih =>
      exact .cons hxy ih

theorem suffix (h : ListEmbedding r xs ys) (post : List β) :
    ListEmbedding r xs (ys ++ post) := by
  simpa only [List.append_nil] using
    append h (ListEmbedding.nil (r := r) post)

theorem refl {r : α → α → Prop} (hr : Reflexive r)
    (xs : List α) :
    ListEmbedding r xs xs := by
  induction xs with
  | nil =>
      exact .nil []
  | cons x xs ih =>
      exact .cons (hr x) ih

theorem trans {r : α → α → Prop} (hr : Transitive r)
    {xs ys zs : List α}
    (hxy : ListEmbedding r xs ys)
    (hyz : ListEmbedding r ys zs) :
    ListEmbedding r xs zs := by
  induction hyz generalizing xs with
  | nil zs =>
      have hx : xs = [] := eq_nil_of_right_nil hxy
      subst xs
      exact .nil zs
  | skip h ih =>
      exact .skip (ih hxy)
  | cons hab h ih =>
      cases hxy with
      | nil =>
          exact .nil _
      | skip hxy =>
          exact .skip (ih hxy)
      | cons hxa hxy =>
          exact .cons (hr hxa hab) (ih hxy)

/--
The selected occurrences can be collected in an intermediate list.
This characterization also handles repeated labels without identifying
their occurrences.
-/
theorem iff_exists_forall₂_sublist :
    ListEmbedding r xs ys ↔
      ∃ zs, List.Forall₂ r xs zs ∧ zs.Sublist ys := by
  constructor
  · intro h
    induction h with
    | nil ys =>
        exact ⟨[], .nil, List.nil_sublist ys⟩
    | @skip xs y ys h ih =>
        obtain ⟨zs, hrel, hsub⟩ := ih
        exact ⟨zs, hrel, List.Sublist.cons y hsub⟩
    | @cons x xs y ys hxy h ih =>
        obtain ⟨zs, hrel, hsub⟩ := ih
        exact ⟨y :: zs, .cons hxy hrel, List.Sublist.cons₂ y hsub⟩
  · rintro ⟨zs, hrel, hsub⟩
    induction hsub generalizing xs with
    | slnil =>
        cases hrel
        exact .nil []
    | cons y hsub ih =>
        exact .skip (ih hrel)
    | cons_cons y hsub ih =>
        cases hrel with
        | cons hxy hrel =>
            exact .cons hxy (ih hrel)

/-- Adapter to Mathlib's relation used by Higman's lemma. -/
theorem iff_sublistForall₂ :
    ListEmbedding r xs ys ↔ List.SublistForall₂ r xs ys := by
  -- CHECK: `List.SublistForall₂` is expected to unfold to the
  -- intermediate-sublist characterization, possibly with reversed
  -- conjunct order.
  rw [List.sublistForall₂_iff]
  exact iff_exists_forall₂_sublist

end ListEmbedding

/-! ## Configurations and transition labels -/

private theorem wsv_toZ_le_iff {x y : NVec d} :
    BvasReach.toZ x ≤ BvasReach.toZ y ↔ x ≤ y := by
  constructor
  · intro h i
    have hi := h i
    change (x i : ℤ) ≤ (y i : ℤ) at hi
    exact_mod_cast hi
  · intro h i
    change (x i : ℤ) ≤ (y i : ℤ)
    exact_mod_cast (h i)

private theorem wsv_le_add_right (x a : NVec d) :
    x ≤ x + a := by
  intro i
  change x i ≤ x i + a i
  omega

private theorem wsv_toZ_add_sub
    (a : NVec d) {b c : NVec d} (h : c ≤ b) :
    BvasReach.toZ (a + (b - c)) =
      BvasReach.toZ a + BvasReach.toZ b - BvasReach.toZ c := by
  funext i
  have hi : c i ≤ b i := h i
  change ((a i + (b i - c i) : ℕ) : ℤ) =
    (a i : ℤ) + (b i : ℤ) - (c i : ℤ)
  omega

private theorem wsv_add_sub_comm
    {a b c : NVec d} (ha : c ≤ a) (hb : c ≤ b) :
    a + (b - c) = b + (a - c) := by
  funext i
  have hai : c i ≤ a i := ha i
  have hbi : c i ≤ b i := hb i
  change a i + (b i - c i) = b i + (a i - c i)
  omega

abbrev TransitionLabel (V : WSVAS d) :=
  NVec d × V.Transition × NVec d

/-- Componentwise order on the alphabet in Appendix C. -/
def transitionLabelLE (V : WSVAS d)
    (a b : TransitionLabel V) : Prop :=
  a.1 ≤ b.1 ∧ V.le a.2.1 b.2.1 ∧ a.2.2 ≤ b.2.2

theorem transitionLabelLE_refl (V : WSVAS d) :
    Reflexive (transitionLabelLE V) := by
  intro a
  exact ⟨le_rfl, V.refl _, le_rfl⟩

theorem transitionLabelLE_trans (V : WSVAS d) :
    Transitive (transitionLabelLE V) := by
  intro a b c hab hbc
  exact ⟨le_trans hab.1 hbc.1,
    V.trans hab.2.1 hbc.2.1,
    le_trans hab.2.2 hbc.2.2⟩

instance transitionLabelIsPreorder (V : WSVAS d) :
    IsPreorder (TransitionLabel V) (transitionLabelLE V) where
  refl := transitionLabelLE_refl V
  trans := fun _ _ _ hab hbc => transitionLabelLE_trans V hab hbc

/-! ## Paths and runs -/

/--
An endpoint-indexed list of valid transitions.

The indices record the first and last configurations. A `nil` path has
zero transitions and one configuration.
-/
inductive WPath (V : WSVAS d) : NVec d → NVec d → Type where
  | nil (c : NVec d) : WPath V c c
  | cons {a b c : NVec d}
      (transition : V.Transition)
      (step :
        BvasReach.toZ b =
          BvasReach.toZ a + V.action transition)
      (tail : WPath V b c) :
      WPath V a c

namespace WPath

variable {V : WSVAS d}
variable {a b c e : NVec d}

def encode {a b : NVec d}
    (p : WPath V a b) : List (TransitionLabel V) :=
  match p with
  | .nil _ => []
  | @WPath.cons _ _ x y _ t _ tail =>
      (x, t, y) :: encode tail

@[simp]
theorem encode_nil (c : NVec d) :
    (WPath.nil (V := V) c).encode = [] := rfl

@[simp]
theorem encode_cons
    (t : V.Transition)
    (h : BvasReach.toZ b = BvasReach.toZ a + V.action t)
    (p : WPath V b c) :
    (WPath.cons t h p).encode = (a, t, b) :: p.encode := rfl

def length (p : WPath V a b) : ℕ :=
  p.encode.length

/-- Translate every configuration by the same natural vector. -/
def raise {a b : NVec d}
    (p : WPath V a b) (x : NVec d) :
    WPath V (a + x) (b + x) :=
  match p with
  | .nil c => .nil (c + x)
  | .cons t h tail =>
      .cons t (unary_raise_eq h x) (raise tail x)

/-- Concatenation at a common indexed endpoint. -/
def append {a b c : NVec d}
    (p : WPath V a b) (q : WPath V b c) :
    WPath V a c :=
  match p with
  | .nil _ => q
  | .cons t h tail => .cons t h (append tail q)

/-- Concatenation when the common endpoint is given by an equality. -/
def appendEq
    (p : WPath V a b) (q : WPath V c e)
    (h : b = c) : WPath V a e := by
  subst c
  exact p.append q

@[simp]
theorem encode_append
    (p : WPath V a b) (q : WPath V b c) :
    (p.append q).encode = p.encode ++ q.encode := by
  induction p with
  | nil =>
      rfl
  | cons t h tail ih =>
      simp only [append, encode_cons, List.cons_append, ih]

@[simp]
theorem encode_appendEq
    (p : WPath V a b) (q : WPath V c e)
    (h : b = c) :
    (p.appendEq q h).encode = p.encode ++ q.encode := by
  subst c
  exact encode_append p q

@[simp]
theorem length_append
    (p : WPath V a b) (q : WPath V b c) :
    (p.append q).length = p.length + q.length := by
  simp only [length, encode_append, List.length_append]

/-- Embedding of paths, including the two endpoint conditions. -/
def Emb
    {a b c e : NVec d}
    (p : WPath V a b) (q : WPath V c e) : Prop :=
  a ≤ c ∧ b ≤ e ∧
    ListEmbedding (transitionLabelLE V) p.encode q.encode

theorem emb_refl (p : WPath V a b) :
    Emb p p :=
  ⟨le_rfl, le_rfl,
    ListEmbedding.refl (transitionLabelLE_refl V) p.encode⟩

theorem emb_trans
    {a₀ a₁ b₀ b₁ c₀ c₁ : NVec d}
    {p : WPath V a₀ a₁}
    {q : WPath V b₀ b₁}
    {r : WPath V c₀ c₁}
    (hpq : Emb p q) (hqr : Emb q r) :
    Emb p r :=
  ⟨le_trans hpq.1 hqr.1,
    le_trans hpq.2.1 hqr.2.1,
    ListEmbedding.trans (transitionLabelLE_trans V)
      hpq.2.2 hqr.2.2⟩

theorem encode_raise_embedding
    (p : WPath V a b) (x : NVec d) :
    ListEmbedding (transitionLabelLE V)
      p.encode (p.raise x).encode := by
  induction p with
  | nil c =>
      exact .nil []
  | @cons a b c t h tail ih =>
      exact .cons
        ⟨wsv_le_add_right a x, V.refl t, wsv_le_add_right b x⟩
        ih

theorem emb_raise (p : WPath V a b) (x : NVec d) :
    Emb p (p.raise x) :=
  ⟨wsv_le_add_right a x, wsv_le_add_right b x,
    encode_raise_embedding p x⟩

theorem emb_append
    {a₀ a₁ a₂ b₀ b₁ b₂ : NVec d}
    {p₀ : WPath V a₀ a₁} {p₁ : WPath V a₁ a₂}
    {q₀ : WPath V b₀ b₁} {q₁ : WPath V b₁ b₂}
    (h₀ : Emb p₀ q₀) (h₁ : Emb p₁ q₁) :
    Emb (p₀.append p₁) (q₀.append q₁) := by
  refine ⟨h₀.1, h₁.2.1, ?_⟩
  rw [encode_append, encode_append]
  exact ListEmbedding.append h₀.2.2 h₁.2.2

/--
The one-separator form of Corollary C.3. Iterating this lemma gives
the statement with any finite number of separating transitions.
-/
theorem emb_bridge
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : NVec d}
    (p₀ : WPath V a₀ a₁) (p₁ : WPath V a₂ a₃)
    (q₀ : WPath V b₀ b₁) (q₁ : WPath V b₂ b₃)
    (u v : V.Transition)
    (hu : BvasReach.toZ a₂ = BvasReach.toZ a₁ + V.action u)
    (hv : BvasReach.toZ b₂ = BvasReach.toZ b₁ + V.action v)
    (h₀ : Emb p₀ q₀) (h₁ : Emb p₁ q₁)
    (huv : V.le u v) :
    Emb
      (p₀.append (.cons u hu p₁))
      (q₀.append (.cons v hv q₁)) := by
  refine ⟨h₀.1, h₁.2.1, ?_⟩
  rw [encode_append, encode_append]
  exact ListEmbedding.append h₀.2.2
    (.cons ⟨h₀.2.1, huv, h₁.1⟩ h₁.2.2)

end WPath

/-- A run is a path packaged with its endpoints. -/
structure WRun (V : WSVAS d) where
  src : NVec d
  tgt : NVec d
  path : WPath V src tgt

namespace WRun

variable {V : WSVAS d}

def ofPath {a b : NVec d} (p : WPath V a b) : WRun V :=
  ⟨a, b, p⟩

def nil (c : NVec d) : WRun V :=
  ofPath (.nil c)

def encode (ρ : WRun V) : List (TransitionLabel V) :=
  ρ.path.encode

def length (ρ : WRun V) : ℕ :=
  ρ.encode.length

def dirZ (ρ : WRun V) : ZVec d × ZVec d :=
  (BvasReach.toZ ρ.src, BvasReach.toZ ρ.tgt)

def raise (ρ : WRun V) (x : NVec d) : WRun V :=
  ofPath (ρ.path.raise x)

def append (ρ σ : WRun V) (h : ρ.tgt = σ.src) : WRun V :=
  ofPath (ρ.path.appendEq σ.path h)

def prepend
    (a : NVec d) (t : V.Transition) (ρ : WRun V)
    (h : BvasReach.toZ ρ.src = BvasReach.toZ a + V.action t) :
    WRun V :=
  ofPath (.cons t h ρ.path)

def single
    (a b : NVec d) (t : V.Transition)
    (h : BvasReach.toZ b = BvasReach.toZ a + V.action t) :
    WRun V :=
  ofPath (.cons t h (.nil b))

/-- Join two runs with one transition. -/
def bridge
    (ρ σ : WRun V) (t : V.Transition)
    (h : BvasReach.toZ σ.src =
      BvasReach.toZ ρ.tgt + V.action t) :
    WRun V :=
  ofPath (ρ.path.append (.cons t h σ.path))

@[simp]
theorem src_nil (c : NVec d) :
    (nil (V := V) c).src = c := rfl

@[simp]
theorem tgt_nil (c : NVec d) :
    (nil (V := V) c).tgt = c := rfl

@[simp]
theorem encode_nil (c : NVec d) :
    (nil (V := V) c).encode = [] := rfl

@[simp]
theorem length_nil (c : NVec d) :
    (nil (V := V) c).length = 0 := rfl

@[simp]
theorem src_raise (ρ : WRun V) (x : NVec d) :
    (ρ.raise x).src = ρ.src + x := rfl

@[simp]
theorem tgt_raise (ρ : WRun V) (x : NVec d) :
    (ρ.raise x).tgt = ρ.tgt + x := rfl

@[simp]
theorem dirZ_raise (ρ : WRun V) (x : NVec d) :
    (ρ.raise x).dirZ =
      ρ.dirZ + (BvasReach.toZ x, BvasReach.toZ x) := by
  apply Prod.ext
  · exact toZ_add ρ.src x
  · exact toZ_add ρ.tgt x

@[simp]
theorem src_append
    (ρ σ : WRun V) (h : ρ.tgt = σ.src) :
    (ρ.append σ h).src = ρ.src := rfl

@[simp]
theorem tgt_append
    (ρ σ : WRun V) (h : ρ.tgt = σ.src) :
    (ρ.append σ h).tgt = σ.tgt := rfl

@[simp]
theorem encode_append
    (ρ σ : WRun V) (h : ρ.tgt = σ.src) :
    (ρ.append σ h).encode = ρ.encode ++ σ.encode :=
  WPath.encode_appendEq ρ.path σ.path h

@[simp]
theorem length_append
    (ρ σ : WRun V) (h : ρ.tgt = σ.src) :
    (ρ.append σ h).length = ρ.length + σ.length := by
  simp only [length, encode_append, List.length_append]

@[simp]
theorem encode_prepend
    (a : NVec d) (t : V.Transition) (ρ : WRun V)
    (h : BvasReach.toZ ρ.src = BvasReach.toZ a + V.action t) :
    (prepend a t ρ h).encode =
      (a, t, ρ.src) :: ρ.encode := rfl

@[simp]
theorem encode_bridge
    (ρ σ : WRun V) (t : V.Transition)
    (h : BvasReach.toZ σ.src =
      BvasReach.toZ ρ.tgt + V.action t) :
    (bridge ρ σ t h).encode =
      ρ.encode ++ (ρ.tgt, t, σ.src) :: σ.encode :=
  WPath.encode_append ρ.path (.cons t h σ.path)

theorem dirZ_le_iff (ρ σ : WRun V) :
    ρ.dirZ ≤ σ.dirZ ↔ ρ.src ≤ σ.src ∧ ρ.tgt ≤ σ.tgt := by
  change
    (BvasReach.toZ ρ.src ≤ BvasReach.toZ σ.src ∧
      BvasReach.toZ ρ.tgt ≤ BvasReach.toZ σ.tgt) ↔ _
  rw [wsv_toZ_le_iff, wsv_toZ_le_iff]

end WRun

/--
Run embedding, expressed by the endpoint and subsequence conditions
of Lemma C.1.

The gap-decomposition interpretation is proved below, rather than
assumed as an additional property.
-/
def WRunEmb {V : WSVAS d} (ρ σ : WRun V) : Prop :=
  WPath.Emb ρ.path σ.path

variable {V : WSVAS d}

theorem wrunEmb_iff_subsequence (ρ σ : WRun V) :
    WRunEmb ρ σ ↔
      ρ.dirZ ≤ σ.dirZ ∧
      ListEmbedding (transitionLabelLE V) ρ.encode σ.encode := by
  constructor
  · intro h
    exact ⟨(WRun.dirZ_le_iff ρ σ).2 ⟨h.1, h.2.1⟩, h.2.2⟩
  · rintro ⟨hdir, hlist⟩
    obtain ⟨hsrc, htgt⟩ := (WRun.dirZ_le_iff ρ σ).1 hdir
    exact ⟨hsrc, htgt, hlist⟩

theorem wrunEmb_iff_sublistForall₂ (ρ σ : WRun V) :
    WRunEmb ρ σ ↔
      ρ.dirZ ≤ σ.dirZ ∧
      List.SublistForall₂ (transitionLabelLE V) ρ.encode σ.encode := by
  rw [wrunEmb_iff_subsequence, ListEmbedding.iff_sublistForall₂]

theorem wrunEmb_refl (ρ : WRun V) :
    WRunEmb ρ ρ :=
  WPath.emb_refl ρ.path

theorem wrunEmb_trans {ρ σ τ : WRun V}
    (hρσ : WRunEmb ρ σ) (hστ : WRunEmb σ τ) :
    WRunEmb ρ τ :=
  WPath.emb_trans hρσ hστ

instance wrunEmbIsPreorder :
    IsPreorder (WRun V) WRunEmb where
  refl := wrunEmb_refl
  trans := fun _ _ _ h₁ h₂ => wrunEmb_trans h₁ h₂

theorem wrunEmb_src_le {ρ σ : WRun V} (h : WRunEmb ρ σ) :
    ρ.src ≤ σ.src :=
  h.1

theorem wrunEmb_tgt_le {ρ σ : WRun V} (h : WRunEmb ρ σ) :
    ρ.tgt ≤ σ.tgt :=
  h.2.1

theorem wrunEmb_dirZ_le {ρ σ : WRun V} (h : WRunEmb ρ σ) :
    ρ.dirZ ≤ σ.dirZ :=
  (WRun.dirZ_le_iff ρ σ).2 ⟨h.1, h.2.1⟩

theorem wrunEmb_raise (ρ : WRun V) (x : NVec d) :
    WRunEmb ρ (ρ.raise x) :=
  WPath.emb_raise ρ.path x

theorem wrunEmb_append
    {ρ₀ ρ₁ σ₀ σ₁ : WRun V}
    (h₀ : WRunEmb ρ₀ σ₀) (h₁ : WRunEmb ρ₁ σ₁)
    (hρ : ρ₀.tgt = ρ₁.src) (hσ : σ₀.tgt = σ₁.src) :
    WRunEmb (ρ₀.append ρ₁ hρ) (σ₀.append σ₁ hσ) := by
  refine ⟨h₀.1, h₁.2.1, ?_⟩
  change ListEmbedding (transitionLabelLE V)
    (ρ₀.append ρ₁ hρ).encode (σ₀.append σ₁ hσ).encode
  rw [WRun.encode_append, WRun.encode_append]
  exact ListEmbedding.append h₀.2.2 h₁.2.2

/-- Corollary C.3 with one separating transition. -/
theorem wrunEmb_bridge
    {ρ₀ ρ₁ σ₀ σ₁ : WRun V}
    (u v : V.Transition)
    (hu : BvasReach.toZ ρ₁.src =
      BvasReach.toZ ρ₀.tgt + V.action u)
    (hv : BvasReach.toZ σ₁.src =
      BvasReach.toZ σ₀.tgt + V.action v)
    (h₀ : WRunEmb ρ₀ σ₀) (h₁ : WRunEmb ρ₁ σ₁)
    (huv : V.le u v) :
    WRunEmb (ρ₀.bridge ρ₁ u hu) (σ₀.bridge σ₁ v hv) :=
  WPath.emb_bridge ρ₀.path ρ₁.path σ₀.path σ₁.path
    u v hu hv h₀ h₁ huv

/-! ## Decomposition along an embedding -/

namespace WPath

variable {a b : NVec d}

/--
Locate the first matched occurrence in a path.

The prefix and suffix are actual valid paths. Thus an arbitrary split
of the encoding has been turned into a semantic run decomposition.
-/
theorem split_first
    (p : WPath V a b)
    {label : TransitionLabel V}
    {rest : List (TransitionLabel V)}
    (h :
      ListEmbedding (transitionLabelLE V)
        (label :: rest) p.encode) :
    ∃ (x y : NVec d) (u : V.Transition)
      (p₀ : WPath V a x) (p₁ : WPath V y b),
      BvasReach.toZ y = BvasReach.toZ x + V.action u ∧
      p.encode = p₀.encode ++ (x, u, y) :: p₁.encode ∧
      transitionLabelLE V label (x, u, y) ∧
      ListEmbedding (transitionLabelLE V) rest p₁.encode := by
  revert h
  induction p with
  | nil a =>
      intro h
      change ListEmbedding (transitionLabelLE V) (label :: rest) [] at h
      cases h
  | @cons a m b u hu tail ih =>
      intro h
      change ListEmbedding (transitionLabelLE V)
        (label :: rest) ((a, u, m) :: tail.encode) at h
      cases h with
      | skip h =>
          obtain ⟨x, y, v, p₀, p₁, hv, heq, hlabel, hrest⟩ := ih h
          refine ⟨x, y, v, .cons u hu p₀, p₁,
            hv, ?_, hlabel, hrest⟩
          change (a, u, m) :: tail.encode =
            (a, u, m) :: (p₀.encode ++ (x, v, y) :: p₁.encode)
          exact congrArg (List.cons (a, u, m)) heq
      | cons hlabel hrest =>
          exact ⟨a, m, u, .nil a, tail,
            hu, rfl, hlabel, hrest⟩

/--
For a zero-transition base run, the single gap is the entire larger
run. There are still two endpoint conditions.
-/
theorem emb_nil_iff
    (c : NVec d) (q : WPath V a b) :
    Emb (.nil c) q ↔ c ≤ a ∧ c ≤ b := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨ha, hb⟩
    exact ⟨ha, hb, .nil q.encode⟩

/--
Recursive form of the paper's gap decomposition.

The prefix `q₀` is the first gap. Its endpoints dominate `a`.
The selected transition dominates `u`. The suffix recursively embeds
the tail of the smaller run, so its source dominates `b`.

Together with `emb_nil_iff`, this is exactly the decomposition
`σ₀ u₁ σ₁ ... uₖ σₖ` from §5.1.
-/
theorem emb_cons_iff
    {a b c s t : NVec d}
    (u : V.Transition)
    (hu : BvasReach.toZ b = BvasReach.toZ a + V.action u)
    (p : WPath V b c) (q : WPath V s t) :
    Emb (.cons u hu p) q ↔
      a ≤ s ∧
      ∃ (x y : NVec d) (v : V.Transition)
        (q₀ : WPath V s x) (q₁ : WPath V y t),
        BvasReach.toZ y = BvasReach.toZ x + V.action v ∧
        q.encode = q₀.encode ++ (x, v, y) :: q₁.encode ∧
        a ≤ x ∧ V.le u v ∧ Emb p q₁ := by
  constructor
  · intro h
    obtain ⟨x, y, v, q₀, q₁, hv, heq, hlabel, hrest⟩ :=
      split_first q h.2.2
    exact ⟨h.1, x, y, v, q₀, q₁, hv, heq,
      hlabel.1, hlabel.2.1,
      ⟨hlabel.2.2, h.2.1, hrest⟩⟩
  · rintro ⟨has, x, y, v, q₀, q₁, hv, heq, hax, huv, hp⟩
    refine ⟨has, hp.2.1, ?_⟩
    rw [heq]
    exact ListEmbedding.prepend q₀.encode
      (.cons ⟨hax, huv, hp.1⟩ hp.2.2)

end WPath

theorem wrunEmb_nil_iff (c : NVec d) (σ : WRun V) :
    WRunEmb (WRun.nil c) σ ↔ c ≤ σ.src ∧ c ≤ σ.tgt :=
  WPath.emb_nil_iff c σ.path

theorem wrunEmb_prepend_iff
    (a : NVec d) (u : V.Transition) (ρ σ : WRun V)
    (hu : BvasReach.toZ ρ.src =
      BvasReach.toZ a + V.action u) :
    WRunEmb (WRun.prepend a u ρ hu) σ ↔
      a ≤ σ.src ∧
      ∃ (x y : NVec d) (v : V.Transition)
        (q₀ : WPath V σ.src x) (q₁ : WPath V y σ.tgt),
        BvasReach.toZ y = BvasReach.toZ x + V.action v ∧
        σ.encode = q₀.encode ++ (x, v, y) :: q₁.encode ∧
        a ≤ x ∧ V.le u v ∧ WPath.Emb ρ.path q₁ :=
  WPath.emb_cons_iff u hu ρ.path σ.path

/-! ## Dickson, products, and Higman -/

/--
Turn a global well-quasi-order into the set-based interface used by
Mathlib's Higman theorem.
-/
private theorem wsv_univ_pwo
    {α : Type*} {r : α → α → Prop}
    (h : WellQuasiOrdered r) :
    (Set.univ : Set α).PartiallyWellOrderedOn r := by
  -- CHECK: namespace of `partiallyWellOrderedOn_iff_exists_lt`.
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro f hf
  exact h f

/--
Product closure, proved using an increasing subsequence in the first
coordinate and an increasing pair in the second.

Only the first relation needs its preorder instance for the subsequence
interface. We use this lemma with natural-vector or transition orders.
-/
private theorem wsv_wqo_prod
    {α β : Type*}
    {r : α → α → Prop} {s : β → β → Prop}
    [IsPreorder α r]
    (hr : WellQuasiOrdered r) (hs : WellQuasiOrdered s) :
    WellQuasiOrdered
      (fun a b : α × β => r a.1 b.1 ∧ s a.2 b.2) := by
  intro f
  -- CHECK: the explicit sequence argument is named `f`.
  obtain ⟨g, hg⟩ :=
    (wsv_univ_pwo hr).exists_monotone_subseq
      (f := fun n => (f n).1)
      (fun _ => Set.mem_univ _)
  obtain ⟨i, j, hij, hsij⟩ := hs (fun n => (f (g n)).2)
  exact ⟨g i, g j, g.lt_iff_lt.2 hij,
    hg i j (Nat.le_of_lt hij), hsij⟩

private theorem wsv_nvec_wqo :
    WellQuasiOrdered ((· ≤ ·) : NVec d → NVec d → Prop) := by
  -- CHECK: depending on the pin, `Pi.wellQuasiOrderedLE` is either
  -- the relation theorem or the `WellQuasiOrderedLE` instance.
  -- CHECK: the class projection in the instance form is `wqo`;
  -- the alternative theorem name is `wellQuasiOrdered_le`.
  first
  | exact Pi.wellQuasiOrderedLE
  | exact (Pi.wellQuasiOrderedLE :
      WellQuasiOrderedLE (NVec d)).wqo
  | letI : WellQuasiOrderedLE (NVec d) := Pi.wellQuasiOrderedLE
    exact wellQuasiOrdered_le

theorem transitionLabel_wqo (V : WSVAS d) :
    WellQuasiOrdered (transitionLabelLE V) := by
  exact wsv_wqo_prod (wsv_nvec_wqo (d := d))
    (wsv_wqo_prod V.wqo (wsv_nvec_wqo (d := d)))

theorem transitionWord_wqo (V : WSVAS d) :
    WellQuasiOrdered
      (ListEmbedding (transitionLabelLE V)) := by
  have hlabels :
      (Set.univ : Set (TransitionLabel V)).PartiallyWellOrderedOn
        (transitionLabelLE V) :=
    wsv_univ_pwo (transitionLabel_wqo V)
  have hwords :
      Set.PartiallyWellOrderedOn
        {l : List (TransitionLabel V) |
          ∀ x, x ∈ l → x ∈ (Set.univ : Set (TransitionLabel V))}
        (List.SublistForall₂ (transitionLabelLE V)) :=
    Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
      (transitionLabelLE V) hlabels
  -- CHECK: namespace of `partiallyWellOrderedOn_iff_exists_lt`.
  rw [Set.partiallyWellOrderedOn_iff_exists_lt] at hwords
  intro f
  obtain ⟨i, j, hij, hsub⟩ :=
    hwords f (fun _ _ _ => Set.mem_univ _)
  exact ⟨i, j, hij, ListEmbedding.iff_sublistForall₂.2 hsub⟩

/-- Corollary C.2: run embedding is a well-quasi-order. -/
theorem wrunEmb_wqo :
    WellQuasiOrdered (@WRunEmb d V) := by
  have hp :
      WellQuasiOrdered
        (fun a b :
          NVec d × NVec d × List (TransitionLabel V) =>
          a.1 ≤ b.1 ∧
          a.2.1 ≤ b.2.1 ∧
          ListEmbedding (transitionLabelLE V) a.2.2 b.2.2) :=
    wsv_wqo_prod (wsv_nvec_wqo (d := d))
      (wsv_wqo_prod (wsv_nvec_wqo (d := d))
        (transitionWord_wqo V))
  intro f
  obtain ⟨i, j, hij, h⟩ :=
    hp (fun n => ((f n).src, (f n).tgt, (f n).encode))
  exact ⟨i, j, hij, h⟩

/-! ## Amalgamating gaps -/

namespace WPath

/--
Amalgamate two gaps whose endpoints dominate the same configuration.

The construction is exactly the two translated runs in Appendix C:
first translate `p` by `b₀ - c`, then translate `q` by `a₁ - c`.
The shared endpoint equality is proved in natural vectors, so neither
translation introduces a negative configuration.
-/
theorem gap_amalgamation
    (c : NVec d)
    {a₀ a₁ b₀ b₁ : NVec d}
    (p : WPath V a₀ a₁) (q : WPath V b₀ b₁)
    (ha₀ : c ≤ a₀) (ha₁ : c ≤ a₁)
    (hb₀ : c ≤ b₀) (hb₁ : c ≤ b₁) :
    ∃ (s t : NVec d) (r : WPath V s t),
      Emb p r ∧ Emb q r ∧
      BvasReach.toZ c + BvasReach.toZ s =
        BvasReach.toZ a₀ + BvasReach.toZ b₀ ∧
      BvasReach.toZ c + BvasReach.toZ t =
        BvasReach.toZ a₁ + BvasReach.toZ b₁ := by
  have hjoin :
      a₁ + (b₀ - c) = b₀ + (a₁ - c) :=
    wsv_add_sub_comm ha₁ hb₀
  let r : WPath V (a₀ + (b₀ - c)) (b₁ + (a₁ - c)) :=
    (p.raise (b₀ - c)).appendEq (q.raise (a₁ - c)) hjoin
  have hr :
      r.encode =
        (p.raise (b₀ - c)).encode ++
          (q.raise (a₁ - c)).encode :=
    encode_appendEq (p.raise (b₀ - c)) (q.raise (a₁ - c)) hjoin

  have hpr : Emb p r := by
    refine ⟨wsv_le_add_right a₀ (b₀ - c), ?_, ?_⟩
    · intro i
      have hi : c i ≤ b₁ i := hb₁ i
      change a₁ i ≤ b₁ i + (a₁ i - c i)
      omega
    · rw [hr]
      exact ListEmbedding.suffix
        (encode_raise_embedding p (b₀ - c))
        (q.raise (a₁ - c)).encode

  have hqr : Emb q r := by
    refine ⟨?_, wsv_le_add_right b₁ (a₁ - c), ?_⟩
    · intro i
      have hi : c i ≤ a₀ i := ha₀ i
      change b₀ i ≤ a₀ i + (b₀ i - c i)
      omega
    · rw [hr]
      exact ListEmbedding.prepend
        (p.raise (b₀ - c)).encode
        (encode_raise_embedding q (a₁ - c))

  refine ⟨a₀ + (b₀ - c), b₁ + (a₁ - c), r,
    hpr, hqr, ?_, ?_⟩
  · rw [wsv_toZ_add_sub a₀ hb₀]
    abel
  · rw [wsv_toZ_add_sub b₁ ha₁]
    abel

/-! ## Appendix C amalgamation -/

/--
Endpoint-indexed form of Lemma C.4.

Induction is on the smaller path. Each inductive step:
* splits off the first matched transition in both larger paths;
* amalgamates their preceding gaps by translation and concatenation;
* recursively amalgamates their tails;
* uses the transition diamond to connect the resulting two paths.
-/
theorem amalgamation
    {x y : NVec d} (p : WPath V x y) :
    ∀ {a₀ a₁ b₀ b₁ : NVec d}
      (α : WPath V a₀ a₁) (β : WPath V b₀ b₁),
      Emb p α → Emb p β →
      ∃ (s t : NVec d) (σ : WPath V s t),
        Emb α σ ∧ Emb β σ ∧
        BvasReach.toZ x + BvasReach.toZ s =
          BvasReach.toZ a₀ + BvasReach.toZ b₀ ∧
        BvasReach.toZ y + BvasReach.toZ t =
          BvasReach.toZ a₁ + BvasReach.toZ b₁ := by
  induction p with
  | nil c =>
      intro a₀ a₁ b₀ b₁ α β hα hβ
      exact gap_amalgamation c α β
        hα.1 hα.2.1 hβ.1 hβ.2.1

  | @cons x y z u hu tail ih =>
      intro a₀ a₁ b₀ b₁ α β hα hβ

      obtain ⟨ax, ay, v, α₀, α₁,
        hv, hαencode, hαlabel, hαrest⟩ :=
        split_first α hα.2.2
      obtain ⟨bx, by_, w, β₀, β₁,
        hw, hβencode, hβlabel, hβrest⟩ :=
        split_first β hβ.2.2

      have htailα : Emb tail α₁ :=
        ⟨hαlabel.2.2, hα.2.1, hαrest⟩
      have htailβ : Emb tail β₁ :=
        ⟨hβlabel.2.2, hβ.2.1, hβrest⟩

      obtain ⟨s₀, t₀, σ₀, hα₀, hβ₀, hsrc₀, htgt₀⟩ :=
        gap_amalgamation x α₀ β₀
          hα.1 hαlabel.1 hβ.1 hβlabel.1

      obtain ⟨s₁, t₁, σ₁, hα₁, hβ₁, hsrc₁, htgt₁⟩ :=
        ih α₁ β₁ htailα htailβ

      obtain ⟨u', hvu', hwu', hdiamond⟩ :=
        V.action_diamond u v w hαlabel.2.1 hβlabel.2.1

      have hstep :
          BvasReach.toZ s₁ =
            BvasReach.toZ t₀ + V.action u' := by
        funext i
        have hgap := congrFun htgt₀ i
        have htail := congrFun hsrc₁ i
        have hbase := congrFun hu i
        have ha := congrFun hv i
        have hb := congrFun hw i
        have hd := congrFun hdiamond i
        simp only [Pi.add_apply] at hgap htail hbase ha hb hd ⊢
        omega

      let σ : WPath V s₀ t₁ :=
        σ₀.append (.cons u' hstep σ₁)

      have hασ : Emb α σ := by
        refine ⟨hα₀.1, hα₁.2.1, ?_⟩
        change ListEmbedding (transitionLabelLE V)
          α.encode (σ₀.append (.cons u' hstep σ₁)).encode
        rw [hαencode, encode_append]
        exact ListEmbedding.append hα₀.2.2
          (.cons ⟨hα₀.2.1, hvu', hα₁.1⟩ hα₁.2.2)

      have hβσ : Emb β σ := by
        refine ⟨hβ₀.1, hβ₁.2.1, ?_⟩
        change ListEmbedding (transitionLabelLE V)
          β.encode (σ₀.append (.cons u' hstep σ₁)).encode
        rw [hβencode, encode_append]
        exact ListEmbedding.append hβ₀.2.2
          (.cons ⟨hβ₀.2.1, hwu', hβ₁.1⟩ hβ₁.2.2)

      exact ⟨s₀, t₁, σ, hασ, hβσ, hsrc₀, htgt₁⟩

end WPath

/-- Lemma C.4, equivalently the amalgamation part of Lemma 5.2. -/
theorem wrun_amalgamation
    {ρ α β : WRun V}
    (hρα : WRunEmb ρ α)
    (hρβ : WRunEmb ρ β) :
    ∃ σ, WRunEmb α σ ∧ WRunEmb β σ ∧
      ρ.dirZ + σ.dirZ = α.dirZ + β.dirZ := by
  obtain ⟨s, t, p, hα, hβ, hsrc, htgt⟩ :=
    WPath.amalgamation ρ.path α.path β.path hρα hρβ
  refine ⟨WRun.ofPath p, hα, hβ, ?_⟩
  apply Prod.ext
  · exact hsrc
  · exact htgt

/-- The direction map itself has the additive diamond property. -/
theorem wrun_dirZ_diamond :
    Diamond (@WRunEmb d V) WRun.dirZ := by
  intro ρ α β hρα hρβ
  exact wrun_amalgamation hρα hρβ

/--
Lemma 5.2.

The preorder laws are also available as `wrunEmbIsPreorder`, and the
direction map is monotone by `wrunEmb_dirZ_le`.
-/
theorem wrun_lemma_5_2 :
    WellQuasiOrdered (@WRunEmb d V) ∧
      Diamond (@WRunEmb d V) WRun.dirZ :=
  ⟨wrunEmb_wqo, wrun_dirZ_diamond⟩

/-! ## Pumping -/

/--
Corollary 5.3.

At multiplicity one, take `σ`. Each subsequent copy is obtained by
amalgamating `σ` and the previously constructed run over the common
base `ρ`.
-/
theorem wrun_pump
    {ρ σ : WRun V}
    (h : WRunEmb ρ σ)
    (r : ℕ) (hr : 0 < r) :
    ∃ τ, WRunEmb σ τ ∧
      τ.dirZ = ρ.dirZ + r • (σ.dirZ - ρ.dirZ) := by
  have aux :
      ∀ n : ℕ, ∃ τ, WRunEmb σ τ ∧
        τ.dirZ = ρ.dirZ + (n + 1) • (σ.dirZ - ρ.dirZ) := by
    intro n
    induction n with
    | zero =>
        refine ⟨σ, wrunEmb_refl σ, ?_⟩
        simp only [zero_add, one_nsmul]
        abel
    | succ n ih =>
        obtain ⟨τ, hστ, hτ⟩ := ih
        have hρτ : WRunEmb ρ τ := wrunEmb_trans h hστ
        obtain ⟨υ, hσυ, hτυ, hsum⟩ :=
          wrun_amalgamation h hρτ
        have hυ :
            υ.dirZ = σ.dirZ + τ.dirZ - ρ.dirZ := by
          calc
            υ.dirZ =
                (ρ.dirZ + υ.dirZ) - ρ.dirZ := by abel
            _ = (σ.dirZ + τ.dirZ) - ρ.dirZ := by rw [hsum]
        refine ⟨υ, hσυ, ?_⟩
        rw [hυ, hτ]
        simp only [Nat.succ_eq_add_one, add_nsmul, one_nsmul]
        abel

  obtain ⟨n, hn⟩ : ∃ n : ℕ, r = n + 1 :=
    ⟨r - 1, by omega⟩
  subst r
  exact aux n

/-- Corollary 5.3 with its paper numbering. -/
theorem wrun_corollary_5_3
    {ρ σ : WRun V}
    (h : WRunEmb ρ σ)
    (r : ℕ) (hr : 0 < r) :
    ∃ τ, WRunEmb σ τ ∧
      τ.dirZ = ρ.dirZ + r • (σ.dirZ - ρ.dirZ) :=
  wrun_pump h r hr

end BvasReach.M4
