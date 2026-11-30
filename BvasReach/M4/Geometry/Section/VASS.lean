import BvasReach.M4.Geometry.VAS
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Finite-control sections and the constructions of Lemma 5.1

arXiv:2609.15869, §5, and `docs/M4.6-plan.md` §§2, 4.
State types are finite and can retain product and disjoint-union structure.
-/

namespace BvasReach.M4

structure VASSEdge (Q : Type) (n : ℕ) where
  src : Q
  effect : ZVec n
  dst : Q

structure VASS (Q : Type) (n : ℕ) where
  states : Fintype Q
  init : List (Q × NVec n)
  edges : List (VASSEdge Q n)

namespace VASS

variable {Q : Type} {n d e : ℕ}

def Step (V : VASS Q n) (s t : Q × NVec n) : Prop :=
  ∃ a ∈ V.edges, a.src = s.1 ∧ a.dst = t.1 ∧
    natToInt t.2 = natToInt s.2 + a.effect

def CanReach (V : VASS Q n) : (Q × NVec n) → (Q × NVec n) → Prop :=
  Relation.ReflTransGen V.Step

def ReachSet (V : VASS Q n) : Set (Q × NVec n) :=
  {t | ∃ s ∈ V.init, V.CanReach s t}

def slice (V : VASS Q (d + e)) (q : Q) : Set (NVec d) :=
  {x | (q, Fin.append x (0 : NVec e)) ∈ V.ReachSet}

private noncomputable def enumerate (A : Type) [Fintype A] : List A :=
  List.ofFn (Fintype.equivFin A).symm

/-- Three counter blocks: output, entire left copy, entire right copy. -/
def blocks {A : Type} {m : ℕ} (x : Fin d → A) (u v : Fin m → A) :
    Fin (d + (m + m)) → A :=
  Fin.append x (Fin.append u v)

private def unitZ {m : ℕ} (i : Fin m) : ZVec m :=
  fun j => if j = i then 1 else 0

abbrev CopySpace (d e : ℕ) := (d + e) + (d + e)

abbrev DeltaState (Q : Type) := Option (Option (Q × Q))

def pairState (p q : Q) : DeltaState Q := some (some (p, q))
def transferState (Q : Type) : DeltaState Q := some none
def deltaOut (Q : Type) : DeltaState Q := none

/-- Binary `δ[V]`. The only transitions that touch a child's hidden
coordinates are that child's own simulation transitions. -/
noncomputable def binaryDelta (V : VASS Q (d + e)) (out : Q) (r : ZVec d) :
    VASS (DeltaState Q) (d + CopySpace d e) := by
  letI : Fintype Q := V.states
  let qs := enumerate Q
  let init := V.init.flatMap fun s => V.init.map fun t =>
    (pairState s.1 t.1, blocks (0 : NVec d) s.2 t.2)
  let left : List (VASSEdge (DeltaState Q) (d + CopySpace d e)) :=
    qs.flatMap fun q => V.edges.map fun a =>
      ⟨pairState a.src q, blocks 0 a.effect 0, pairState a.dst q⟩
  let right : List (VASSEdge (DeltaState Q) (d + CopySpace d e)) :=
    qs.flatMap fun p => V.edges.map fun a =>
      ⟨pairState p a.src, blocks 0 0 a.effect, pairState p a.dst⟩
  let loops : List (VASSEdge (DeltaState Q) (d + CopySpace d e)) :=
    (enumerate (Fin d)).flatMap fun i =>
      let take : ZVec (d + e) := Fin.append (-unitZ i) (0 : ZVec e)
      [⟨transferState Q, blocks (unitZ i) take 0, transferState Q⟩,
       ⟨transferState Q, blocks (unitZ i) 0 take, transferState Q⟩]
  exact
    { states := inferInstance
      init := init
      edges := left ++ right ++
        [⟨pairState out out, 0, transferState Q⟩] ++ loops ++
        [⟨transferState Q, blocks r 0 0, deltaOut Q⟩] }

private theorem binaryPair_append_eq {m k : ℕ} {A : Type}
    {a c : Fin m → A} {b f : Fin k → A} :
    Fin.append a b = Fin.append c f ↔ a = c ∧ b = f := by
  constructor
  · intro h
    constructor
    · funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd k i)
    · funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd m i)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem binaryPair_split {m : ℕ} (w : NVec (d + (m + m))) :
    ∃ x : NVec d, ∃ u v : NVec m, w = blocks x u v := by
  have splitVec {a b : ℕ} (z : NVec (a + b)) :
      ∃ l : NVec a, ∃ t : NVec b, z = Fin.append l t := by
    -- CHECK: Fin.append_castAdd_natAdd
    exact ⟨_, _, (Fin.append_castAdd_natAdd (f := z)).symm⟩
  obtain ⟨x, z, hz⟩ := splitVec (a := d) (b := m + m) w
  obtain ⟨u, v, huv⟩ := splitVec (a := m) (b := m) z
  exact ⟨x, u, v, hz.trans (congrArg (Fin.append x) huv)⟩

private theorem binaryPair_append_update {m k : ℕ}
    {a c : NVec m} {b f : NVec k} {g : ZVec m} {h : ZVec k} :
    natToInt (Fin.append a b) =
        natToInt (Fin.append c f) + Fin.append g h ↔
      natToInt a = natToInt c + g ∧ natToInt b = natToInt f + h := by
  constructor
  · intro he
    constructor
    · funext i
      simpa only [natToInt_apply, Pi.add_apply, Fin.append_left] using
        congrFun he (Fin.castAdd k i)
    · funext i
      simpa only [natToInt_apply, Pi.add_apply, Fin.append_right] using
        congrFun he (Fin.natAdd m i)
  · rintro ⟨hl, hr⟩
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa only [natToInt_apply, Pi.add_apply, Fin.append_left] using
        congrFun hl i
    · simpa only [natToInt_apply, Pi.add_apply, Fin.append_right] using
        congrFun hr i

private theorem binaryPair_blocks_update {m : ℕ}
    {x y : NVec d} {u v s t : NVec m} {f : ZVec d} {g h : ZVec m} :
    natToInt (blocks x u v) =
        natToInt (blocks y s t) + blocks f g h ↔
      natToInt x = natToInt y + f ∧
      natToInt u = natToInt s + g ∧ natToInt v = natToInt t + h := by
  simp only [blocks, binaryPair_append_update]

private theorem binaryPair_mem_enumerate {A : Type} [Fintype A] (a : A) :
    a ∈ enumerate A := by
  unfold enumerate
  exact List.mem_ofFn.mpr
    ⟨(Fintype.equivFin A) a, (Fintype.equivFin A).symm_apply_apply a⟩

private theorem binaryPair_init (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (p q : Q) (x : NVec d) (u v : NVec (d + e)) :
    (pairState p q, blocks x u v) ∈ (binaryDelta V out r).init ↔
      x = 0 ∧ (p, u) ∈ V.init ∧ (q, v) ∈ V.init := by
  simp only [binaryDelta, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨p₀, u₀⟩, hl, ⟨q₀, v₀⟩, hr, he⟩
    simp only [Prod.mk.injEq, pairState, Option.some.injEq, blocks,
      binaryPair_append_eq] at he
    rcases he with ⟨⟨rfl, rfl⟩, hx, rfl, rfl⟩
    exact ⟨hx.symm, hl, hr⟩
  · rintro ⟨rfl, hl, hr⟩
    exact ⟨(p, u), hl, (q, v), hr, rfl⟩

private theorem binaryPair_edge (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (b : VASSEdge (DeltaState Q) (d + CopySpace d e)) {p q : Q}
    (hd : b.dst = pairState p q) :
    b ∈ (binaryDelta V out r).edges ↔
      (∃ z : Q, ∃ a ∈ V.edges,
        (⟨pairState a.src z, blocks 0 a.effect 0, pairState a.dst z⟩ :
          VASSEdge (DeltaState Q) (d + CopySpace d e)) = b) ∨
      (∃ z : Q, ∃ a ∈ V.edges,
        (⟨pairState z a.src, blocks 0 0 a.effect, pairState z a.dst⟩ :
          VASSEdge (DeltaState Q) (d + CopySpace d e)) = b) := by
  simp only [binaryDelta, List.mem_append, List.mem_flatMap, List.mem_map,
    binaryPair_mem_enumerate, true_and, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc]
  constructor
  · rintro (hl | hr | henter | hloop | hexit)
    · exact Or.inl hl
    · exact Or.inr hr
    · subst b
      simp [transferState, pairState] at hd
    · rcases hloop with ⟨i, h | h⟩ <;> subst b <;>
        simp [transferState, pairState] at hd
    · subst b
      simp [deltaOut, pairState] at hd
  · rintro (hl | hr)
    · exact Or.inl hl
    · exact Or.inr (Or.inl hr)

private theorem binaryPair_step (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (k : DeltaState Q) (p q : Q) (y x : NVec d)
    (s t u v : NVec (d + e)) :
    (binaryDelta V out r).Step (k, blocks y s t)
        (pairState p q, blocks x u v) ↔
      x = y ∧
        ((∃ j : Q, k = pairState j q ∧ v = t ∧ V.Step (j, s) (p, u)) ∨
         (∃ j : Q, k = pairState p j ∧ u = s ∧ V.Step (j, t) (q, v))) := by
  constructor
  · rintro ⟨b, hb, hs, hd, he⟩
    change b.dst = pairState p q at hd
    rcases (binaryPair_edge V out r b hd).mp hb with
      ⟨z, a, ha, rfl⟩ | ⟨z, a, ha, rfl⟩
    · change pairState a.dst z = pairState p q at hd
      have hstates : a.dst = p ∧ z = q := by
        simpa only [pairState, Option.some.injEq, Prod.mk.injEq] using hd
      obtain ⟨hp, hz⟩ := hstates
      subst z
      change natToInt (blocks x u v) =
        natToInt (blocks y s t) + blocks 0 a.effect 0 at he
      obtain ⟨hx, hu, hv⟩ := binaryPair_blocks_update.mp he
      exact ⟨natToInt_injective (hx.trans (add_zero _)),
        Or.inl ⟨a.src, hs.symm, natToInt_injective (hv.trans (add_zero _)),
          a, ha, rfl, hp, hu⟩⟩
    · change pairState z a.dst = pairState p q at hd
      have hstates : z = p ∧ a.dst = q := by
        simpa only [pairState, Option.some.injEq, Prod.mk.injEq] using hd
      obtain ⟨hz, hq⟩ := hstates
      subst z
      change natToInt (blocks x u v) =
        natToInt (blocks y s t) + blocks 0 0 a.effect at he
      obtain ⟨hx, hu, hv⟩ := binaryPair_blocks_update.mp he
      exact ⟨natToInt_injective (hx.trans (add_zero _)),
        Or.inr ⟨a.src, hs.symm, natToInt_injective (hu.trans (add_zero _)),
          a, ha, rfl, hq, hv⟩⟩
  · rintro ⟨hx, hside⟩
    subst x
    rcases hside with ⟨j, hk, hv, hstep⟩ | ⟨j, hk, hu, hstep⟩
    · subst k
      subst v
      obtain ⟨a, ha, hsrc, hdst, he⟩ := hstep
      let b : VASSEdge (DeltaState Q) (d + CopySpace d e) :=
        ⟨pairState a.src q, blocks 0 a.effect 0, pairState a.dst q⟩
      have hd : b.dst = pairState p q :=
        congrArg (fun z => pairState z q) hdst
      refine ⟨b, (binaryPair_edge V out r b hd).mpr
        (Or.inl ⟨q, a, ha, rfl⟩), congrArg (fun z => pairState z q) hsrc,
        hd, ?_⟩
      change natToInt (blocks y u t) =
        natToInt (blocks y s t) + blocks 0 a.effect 0
      exact binaryPair_blocks_update.mpr
        ⟨(add_zero _).symm, he, (add_zero _).symm⟩
    · subst k
      subst u
      obtain ⟨a, ha, hsrc, hdst, he⟩ := hstep
      let b : VASSEdge (DeltaState Q) (d + CopySpace d e) :=
        ⟨pairState p a.src, blocks 0 0 a.effect, pairState p a.dst⟩
      have hd : b.dst = pairState p q :=
        congrArg (fun z => pairState p z) hdst
      refine ⟨b, (binaryPair_edge V out r b hd).mpr
        (Or.inr ⟨p, a, ha, rfl⟩), congrArg (fun z => pairState p z) hsrc,
        hd, ?_⟩
      change natToInt (blocks y s v) =
        natToInt (blocks y s t) + blocks 0 0 a.effect
      exact binaryPair_blocks_update.mpr
        ⟨(add_zero _).symm, (add_zero _).symm, he⟩

private theorem binaryPair_path_sound (V : VASS Q (d + e)) (out : Q)
    (r : ZVec d) {start finish : DeltaState Q × NVec (d + CopySpace d e)}
    (hstart : start ∈ (binaryDelta V out r).init)
    (hpath : (binaryDelta V out r).CanReach start finish) :
    ∀ (p q : Q) (x : NVec d) (u v : NVec (d + e)),
      finish = (pairState p q, blocks x u v) →
        x = 0 ∧ (p, u) ∈ V.ReachSet ∧ (q, v) ∈ V.ReachSet := by
  change Relation.ReflTransGen (binaryDelta V out r).Step start finish at hpath
  induction hpath with
  | refl =>
      intro p q x u v hend
      rw [hend] at hstart
      obtain ⟨hx, hl, hr⟩ := (binaryPair_init V out r p q x u v).mp hstart
      exact ⟨hx, ⟨(p, u), hl, Relation.ReflTransGen.refl⟩,
        ⟨(q, v), hr, Relation.ReflTransGen.refl⟩⟩
  | @tail mid dest _ hmove ih =>
      intro p q x u v hend
      subst dest
      rcases mid with ⟨k, w⟩
      obtain ⟨y, s, t, rfl⟩ := binaryPair_split (d := d) (m := d + e) w
      obtain ⟨hx, hside⟩ :=
        (binaryPair_step V out r k p q y x s t u v).mp hmove
      rcases hside with ⟨j, hk, hv, hstep⟩ | ⟨j, hk, hu, hstep⟩
      · subst k
        subst v
        obtain ⟨hy, ⟨source, hinit, hleft⟩, hr⟩ := ih j q y s t rfl
        exact ⟨hx.trans hy,
          ⟨source, hinit, Relation.ReflTransGen.tail hleft hstep⟩, hr⟩
      · subst k
        subst u
        obtain ⟨hy, hl, ⟨source, hinit, hright⟩⟩ := ih p j y s t rfl
        exact ⟨hx.trans hy, hl,
          ⟨source, hinit, Relation.ReflTransGen.tail hright hstep⟩⟩

/-- arXiv:2609.15869, Lemma 5.1, Proof 5.2, plan §§2, 4. At *every*
product state, the two whole vectors are independently reachable. This
includes arbitrary residual auxiliary values and zero-step runs. -/
theorem binaryDelta_pair_iff (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (p q : Q) (x : NVec d) (u v : NVec (d + e)) :
    (pairState p q, blocks x u v) ∈ (binaryDelta V out r).ReachSet ↔
      x = 0 ∧ (p, u) ∈ V.ReachSet ∧ (q, v) ∈ V.ReachSet := by
  constructor
  · rintro ⟨start, hstart, hpath⟩
    exact binaryPair_path_sound V out r hstart hpath p q x u v rfl
  · rintro ⟨hx, ⟨s, hs, hleft⟩, ⟨t, ht, hright⟩⟩
    subst x
    let D := binaryDelta V out r
    let pack (a b : Q × NVec (d + e)) :
        DeltaState Q × NVec (d + CopySpace d e) :=
      (pairState a.1 b.1, blocks (0 : NVec d) a.2 b.2)
    have hinit : pack s t ∈ D.init :=
      (binaryPair_init V out r s.1 t.1 0 s.2 t.2).mpr ⟨rfl, hs, ht⟩
    have hl : D.CanReach (pack s t) (pack (p, u) t) := by
      -- CHECK: Relation.ReflTransGen.lift
      refine Relation.ReflTransGen.lift (r := V.Step) (p := D.Step)
        (fun a => pack a t) ?_ s (p, u) hleft
      intro a b hab
      exact (binaryPair_step V out r (pairState a.1 t.1) b.1 t.1
        0 0 a.2 t.2 b.2 t.2).mpr
        ⟨rfl, Or.inl ⟨a.1, rfl, rfl, hab⟩⟩
    have hr : D.CanReach (pack (p, u) t) (pack (p, u) (q, v)) := by
      refine Relation.ReflTransGen.lift (r := V.Step) (p := D.Step)
        (pack (p, u)) ?_ t (q, v) hright
      intro a b hab
      exact (binaryPair_step V out r (pairState p a.1) p b.1
        0 0 u a.2 u b.2).mpr
        ⟨rfl, Or.inr ⟨a.1, rfl, rfl, hab⟩⟩
    exact ⟨pack s t, hinit, Relation.ReflTransGen.trans hl hr⟩

private abbrev v2Pack {A : Type} (x l : Fin d → A) (a : Fin e → A)
    (t : Fin d → A) (c : Fin e → A) :=
  blocks x (Fin.append l a) (Fin.append t c)

private theorem v2_append_zero {A : Type} [Zero A] {m n : ℕ} :
    Fin.append (0 : Fin m → A) (0 : Fin n → A) = 0 := by
  funext i
  induction i using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

private theorem v2_append_add {A : Type} [Add A] {m n : ℕ}
    (x u : Fin m → A) (y v : Fin n → A) :
    Fin.append x y + Fin.append u v = Fin.append (x + u) (y + v) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

private theorem v2_append_cast {m n : ℕ} (u : NVec m) (v : NVec n) :
    natToInt (Fin.append u v) = Fin.append (natToInt u) (natToInt v) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [natToInt_apply, Fin.append_left, Fin.append_right]

private theorem v2_append_eq {A : Type} {m n : ℕ}
    {u x : Fin m → A} {v y : Fin n → A} :
    Fin.append u v = Fin.append x y ↔ u = x ∧ v = y := by
  constructor
  · intro h
    constructor
    · funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd n i)
    · funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd m i)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem v2_split_append {m n : ℕ} (w : NVec (m + n)) :
    ∃ (u : NVec m) (v : NVec n), w = Fin.append u v := by
  refine ⟨fun i => w (Fin.castAdd n i), fun i => w (Fin.natAdd m i), ?_⟩
  -- CHECK: Fin.append_castAdd_natAdd
  exact Fin.append_castAdd_natAdd.symm

private theorem v2_split_blocks {m : ℕ} (w : NVec (d + (m + m))) :
    ∃ (x : NVec d) (u v : NVec m), w = blocks x u v := by
  obtain ⟨x, b, hb⟩ := v2_split_append (m := d) (n := m + m) w
  obtain ⟨u, v, huv⟩ := v2_split_append (m := m) (n := m) b
  exact ⟨x, u, v, by rw [hb, huv]; rfl⟩

private theorem v2_split_pack (w : NVec (d + CopySpace d e)) :
    ∃ (x l : NVec d) (a : NVec e) (t : NVec d) (c : NVec e),
      w = v2Pack x l a t c := by
  obtain ⟨x, u, v, h⟩ := v2_split_blocks (d := d) (m := d + e) w
  obtain ⟨l, a, hu⟩ := v2_split_append (m := d) (n := e) u
  obtain ⟨t, c, hv⟩ := v2_split_append (m := d) (n := e) v
  exact ⟨x, l, a, t, c, by simpa only [hu, hv] using h⟩

private def v2Bump (i : Fin d) : NVec d :=
  fun j => if j = i then 1 else 0

private theorem v2_bump_cast (i : Fin d) :
    natToInt (v2Bump i) = unitZ i := by
  funext j
  by_cases h : j = i <;> simp [natToInt_apply, v2Bump, unitZ, h]

private def v2Loop (Q : Type) (e : ℕ) (u v : NVec d) :
    VASSEdge (DeltaState Q) (d + CopySpace d e) :=
  ⟨transferState Q,
   v2Pack (natToInt (u + v)) (-natToInt u) (0 : ZVec e) (-natToInt v) 0,
   transferState Q⟩

private theorem v2_mem_enumerate {A : Type} [Fintype A] (a : A) :
    a ∈ enumerate A := by
  unfold enumerate
  exact List.mem_ofFn.mpr
    ⟨Fintype.equivFin A a, (Fintype.equivFin A).symm_apply_apply a⟩

private theorem v2_edge_mem (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (k : VASSEdge (DeltaState Q) (d + CopySpace d e)) :
    k ∈ (binaryDelta V out r).edges ↔
      (∃ q, ∃ b ∈ V.edges,
        VASSEdge.mk (pairState b.src q) (blocks 0 b.effect 0)
          (pairState b.dst q) = k) ∨
      (∃ p, ∃ b ∈ V.edges,
        VASSEdge.mk (pairState p b.src) (blocks 0 0 b.effect)
          (pairState p b.dst) = k) ∨
      k = ⟨pairState out out, 0, transferState Q⟩ ∨
      (∃ i : Fin d,
        k = v2Loop Q e (v2Bump i) 0 ∨ k = v2Loop Q e 0 (v2Bump i)) ∨
      k = ⟨transferState Q, blocks r 0 0, deltaOut Q⟩ := by
  classical
  simp only [binaryDelta, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false, v2_mem_enumerate, true_and,
    or_assoc, v2Loop, v2Pack, add_zero, zero_add, natToInt_zero,
    neg_zero, v2_bump_cast, v2_append_zero]

private theorem v2_step_cases (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    {s z : DeltaState Q × NVec (d + CopySpace d e)}
    (h : (binaryDelta V out r).Step s z) :
    (∃ p q p' q' : Q, s.1 = pairState p q ∧ z.1 = pairState p' q') ∨
    (s.1 = pairState out out ∧ z.1 = transferState Q ∧ z.2 = s.2) ∨
    (s.1 = transferState Q ∧ z.1 = transferState Q ∧
      ∃ u v : NVec d,
        natToInt z.2 = natToInt s.2 + (v2Loop Q e u v).effect) ∨
    (s.1 = transferState Q ∧ z.1 = deltaOut Q ∧
      natToInt z.2 = natToInt s.2 + blocks r 0 0) := by
  obtain ⟨k, hk, hs, hz, he⟩ := h
  rcases (v2_edge_mem V out r k).mp hk with
    ⟨q, b, _, rfl⟩ | ⟨p, b, _, rfl⟩ | rfl | ⟨i, hi⟩ | rfl
  · exact Or.inl ⟨b.src, q, b.dst, q, hs.symm, hz.symm⟩
  · exact Or.inl ⟨p, b.src, p, b.dst, hs.symm, hz.symm⟩
  · refine Or.inr (Or.inl ⟨hs.symm, hz.symm, natToInt_injective ?_⟩)
    change natToInt z.2 = natToInt s.2 + 0 at he
    simpa only [add_zero] using he
  · rcases hi with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl
        ⟨hs.symm, hz.symm, v2Bump i, 0, he⟩))
    · exact Or.inr (Or.inr (Or.inl
        ⟨hs.symm, hz.symm, 0, v2Bump i, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs.symm, hz.symm, he⟩))

private theorem v2_loop_balance (Q : Type)
    (x l t y l' t' u v : NVec d) (a c a' c' : NVec e) :
    natToInt (v2Pack y l' a' t' c') =
        natToInt (v2Pack x l a t c) + (v2Loop Q e u v).effect ↔
      a' = a ∧ c' = c ∧ l = l' + u ∧ t = t' + v ∧ y = x + u + v := by
  simp only [v2Loop, v2Pack, blocks, v2_append_cast, v2_append_add,
    v2_append_eq, add_zero, ← sub_eq_add_neg, eq_sub_iff_add_eq,
    ← natToInt_add, natToInt_eq_iff, add_assoc]
  constructor
  · rintro ⟨hy, ⟨hl, ha⟩, ht, hc⟩
    exact ⟨ha, hc, hl.symm, ht.symm, hy⟩
  · rintro ⟨ha, hc, hl, ht, hy⟩
    exact ⟨hy, ⟨hl.symm, ha⟩, ht.symm, hc⟩

private theorem v2_path_balance (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (x l t : NVec d) (a c : NVec e)
    {z : DeltaState Q × NVec (d + CopySpace d e)}
    (h : (binaryDelta V out r).CanReach
      (transferState Q, v2Pack x l a t c) z) :
    (∀ p q : Q, z.1 ≠ pairState p q) ∧
    (z.1 = transferState Q →
      ∀ (y l' t' : NVec d) (a' c' : NVec e),
        z.2 = v2Pack y l' a' t' c' →
        a' = a ∧ c' = c ∧
        ∃ u v : NVec d, l = l' + u ∧ t = t' + v ∧ y = x + u + v) := by
  change Relation.ReflTransGen (binaryDelta V out r).Step _ z at h
  induction h with
  | refl =>
    constructor
    · intro p q hq
      cases hq
    · intro _ y l' t' a' c' he
      change v2Pack x l a t c = v2Pack y l' a' t' c' at he
      simp only [v2Pack, blocks, v2_append_eq] at he
      rcases he with ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨rfl, rfl, 0, 0, by simp, by simp, by simp⟩
  | @tail m z _ step ih =>
    rcases v2_step_cases V out r step with
      ⟨p, q, p', q', hm, _⟩ | ⟨hm, _, _⟩ |
      ⟨hm, hz, du, dv, he⟩ | ⟨_, hz, _⟩
    · exact (ih.1 p q hm).elim
    · exact (ih.1 out out hm).elim
    · constructor
      · intro p q hq
        rw [hz] at hq
        cases hq
      · intro _ y l' t' a' c' hlast
        obtain ⟨g, b, f, k, j, hmid⟩ := v2_split_pack (d := d) (e := e) m.2
        obtain ⟨hf, hj, u, v, hb, hk, hg⟩ := ih.2 hm g b k f j hmid
        rw [hlast, hmid] at he
        obtain ⟨ha', hc', hb', hk', hy⟩ :=
          (v2_loop_balance Q g b k y l' t' du dv f j a' c').mp he
        refine ⟨ha'.trans hf, hc'.trans hj, u + du, v + dv, ?_, ?_, ?_⟩
        · rw [hb, hb'] <;> ac_rfl
        · rw [hk, hk'] <;> ac_rfl
        · rw [hy, hg] <;> ac_rfl
    · constructor
      · intro p q hq
        rw [hz] at hq
        cases hq
      · intro ht
        rw [hz] at ht
        cases ht

private theorem v2_bump_induction (P : NVec d → Prop) (h0 : P 0)
    (hadd : ∀ (w : NVec d) (i : Fin d), P w → P (w + v2Bump i))
    (z : NVec d) : P z := by
  classical
  have aux : ∀ k (w : NVec d), coordinateSum w = k → P w := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    intro w hk
    by_cases hw : w = 0
    · simpa only [hw] using h0
    · have hex : ∃ i : Fin d, w i ≠ 0 := by
        by_contra hn
        apply hw
        funext i
        by_contra hi
        exact hn ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hex
      let b := w - v2Bump i
      have he : w = b + v2Bump i := by
        funext j
        by_cases hj : j = i
        · subst j
          have h1 : v2Bump i i = 1 := by simp [v2Bump]
          simp only [b, Pi.add_apply, Pi.sub_apply, h1]
          omega
        · simp only [b, Pi.add_apply, Pi.sub_apply, v2Bump, if_neg hj,
            Nat.sub_zero, Nat.add_zero]
      have hn : v2Bump i ≠ 0 := by
        intro hz
        have hh := congrFun hz i
        simp [v2Bump] at hh
      have hp := coordinateSum_pos hn
      have hs : coordinateSum w = coordinateSum b + coordinateSum (v2Bump i) :=
        (congrArg coordinateSum he).trans (coordinateSum_add b (v2Bump i))
      have hb : P b := ih (coordinateSum b) (by omega) b rfl
      exact he.symm ▸ hadd b i hb
  exact aux (coordinateSum z) z rfl

private theorem v2_withdraw (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (x l t u v : NVec d) (a c : NVec e) :
    (binaryDelta V out r).CanReach
      (transferState Q, v2Pack x (l + u) a (t + v) c)
      (transferState Q, v2Pack (x + u + v) l a t c) := by
  let P : NVec d → NVec d → Prop := fun b k =>
    ∀ g l₀ t₀ : NVec d, (binaryDelta V out r).CanReach
      (transferState Q, v2Pack g (l₀ + b) a (t₀ + k) c)
      (transferState Q, v2Pack (g + b + k) l₀ a t₀ c)
  have base : P 0 0 := by
    intro g l₀ t₀
    simp only [add_zero] <;> exact Relation.ReflTransGen.refl
  have join : ∀ {b k b' k' : NVec d},
      P b k → P b' k' → P (b + b') (k + k') := by
    intro b k b' k' h₁ h₂ g l₀ t₀
    have firstRun := h₁ g (l₀ + b') (t₀ + k')
    have secondRun := h₂ (g + b + k) l₀ t₀
    have hrun := Relation.ReflTransGen.trans firstRun secondRun
    simp only [VASS.CanReach] at hrun ⊢
    simpa only [add_assoc, add_left_comm, add_comm] using hrun
  have one : ∀ (b k : NVec d),
      v2Loop Q e b k ∈ (binaryDelta V out r).edges → P b k := by
    intro b k hm g l₀ t₀
    apply Relation.ReflTransGen.single
    refine ⟨v2Loop Q e b k, hm, rfl, rfl, ?_⟩
    exact (v2_loop_balance Q g (l₀ + b) (t₀ + k) (g + b + k)
      l₀ t₀ b k a c a c).mpr ⟨rfl, rfl, rfl, rfl, rfl⟩
  have leftOne (i : Fin d) : P (v2Bump i) 0 := by
    apply one
    exact (v2_edge_mem V out r _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Or.inl rfl⟩))))
  have rightOne (i : Fin d) : P 0 (v2Bump i) := by
    apply one
    exact (v2_edge_mem V out r _).mpr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Or.inr rfl⟩))))
  have leftRun : P u 0 := by
    apply v2_bump_induction (fun b => P b 0) base _ u
    intro b i hb
    simpa only [add_zero] using join hb (leftOne i)
  have rightRun : P 0 v := by
    apply v2_bump_induction (fun k => P 0 k) base _ v
    intro k i hk
    simpa only [add_zero] using join hk (rightOne i)
  have both : P u v := by
    simpa only [add_zero, zero_add] using join leftRun rightRun
  exact both x l t

/-- arXiv:2609.15869, Lemma 5.1, transfer loops, plan §4. Between
two visits to `q!`, the transferred amounts are exactly independent
coordinatewise withdrawals. The two hidden vectors are frozen. -/
theorem binaryDelta_transfer_iff (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (x y l l' t t' : NVec d) (a a' c c' : NVec e) :
    (binaryDelta V out r).CanReach
      (transferState Q, blocks x (Fin.append l a) (Fin.append t c))
      (transferState Q, blocks y (Fin.append l' a') (Fin.append t' c')) ↔
      a' = a ∧ c' = c ∧
      ∃ u v : NVec d, l = l' + u ∧ t = t' + v ∧ y = x + u + v := by
  constructor
  · intro h
    exact (v2_path_balance V out r x l t a c h).2 rfl y l' t' a' c' rfl
  · rintro ⟨rfl, rfl, u, v, hl, ht, hy⟩
    rw [hl, ht, hy]
    exact v2_withdraw V out r x l' t' u v _ _

private theorem v2_initial_pair (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    {s : DeltaState Q × NVec (d + CopySpace d e)}
    (hi : s ∈ (binaryDelta V out r).init) :
    ∃ p q : Q, s.1 = pairState p q := by
  simp only [binaryDelta, List.mem_flatMap, List.mem_map] at hi
  obtain ⟨b, _, k, _, rfl⟩ := hi
  exact ⟨b.1, k.1, rfl⟩

private theorem v2_entry_path (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    {s z : DeltaState Q × NVec (d + CopySpace d e)}
    (hi : s ∈ (binaryDelta V out r).init)
    (h : (binaryDelta V out r).CanReach s z) :
    z.1 = transferState Q →
      ∃ w : NVec (d + CopySpace d e),
        (pairState out out, w) ∈ (binaryDelta V out r).ReachSet ∧
        (binaryDelta V out r).CanReach (transferState Q, w) z := by
  change Relation.ReflTransGen (binaryDelta V out r).Step s z at h
  induction h with
  | refl =>
    intro hz
    obtain ⟨p, q, hs⟩ := v2_initial_pair V out r hi
    rw [hs] at hz
    cases hz
  | @tail m z path step ih =>
    intro hz
    rcases v2_step_cases V out r step with
      ⟨p, q, p', q', _, hd⟩ | ⟨hs, _, he⟩ | ⟨hs, _, _⟩ | ⟨_, hd, _⟩
    · rw [hd] at hz
      cases hz
    · refine ⟨m.2, ?_, ?_⟩
      · have hm : (pairState out out, m.2) = m := Prod.ext hs.symm rfl
        rw [hm]
        exact ⟨s, hi, path⟩
      · have hd : (transferState Q, m.2) = z := Prod.ext hz.symm he.symm
        rw [hd]
        exact Relation.ReflTransGen.refl
    · obtain ⟨w, hw, run⟩ := ih hs
      exact ⟨w, hw, Relation.ReflTransGen.tail run step⟩
    · rw [hd] at hz
      cases hz

private theorem v2_exit_balance (r : ZVec d) (g x : NVec d)
    (u v u' v' : NVec (d + e)) :
    natToInt (blocks x u' v') = natToInt (blocks g u v) + blocks r 0 0 ↔
      natToInt x = natToInt g + r ∧ u' = u ∧ v' = v := by
  simp only [blocks, v2_append_cast, v2_append_add, v2_append_eq,
    add_zero, natToInt_eq_iff]

/-- arXiv:2609.15869, Lemma 5.1, binary rule image, plan §§2, 4.
A clean exit forces complete transfer and clean child sections. -/
theorem binaryDelta_slice_iff (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (x : NVec d) :
    x ∈ (binaryDelta V out r).slice (deltaOut Q) ↔
      ∃ u ∈ V.slice out, ∃ v ∈ V.slice out,
        natToInt x = natToInt u + natToInt v + r := by
  have clean :
      Fin.append x (0 : NVec (CopySpace d e)) =
        blocks x (0 : NVec (d + e)) 0 := by
    simp only [blocks, v2_append_zero]
  constructor
  · intro hx
    change (deltaOut Q, Fin.append x (0 : NVec (CopySpace d e))) ∈
      (binaryDelta V out r).ReachSet at hx
    obtain ⟨s, hi, path⟩ := hx
    rcases Relation.ReflTransGen.cases_tail path with hsame | ⟨m, hm, step⟩
    · obtain ⟨p, q, hs⟩ := v2_initial_pair V out r hi
      rw [← hsame] at hs
      cases hs
    · have last : m.1 = transferState Q ∧
          natToInt (Fin.append x (0 : NVec (CopySpace d e))) =
            natToInt m.2 + blocks r 0 0 := by
        rcases v2_step_cases V out r step with
          ⟨p, q, p', q', _, hd⟩ | ⟨_, hd, _⟩ | ⟨_, hd, _⟩ | ⟨hs, _, he⟩
        · cases hd
        · cases hd
        · cases hd
        · exact ⟨hs, he⟩
      obtain ⟨hs, he⟩ := last
      obtain ⟨w, pairRun, transferRun⟩ := v2_entry_path V out r hi hm hs
      obtain ⟨g, b, k, hmid⟩ := v2_split_blocks (d := d) (m := d + e) m.2
      rw [clean, hmid] at he
      obtain ⟨hxg, hb, hk⟩ := (v2_exit_balance r g x b k 0 0).mp he
      subst b
      subst k
      have hend : m = (transferState Q,
          v2Pack g (0 : NVec d) (0 : NVec e) 0 0) := by
        apply Prod.ext hs
        simpa only [v2Pack, v2_append_zero] using hmid
      obtain ⟨g₀, l, a, t, c, hw⟩ := v2_split_pack (d := d) (e := e) w
      rw [hw] at pairRun
      rw [hw, hend] at transferRun
      obtain ⟨hg₀, hl, ht⟩ :=
        (binaryDelta_pair_iff V out r out out g₀
          (Fin.append l a) (Fin.append t c)).mp pairRun
      obtain ⟨ha, hc, u, v, hlu, htv, hg⟩ :=
        (binaryDelta_transfer_iff V out r g₀ g l 0 t 0 a 0 c 0).mp transferRun
      subst a
      subst c
      rw [hg₀] at hg
      simp only [zero_add] at hlu htv hg
      refine ⟨l, hl, t, ht, ?_⟩
      rw [hxg, hg, natToInt_add, hlu, htv]
  · rintro ⟨u, hu, v, hv, hx⟩
    let w := v2Pack (0 : NVec d) u (0 : NVec e) v 0
    have pairRun : (pairState out out, w) ∈ (binaryDelta V out r).ReachSet :=
      (binaryDelta_pair_iff V out r out out 0
        (Fin.append u (0 : NVec e)) (Fin.append v (0 : NVec e))).mpr
        ⟨rfl, hu, hv⟩
    obtain ⟨s, hi, hp⟩ := pairRun
    have enter : (binaryDelta V out r).Step
        (pairState out out, w) (transferState Q, w) := by
      refine ⟨⟨pairState out out, 0, transferState Q⟩, ?_, rfl, rfl, ?_⟩
      · exact (v2_edge_mem V out r _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · exact (add_zero (natToInt w)).symm
    have move : (binaryDelta V out r).CanReach
        (transferState Q, w)
        (transferState Q, blocks (u + v) (0 : NVec (d + e)) 0) := by
      have h := (binaryDelta_transfer_iff V out r 0 (u + v) u 0 v 0
        (0 : NVec e) 0 0 0).mpr ⟨rfl, rfl, u, v, by simp, by simp, by simp⟩
      simpa only [w, v2Pack, v2_append_zero] using h
    have leave : (binaryDelta V out r).Step
        (transferState Q, blocks (u + v) (0 : NVec (d + e)) 0)
        (deltaOut Q, blocks x (0 : NVec (d + e)) 0) := by
      refine ⟨⟨transferState Q, blocks r 0 0, deltaOut Q⟩, ?_, rfl, rfl, ?_⟩
      · exact (v2_edge_mem V out r _).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact (v2_exit_balance (e := e) r (u + v) x 0 0 0 0).mpr
          ⟨by simpa only [natToInt_add] using hx, rfl, rfl⟩
    change (deltaOut Q, Fin.append x (0 : NVec (CopySpace d e))) ∈
      (binaryDelta V out r).ReachSet
    rw [clean]
    exact ⟨s, hi, Relation.ReflTransGen.tail
      (Relation.ReflTransGen.trans (Relation.ReflTransGen.tail hp enter) move) leave⟩

/-- Disjoint union of like-dimensional machines. `some (i,p)` is private
to component `i`. `none` is the common output. Direct initial points and
unary suffixes at that output implement nullary and unary BVAS rules. -/
noncomputable def joinAtOutput {I : Type} [Fintype I] [Fintype Q]
    (V : I → VASS Q (d + e)) (out : I → Q)
    (seeds : List (NVec d)) (unary : List (ZVec d)) :
    VASS (Option (I × Q)) (d + e) := by
  let ids := enumerate I
  let internal : List (VASSEdge (Option (I × Q)) (d + e)) :=
    ids.flatMap fun i => (V i).edges.map fun a =>
      ⟨some (i, a.src), a.effect, some (i, a.dst)⟩
  let exits : List (VASSEdge (Option (I × Q)) (d + e)) :=
    ids.map fun i => ⟨some (i, out i), 0, none⟩
  let suffixes : List (VASSEdge (Option (I × Q)) (d + e)) :=
    unary.map fun a => ⟨none, Fin.append a (0 : ZVec e), none⟩
  exact
    { states := inferInstance
      init := (ids.flatMap fun i => (V i).init.map fun s =>
        (some (i, s.1), s.2)) ++
        seeds.map fun x => (none, Fin.append x (0 : NVec e))
      edges := internal ++ exits ++ suffixes }

private theorem joinSlice_mem_enumerate {A : Type} [Fintype A] (a : A) :
    a ∈ enumerate A := by
  unfold enumerate
  exact List.mem_ofFn.mpr
    ⟨(Fintype.equivFin A) a, (Fintype.equivFin A).symm_apply_apply a⟩

section

variable {I : Type} [Fintype I] [Fintype Q]
variable (V : I → VASS Q (d + e)) (out : I → Q)
variable (seeds : List (NVec d)) (unary : List (ZVec d))

private theorem joinSlice_mem_init (s : Option (I × Q) × NVec (d + e)) :
    s ∈ (joinAtOutput V out seeds unary).init ↔
      (∃ i, ∃ t ∈ (V i).init, (some (i, t.1), t.2) = s) ∨
      (∃ y ∈ seeds, (none, Fin.append y (0 : NVec e)) = s) := by
  simp only [joinAtOutput, List.mem_append, List.mem_flatMap, List.mem_map,
    joinSlice_mem_enumerate, true_and]

private theorem joinSlice_mem_edge (b : VASSEdge (Option (I × Q)) (d + e)) :
    b ∈ (joinAtOutput V out seeds unary).edges ↔
      (∃ i, ∃ a ∈ (V i).edges,
        (⟨some (i, a.src), a.effect, some (i, a.dst)⟩ :
          VASSEdge (Option (I × Q)) (d + e)) = b) ∨
      (∃ i, (⟨some (i, out i), 0, none⟩ :
          VASSEdge (Option (I × Q)) (d + e)) = b) ∨
      (∃ a ∈ unary, (⟨none, Fin.append a (0 : ZVec e), none⟩ :
          VASSEdge (Option (I × Q)) (d + e)) = b) := by
  simp only [joinAtOutput, List.mem_append, List.mem_flatMap, List.mem_map,
    joinSlice_mem_enumerate, true_and, or_assoc]

private theorem joinSlice_clean_effect (u : NVec (d + e)) (x : NVec d)
    (a : ZVec d) :
    natToInt (Fin.append x (0 : NVec e)) =
        natToInt u + Fin.append a (0 : ZVec e) ↔
      ∃ y : NVec d, u = Fin.append y (0 : NVec e) ∧
        natToInt x = natToInt y + a := by
  constructor
  · intro h
    let y : NVec d := fun j => u (Fin.castAdd e j)
    refine ⟨y, ?_, ?_⟩
    · apply funext
      refine Fin.addCases (m := d) (n := e) ?_ ?_
      · intro j
        exact (Fin.append_left y (0 : NVec e) j).symm
      · intro j
        have hj := congrFun h (Fin.natAdd d j)
        simp only [natToInt_apply, Pi.add_apply, Fin.append_right, Pi.zero_apply,
          Nat.cast_zero, add_zero] at hj
        simp only [Fin.append_right, Pi.zero_apply]
        omega
    · funext j
      simpa only [natToInt_apply, Pi.add_apply, Fin.append_left, y] using
        congrFun h (Fin.castAdd e j)
  · rintro ⟨y, rfl, h⟩
    apply funext
    refine Fin.addCases (m := d) (n := e) ?_ ?_
    · intro j
      simpa only [natToInt_apply, Pi.add_apply, Fin.append_left] using
        congrFun h j
    · intro j
      simp only [natToInt_apply, Pi.add_apply, Fin.append_right, Pi.zero_apply,
        Nat.cast_zero, add_zero]

private theorem joinSlice_component_exit (i : I) (w : NVec (d + e))
    (hw : (out i, w) ∈ (V i).ReachSet) :
    (none, w) ∈ (joinAtOutput V out seeds unary).ReachSet := by
  let J := joinAtOutput V out seeds unary
  let tag : Q × NVec (d + e) → Option (I × Q) × NVec (d + e) :=
    fun s => (some (i, s.1), s.2)
  have liftStep (s t : Q × NVec (d + e)) (h : (V i).Step s t) :
      J.Step (tag s) (tag t) := by
    obtain ⟨a, ha, hs, ht, he⟩ := h
    refine ⟨⟨some (i, a.src), a.effect, some (i, a.dst)⟩, ?_, ?_, ?_, he⟩
    · exact (joinSlice_mem_edge V out seeds unary _).2
        (Or.inl ⟨i, a, ha, rfl⟩)
    · exact congrArg (fun q : Q => some (i, q)) hs
    · exact congrArg (fun q : Q => some (i, q)) ht
  obtain ⟨s, hs, hp⟩ := hw
  have htag : J.CanReach (tag s) (tag (out i, w)) :=
    Relation.ReflTransGen.lift (r := (V i).Step) (p := J.Step)
      tag liftStep s (out i, w) hp
  have hexit : J.Step (tag (out i, w)) (none, w) := by
    refine ⟨⟨some (i, out i), 0, none⟩, ?_, rfl, rfl, ?_⟩
    · exact (joinSlice_mem_edge V out seeds unary _).2
        (Or.inr (Or.inl ⟨i, rfl⟩))
    · exact (add_zero (natToInt w)).symm
  refine ⟨tag s, ?_, Relation.ReflTransGen.tail htag hexit⟩
  exact (joinSlice_mem_init V out seeds unary _).2 (Or.inl ⟨i, s, hs, rfl⟩)

end

/-- arXiv:2609.15869, Lemma 5.1, disjoint unions, plan §2. Empty seed
and unary lists give the finite union, including the empty union. With
suffixes, all hidden coordinates retain their value after the exit. -/
theorem joinAtOutput_slice_iff {I : Type} [Fintype I] [Fintype Q]
    (V : I → VASS Q (d + e)) (out : I → Q)
    (seeds : List (NVec d)) (unary : List (ZVec d)) (x : NVec d) :
    x ∈ (joinAtOutput V out seeds unary).slice none ↔
      ∃ y : NVec d, (y ∈ seeds ∨ ∃ i, y ∈ (V i).slice (out i)) ∧
        VAS.CanReach unary y x := by
  let J := joinAtOutput V out seeds unary
  let clean : NVec d → Option (I × Q) × NVec (d + e) :=
    fun z => (none, Fin.append z (0 : NVec e))
  constructor
  · intro hx
    let Good : NVec d → Prop := fun z =>
      ∃ y : NVec d, (y ∈ seeds ∨ ∃ i, y ∈ (V i).slice (out i)) ∧
        VAS.CanReach unary y z
    let Inv : Option (I × Q) × NVec (d + e) → Prop := fun s =>
      match s.1 with
      | some (i, q) => (q, s.2) ∈ (V i).ReachSet
      | none => ∀ z : NVec d, s.2 = Fin.append z (0 : NVec e) → Good z
    have initial (s : Option (I × Q) × NVec (d + e)) (hs : s ∈ J.init) :
        Inv s := by
      rcases (joinSlice_mem_init V out seeds unary s).1 hs with
        ⟨i, t, ht, rfl⟩ | ⟨y, hy, rfl⟩
      · exact ⟨t, ht, Relation.ReflTransGen.refl⟩
      · intro z hz
        have hyz : y = z := by
          funext j
          simpa only [Fin.append_left] using congrFun hz (Fin.castAdd e j)
        subst z
        exact ⟨y, Or.inl hy, Relation.ReflTransGen.refl⟩
    have preserve : ∀ s t, Inv s → J.Step s t → Inv t := by
      rintro ⟨p, u⟩ ⟨q, v⟩ hu ⟨b, hb, hsrc, hdst, he⟩
      rcases (joinSlice_mem_edge V out seeds unary b).1 hb with
        ⟨i, a, ha, rfl⟩ | ⟨i, rfl⟩ | ⟨a, ha, rfl⟩
      · change some (i, a.src) = p at hsrc
        change some (i, a.dst) = q at hdst
        subst p
        subst q
        change (a.src, u) ∈ (V i).ReachSet at hu
        obtain ⟨s, hs, hp⟩ := hu
        have hstep : (V i).Step (a.src, u) (a.dst, v) :=
          ⟨a, ha, rfl, rfl, he⟩
        exact ⟨s, hs, Relation.ReflTransGen.tail hp hstep⟩
      · change some (i, out i) = p at hsrc
        change none = q at hdst
        subst p
        subst q
        change (out i, u) ∈ (V i).ReachSet at hu
        change natToInt v = natToInt u + 0 at he
        have hvu : v = u := natToInt_injective (by simpa only [add_zero] using he)
        intro z hz
        have hclean : u = Fin.append z (0 : NVec e) := hvu.symm.trans hz
        rw [hclean] at hu
        exact ⟨z, Or.inr ⟨i, hu⟩, Relation.ReflTransGen.refl⟩
      · change none = p at hsrc
        change none = q at hdst
        subst p
        subst q
        change natToInt v = natToInt u + Fin.append a (0 : ZVec e) at he
        have hu' : ∀ z : NVec d, u = Fin.append z (0 : NVec e) → Good z := hu
        intro z hz
        have hz' : v = Fin.append z (0 : NVec e) := hz
        rw [hz'] at he
        obtain ⟨w, hw, hwe⟩ := (joinSlice_clean_effect u z a).1 he
        obtain ⟨y, hy, hp⟩ := hu' w hw
        have hstep : VAS.Step unary w z := ⟨a, ha, hwe⟩
        exact ⟨y, hy, Relation.ReflTransGen.tail hp hstep⟩
    have follow (s t : Option (I × Q) × NVec (d + e)) (h : J.CanReach s t) :
        Inv s → Inv t := by
      change Relation.ReflTransGen J.Step s t at h
      induction h with
      | refl => exact id
      | tail _ hstep ih => exact fun hs => preserve _ _ (ih hs) hstep
    change clean x ∈ J.ReachSet at hx
    obtain ⟨s, hs, hp⟩ := hx
    have hend : Inv (clean x) := follow s (clean x) hp (initial s hs)
    exact hend x rfl
  · rintro ⟨y, hy, hp⟩
    have hstart : clean y ∈ J.ReachSet := by
      rcases hy with hseed | ⟨i, hi⟩
      · refine ⟨clean y, ?_, Relation.ReflTransGen.refl⟩
        exact (joinSlice_mem_init V out seeds unary _).2
          (Or.inr ⟨y, hseed, rfl⟩)
      · exact joinSlice_component_exit V out seeds unary i
          (Fin.append y (0 : NVec e)) hi
    have liftStep (u v : NVec d) (h : VAS.Step unary u v) :
        J.Step (clean u) (clean v) := by
      obtain ⟨a, ha, he⟩ := h
      refine ⟨⟨none, Fin.append a (0 : ZVec e), none⟩, ?_, rfl, rfl, ?_⟩
      · exact (joinSlice_mem_edge V out seeds unary _).2
          (Or.inr (Or.inr ⟨a, ha, rfl⟩))
      · exact (joinSlice_clean_effect (Fin.append u (0 : NVec e)) v a).2
          ⟨u, rfl, he⟩
    have hsuffix : J.CanReach (clean y) (clean x) :=
      Relation.ReflTransGen.lift (r := VAS.Step unary) (p := J.Step)
        clean liftStep y x hp
    obtain ⟨s, hs, hsy⟩ := hstart
    exact ⟨s, hs, Relation.ReflTransGen.trans hsy hsuffix⟩

end VASS

/-- An exact zero slice at one designated state. The BVAS has one
control state, so a single designated output suffices. -/
def IsVASSSection {d : ℕ} (X : Set (NVec d)) : Prop :=
  ∃ (e : ℕ) (Q : Type) (V : VASS Q (d + e)) (out : Q), X = V.slice out

namespace VASS

variable {Q : Type} {n : ℕ}

abbrev stateCount (V : VASS Q n) := @Fintype.card Q V.states
abbrev controlCount (V : VASS Q n) := V.stateCount + V.edges.length

private def hot {m : ℕ} (i : Fin m) : NVec m :=
  fun j => if j = i then 1 else 0

noncomputable def atState (V : VASS Q n) (q : Q) : NVec V.controlCount :=
  Fin.append (hot ((@Fintype.equivFin Q V.states) q)) (0 : NVec V.edges.length)

def atEdge (V : VASS Q n) (i : Fin V.edges.length) : NVec V.controlCount :=
  Fin.append (0 : NVec V.stateCount) (hot i)

/-- The first action reserves the source token in the private place
for edge occurrence `i`. The second applies the effect and releases
the destination token. The two control blocks are disjoint for self-loops. -/
noncomputable def encode (V : VASS Q n) : VAS (n + V.controlCount) :=
  { init := V.init.map fun s => Fin.append s.2 (V.atState s.1)
    actions := (List.ofFn fun i : Fin V.edges.length =>
      let a := V.edges.get i
      Fin.append (0 : ZVec n)
        (natToInt (V.atEdge i) - natToInt (V.atState a.src))) ++
      (List.ofFn fun i : Fin V.edges.length =>
        let a := V.edges.get i
        Fin.append a.effect
          (natToInt (V.atState a.dst) - natToInt (V.atEdge i))) }

private theorem encV4_action_cases (V : VASS Q n)
    (v z : NVec (n + V.controlCount)) :
    VAS.Step V.encode.actions v z ↔
      (∃ i : Fin V.edges.length, natToInt z = natToInt v +
        Fin.append (0 : ZVec n)
          (natToInt (V.atEdge i) - natToInt (V.atState (V.edges.get i).src))) ∨
      (∃ i : Fin V.edges.length, natToInt z = natToInt v +
        Fin.append (V.edges.get i).effect
          (natToInt (V.atState (V.edges.get i).dst) - natToInt (V.atEdge i))) := by
  simp only [VAS.Step, encode, List.mem_append, List.mem_ofFn]
  constructor
  · rintro ⟨a, ha, h⟩
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, h⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨_, Or.inl ⟨i, rfl⟩, h⟩
    · exact ⟨_, Or.inr ⟨i, rfl⟩, h⟩

private theorem encV4_missing_token {m : ℕ} {x : NVec n} {c s t : NVec m}
    {a : ZVec n} {z : NVec (n + m)}
    (h : natToInt z = natToInt (Fin.append x c) +
      Fin.append a (natToInt t - natToInt s))
    (k : Fin m) (hc : c k = 0) (ht : t k = 0) (hs : s k = 1) : False := by
  have hk := congrFun h (Fin.natAdd n k)
  simp only [Pi.add_apply, Pi.sub_apply, natToInt_apply, Fin.append_right,
    hc, ht, hs, Nat.cast_zero, Nat.cast_one] at hk
  omega

private theorem encV4_move_token {m : ℕ} {x : NVec n} {s t : NVec m}
    {a : ZVec n} {z : NVec (n + m)} :
    natToInt z = natToInt (Fin.append x s) +
      Fin.append a (natToInt t - natToInt s) ↔
    ∃ y : NVec n, natToInt y = natToInt x + a ∧ z = Fin.append y t := by
  constructor
  · intro h
    let y : NVec n := fun j => z (Fin.castAdd m j)
    refine ⟨y, ?_, ?_⟩
    · funext j
      simpa only [y, Pi.add_apply, natToInt_apply, Fin.append_left] using
        congrFun h (Fin.castAdd m j)
    · funext k
      induction k using Fin.addCases with
      | left j =>
          simp only [Fin.append_left, y]
      | right j =>
          have hj := congrFun h (Fin.natAdd n j)
          simp only [Pi.add_apply, Pi.sub_apply, natToInt_apply, Fin.append_right] at hj
          rw [Fin.append_right]
          omega
  · rintro ⟨y, hy, rfl⟩
    funext k
    induction k using Fin.addCases with
    | left j =>
        simpa only [Pi.add_apply, natToInt_apply, Fin.append_left] using congrFun hy j
    | right j =>
        simp only [Pi.add_apply, Pi.sub_apply, natToInt_apply, Fin.append_right]
        omega

/-- arXiv:2609.15869, Lemma 5.1, finite-control encoding in plan §4.
From a state marking one action can only reserve an outgoing occurrence. -/
theorem encode_step_from_state (V : VASS Q n) (q : Q) (x : NVec n)
    (z : NVec (n + V.controlCount)) :
    VAS.Step V.encode.actions (Fin.append x (V.atState q)) z ↔
      ∃ i : Fin V.edges.length, (V.edges.get i).src = q ∧
        z = Fin.append x (V.atEdge i) := by
  classical
  rw [encV4_action_cases]
  constructor
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · have hq : (V.edges.get i).src = q := by
        by_contra hne
        let f : Q ≃ Fin V.stateCount := @Fintype.equivFin Q V.states
        have hf : f (V.edges.get i).src ≠ f q := fun he => hne (f.injective he)
        apply encV4_missing_token h (Fin.castAdd V.edges.length (f (V.edges.get i).src))
        · rw [atState, Fin.append_left]
          exact if_neg hf
        · simp only [atEdge, Fin.append_left, Pi.zero_apply]
        · simp only [atState, Fin.append_left, f, hot, ↓reduceIte]
      rw [hq] at h
      obtain ⟨y, hy, hz⟩ := encV4_move_token.mp h
      have hyx : y = x := natToInt_injective (by simpa only [add_zero] using hy)
      exact ⟨i, hq, by simpa only [hyx] using hz⟩
    · exfalso
      apply encV4_missing_token h (Fin.natAdd V.stateCount i) <;>
        simp only [atState, atEdge, Fin.append_right, Pi.zero_apply, hot, ↓reduceIte]
  · rintro ⟨i, hq, rfl⟩
    refine Or.inl ⟨i, ?_⟩
    rw [hq]
    exact encV4_move_token.mpr ⟨x, (add_zero _).symm, rfl⟩

/-- arXiv:2609.15869, Lemma 5.1, finite-control encoding in plan §4.
Only the reserved occurrence can finish. A disabled effect leaves a dead end. -/
theorem encode_step_from_edge (V : VASS Q n) (i : Fin V.edges.length)
    (x : NVec n) (z : NVec (n + V.controlCount)) :
    VAS.Step V.encode.actions (Fin.append x (V.atEdge i)) z ↔
      ∃ y : NVec n, natToInt y = natToInt x + (V.edges.get i).effect ∧
        z = Fin.append y (V.atState (V.edges.get i).dst) := by
  rw [encV4_action_cases]
  constructor
  · rintro (⟨j, h⟩ | ⟨j, h⟩)
    · exfalso
      apply encV4_missing_token h
        (Fin.castAdd V.edges.length ((@Fintype.equivFin Q V.states) (V.edges.get j).src)) <;>
        simp only [atEdge, atState, Fin.append_left, Pi.zero_apply, hot, ↓reduceIte]
    · have hji : j = i := by
        by_contra hne
        apply encV4_missing_token h (Fin.natAdd V.stateCount j)
        · simp only [atEdge, Fin.append_right, hot, if_neg hne]
        · simp only [atState, Fin.append_right, Pi.zero_apply]
        · simp only [atEdge, Fin.append_right, hot, ↓reduceIte]
      subst j
      exact encV4_move_token.mp h
  · rintro ⟨y, hy, hz⟩
    exact Or.inr ⟨i, encV4_move_token.mpr ⟨y, hy, hz⟩⟩

private theorem v5_append_parts {m k : ℕ} {x y : NVec m} {u v : NVec k}
    (h : Fin.append x u = Fin.append y v) : x = y ∧ u = v := by
  constructor
  · funext j
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd k j)
  · funext j
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd m j)

private theorem v5_hot_index_eq {m : ℕ} {i j : Fin m}
    (h : hot i = hot j) : i = j := by
  by_contra hij
  have hc := congrFun h i
  simp [hot, hij] at hc

private theorem v5_decode_endpoint (V : VASS Q n) (p : Q) (x : NVec n)
    {z : NVec (n + V.controlCount)}
    (h : Relation.ReflTransGen (VAS.Step V.encode.actions)
      (Fin.append x (V.atState p)) z) :
    (∃ (q : Q) (y : NVec n), z = Fin.append y (V.atState q) ∧
      V.CanReach (p, x) (q, y)) ∨
    (∃ (i : Fin V.edges.length) (y : NVec n), z = Fin.append y (V.atEdge i) ∧
      V.CanReach (p, x) ((V.edges.get i).src, y)) := by
  induction h with
  | refl =>
    exact Or.inl ⟨p, x, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hs ih =>
    rcases ih with ⟨q, y, hz, hr⟩ | ⟨i, y, hz, hr⟩
    · rw [hz] at hs
      obtain ⟨i, hsrc, hnext⟩ := (V.encode_step_from_state q y _).mp hs
      exact Or.inr ⟨i, y, hnext, by simpa only [hsrc] using hr⟩
    · rw [hz] at hs
      obtain ⟨w, hw, hnext⟩ := (V.encode_step_from_edge i y _).mp hs
      have hstep : V.Step ((V.edges.get i).src, y) ((V.edges.get i).dst, w) :=
        ⟨V.edges.get i, List.get_mem V.edges i, rfl, rfl, hw⟩
      exact Or.inl ⟨(V.edges.get i).dst, w, hnext,
        Relation.ReflTransGen.tail hr hstep⟩

private theorem v5_lift_path (V : VASS Q n) {s t : Q × NVec n}
    (h : Relation.ReflTransGen V.Step s t) :
    VAS.CanReach V.encode.actions (Fin.append s.2 (V.atState s.1))
      (Fin.append t.2 (V.atState t.1)) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ hs ih =>
    obtain ⟨a, ha, hsrc, hdst, heffect⟩ := hs
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
    have hreserve : VAS.Step V.encode.actions (Fin.append u.2 (V.atState u.1))
        (Fin.append u.2 (V.atEdge i)) := by
      apply (V.encode_step_from_state u.1 u.2 _).mpr
      exact ⟨i, by simpa only [hi] using hsrc, rfl⟩
    have hfinish : VAS.Step V.encode.actions (Fin.append u.2 (V.atEdge i))
        (Fin.append v.2 (V.atState v.1)) := by
      apply (V.encode_step_from_edge i u.2 _).mpr
      exact ⟨v.2, by simpa only [hi] using heffect, by rw [hi, hdst]⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail ih hreserve) hfinish

/-- arXiv:2609.15869, Lemma 5.1, finite-control encoding in plan §4.
Paths between state markings are exactly complete simulated VASS paths. -/
theorem encode_path_iff (V : VASS Q n) (p q : Q) (x y : NVec n) :
    VAS.CanReach V.encode.actions (Fin.append x (V.atState p))
      (Fin.append y (V.atState q)) ↔ V.CanReach (p, x) (q, y) := by
  constructor
  · intro h
    rcases v5_decode_endpoint V p x h with ⟨r, u, hz, hr⟩ | ⟨i, u, hz, _⟩
    · obtain ⟨hy, hc⟩ := v5_append_parts hz
      unfold atState at hc
      have hh := (v5_append_parts hc).1
      have hq : q = r :=
        (@Fintype.equivFin Q V.states).injective (v5_hot_index_eq hh)
      simpa only [hy, hq] using hr
    · have hc := (v5_append_parts hz).2
      unfold atState atEdge at hc
      have hh := (v5_append_parts hc).1
      have hb := congrFun hh ((@Fintype.equivFin Q V.states) q)
      simp [hot] at hb
  · intro h
    exact v5_lift_path V (s := (p, x)) (t := (q, y)) h

private theorem v5_encoded_reach (V : VASS Q n) (q : Q) (y : NVec n) :
    (q, y) ∈ V.ReachSet ↔ Fin.append y (V.atState q) ∈ V.encode.ReachSet := by
  constructor
  · rintro ⟨s, hs, hr⟩
    refine ⟨Fin.append s.2 (V.atState s.1), ?_, ?_⟩
    · change Fin.append s.2 (V.atState s.1) ∈
        V.init.map (fun t => Fin.append t.2 (V.atState t.1))
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
    · exact (V.encode_path_iff s.1 q s.2 y).mpr hr
  · rintro ⟨z, hz, hr⟩
    change z ∈ V.init.map (fun t => Fin.append t.2 (V.atState t.1)) at hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    exact ⟨s, hs, (V.encode_path_iff s.1 q s.2 y).mp hr⟩

private theorem v5_cast_reach {a b : ℕ} (h : a = b) (U : VAS a) (z : NVec b) :
    (z ∘ Fin.cast h) ∈ U.ReachSet ↔ z ∈ (h ▸ U : VAS b).ReachSet := by
  subst b
  exact Iff.rfl

/-- arXiv:2609.15869, Lemma 5.1, finite-control encoding in plan §4.
Reassociation moves the child auxiliary zeroes and the final state marking
into one fixed suffix of the frozen boundary. -/
theorem encode_exact_slice {d e : ℕ} (V : VASS Q (d + e)) (out : Q) :
    ∃ W : VAS (d + (e + V.controlCount)), ∀ x : NVec d,
      x ∈ V.slice out ↔
        Fin.append x (Fin.append (0 : NVec e) (V.atState out)) ∈ W.ReachSet := by
  let hdim : (d + e) + V.controlCount = d + (e + V.controlCount) :=
    Nat.add_assoc d e V.controlCount
  refine ⟨(hdim ▸ V.encode : VAS (d + (e + V.controlCount))), ?_⟩
  intro x
  refine (v5_encoded_reach V out (Fin.append x (0 : NVec e))).trans ?_
  rw [Fin.append_assoc]
  exact v5_cast_reach hdim V.encode _

end VASS

/-- arXiv:2609.15869, Lemma 5.1 to Theorem 5.3, plan §§2, 4.
Encode finite control in the exact extra coordinates of `IsVASSection`. -/
theorem vassSection_isVASSection {d : ℕ} {X : Set (NVec d)}
    (h : IsVASSSection X) : IsVASSection X := by
  obtain ⟨e, Q, V, out, rfl⟩ := h
  obtain ⟨W, hW⟩ := V.encode_exact_slice out
  exact ⟨e + V.controlCount, W, Fin.append (0 : NVec e) (V.atState out), hW⟩

end BvasReach.M4
