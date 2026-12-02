import BvasReach.M4.Geometry.VAS
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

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

open Relation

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

private theorem enumerated {A : Type} [Fintype A] (a : A) : a ∈ enumerate A :=
  List.mem_ofFn.mpr ⟨(Fintype.equivFin A) a, (Fintype.equivFin A).symm_apply_apply a⟩

private theorem fromInit {V : VASS Q n} {s} (h : s ∈ V.init) : s ∈ V.ReachSet :=
  ⟨s, h, ReflTransGen.refl⟩

private theorem along {V : VASS Q n} {s t} (hs : s ∈ V.ReachSet)
    (h : V.CanReach s t) : t ∈ V.ReachSet := by
  obtain ⟨z, hz, p⟩ := hs
  exact ⟨z, hz, ReflTransGen.trans p h⟩

private theorem advance {V : VASS Q n} {s t} (hs : s ∈ V.ReachSet)
    (h : V.Step s t) : t ∈ V.ReachSet :=
  along hs (ReflTransGen.single h)

private theorem fire {V : VASS Q n} (a : VASSEdge Q n) (ha : a ∈ V.edges)
    {x y} (h : natToInt y = natToInt x + a.effect) : V.Step (a.src, x) (a.dst, y) :=
  ⟨a, ha, rfl, rfl, h⟩

private theorem reachInd {V : VASS Q n} (P : Q → NVec n → Prop)
    (initial : ∀ s ∈ V.init, P s.1 s.2)
    (edge : ∀ a ∈ V.edges, ∀ x y, natToInt y = natToInt x + a.effect →
      P a.src x → P a.dst y) {s} (hs : s ∈ V.ReachSet) : P s.1 s.2 := by
  obtain ⟨t, ht, h⟩ := hs
  change ReflTransGen V.Step t s at h
  induction h with
  | refl => exact initial t ht
  | tail _ step ih =>
    obtain ⟨a, ha, hp, hq, he⟩ := step
    rw [← hq]
    apply edge a ha _ _ he
    rwa [hp]

private theorem mapRun {S : Type} {m : ℕ} {V : VASS Q n} {W : VASS S m}
    (f : Q → S) (g : NVec n → NVec m)
    (edge : ∀ a ∈ V.edges, ∀ x y, natToInt y = natToInt x + a.effect →
      W.Step (f a.src, g x) (f a.dst, g y))
    {s t} (h : V.CanReach s t) : W.CanReach (f s.1, g s.2) (f t.1, g t.2) := by
  refine ReflTransGen.lift (r := V.Step) (p := W.Step)
    (fun z => (f z.1, g z.2)) ?_ s t h
  rintro u v ⟨a, ha, hp, hq, he⟩
  simpa only [hp, hq] using edge a ha u.2 v.2 he

private theorem splitAppend {m k : ℕ} (w : NVec (m + k)) :
    ∃ (u : NVec m) (v : NVec k), w = Fin.append u v :=
  ⟨_, _, (Fin.append_castAdd_natAdd (f := w)).symm⟩

private theorem appendEq {A : Type} {m k : ℕ} {u x : Fin m → A} {v y : Fin k → A} :
    Fin.append u v = Fin.append x y ↔ u = x ∧ v = y := by
  constructor
  · intro h
    constructor
    · funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd k i)
    · funext i
      simpa only [Fin.append_right] using congrFun h (Fin.natAdd m i)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem appendZero {A : Type} [Zero A] {m k : ℕ} :
    Fin.append (0 : Fin m → A) (0 : Fin k → A) = 0 := by
  funext i
  induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]

private theorem appendAdd {A : Type} [Add A] {m k : ℕ}
    (x u : Fin m → A) (y v : Fin k → A) :
    Fin.append x y + Fin.append u v = Fin.append (x + u) (y + v) := by
  funext i
  induction i using Fin.addCases <;> simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

private theorem castAppend {m k : ℕ} (x : NVec m) (y : NVec k) :
    natToInt (Fin.append x y) = Fin.append (natToInt x) (natToInt y) := by
  funext i
  induction i using Fin.addCases <;> simp only [natToInt_apply, Fin.append_left, Fin.append_right]

private theorem appendUpdate {m k : ℕ} {x y : NVec m} {u v : NVec k}
    {a : ZVec m} {b : ZVec k} :
    natToInt (Fin.append y v) = natToInt (Fin.append x u) + Fin.append a b ↔
      natToInt y = natToInt x + a ∧ natToInt v = natToInt u + b := by
  simp only [castAppend, appendAdd, appendEq]

def blocks {A : Type} {m : ℕ} (x : Fin d → A) (u v : Fin m → A) :=
  Fin.append x (Fin.append u v)

private theorem splitBlocks {m : ℕ} (w : NVec (d + (m + m))) :
    ∃ (x : NVec d) (u v : NVec m), w = blocks x u v := by
  obtain ⟨x, b, rfl⟩ := splitAppend (m := d) w
  obtain ⟨u, v, rfl⟩ := splitAppend (m := m) b
  exact ⟨x, u, v, rfl⟩

private theorem blocksUpdate {m : ℕ} {x y : NVec d} {u v s t : NVec m}
    {a : ZVec d} {b c : ZVec m} :
    natToInt (blocks y s t) = natToInt (blocks x u v) + blocks a b c ↔
      natToInt y = natToInt x + a ∧ natToInt s = natToInt u + b ∧
      natToInt t = natToInt v + c := by
  simp only [blocks, appendUpdate]

private abbrev pad (e : ℕ) (u : NVec d) := Fin.append u (0 : NVec e)

private theorem padZero : pad e (0 : NVec d) = 0 := appendZero

private theorem padAdd (a b : NVec d) : pad e (a + b) = pad e a + pad e b := by
  simp only [pad, appendAdd, add_zero]

private def hot {m : ℕ} (i : Fin m) : NVec m := fun j => if j = i then 1 else 0
private def unitZ {m : ℕ} (i : Fin m) : ZVec m := fun j => if j = i then 1 else 0

private theorem hotCast (i : Fin d) : natToInt (hot i) = unitZ i := by
  funext j
  by_cases h : j = i <;> simp [natToInt_apply, hot, unitZ, h]

abbrev CopySpace (d e : ℕ) := (d + e) + (d + e)
abbrev DeltaState (Q : Type) := Option (Option (Q × Q))

def pairState (p q : Q) : DeltaState Q := some (some (p, q))
def transferState (Q : Type) : DeltaState Q := some none
def deltaOut (Q : Type) : DeltaState Q := none

private def paired (d : ℕ) (s t : Q × NVec n) :=
  (pairState s.1 t.1, blocks (0 : NVec d) s.2 t.2)

private def leftCopy (d : ℕ) (q : Q) (a : VASSEdge Q n) :
    VASSEdge (DeltaState Q) (d + (n + n)) :=
  ⟨pairState a.src q, blocks 0 a.effect 0, pairState a.dst q⟩

private def rightCopy (d : ℕ) (p : Q) (a : VASSEdge Q n) :
    VASSEdge (DeltaState Q) (d + (n + n)) :=
  ⟨pairState p a.src, blocks 0 0 a.effect, pairState p a.dst⟩

private def enter (out : Q) : VASSEdge (DeltaState Q) n :=
  ⟨pairState out out, 0, transferState Q⟩

private def leave (Q : Type) (m : ℕ) (r : ZVec d) : VASSEdge (DeltaState Q) (d + (m + m)) :=
  ⟨transferState Q, blocks r 0 0, deltaOut Q⟩

noncomputable def binaryDelta (V : VASS Q (d + e)) (out : Q) (r : ZVec d) :
    VASS (DeltaState Q) (d + CopySpace d e) := by
  letI : Fintype Q := V.states
  let qs := enumerate Q
  let loops : List (VASSEdge (DeltaState Q) (d + CopySpace d e)) :=
    (enumerate (Fin d)).flatMap fun i =>
      let take : ZVec (d + e) := Fin.append (-unitZ i) (0 : ZVec e)
      [⟨transferState Q, blocks (unitZ i) take 0, transferState Q⟩,
       ⟨transferState Q, blocks (unitZ i) 0 take, transferState Q⟩]
  exact
    { states := inferInstance
      init := V.init.flatMap fun s => V.init.map (paired d s)
      edges := (qs.flatMap fun q => V.edges.map (leftCopy d q)) ++
        (qs.flatMap fun p => V.edges.map (rightCopy d p)) ++
        [enter out] ++ loops ++ [leave Q (d + e) r] }

-- A common description of both kinds of transfer. The unused debit is zero.
private def debit (Q : Type) (e : ℕ) (a b : NVec d) :
    VASSEdge (DeltaState Q) (d + CopySpace d e) :=
  ⟨transferState Q, blocks (natToInt (a + b)) (-natToInt (pad e a))
    (-natToInt (pad e b)), transferState Q⟩

private theorem negCastPad (a : NVec d) :
    -natToInt (pad e a) = Fin.append (-natToInt a) (0 : ZVec e) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [pad, Pi.neg_apply, natToInt_apply, Fin.append_left, Fin.append_right,
      Pi.zero_apply, Nat.cast_zero, neg_zero]

private theorem debitUpdate (a b : NVec d) {x y : NVec d} {s t u v : NVec (d + e)} :
    natToInt (blocks y s t) = natToInt (blocks x u v) + (debit Q e a b).effect ↔
      y = x + (a + b) ∧ s + pad e a = u ∧ t + pad e b = v := by
  simp only [debit, blocksUpdate, ← sub_eq_add_neg, eq_sub_iff_add_eq,
    ← natToInt_add, natToInt_eq_iff]

section
variable (V : VASS Q (d + e)) (out : Q) (r : ZVec d)

private theorem deltaEdges (z : VASSEdge (DeltaState Q) (d + CopySpace d e)) :
    z ∈ (binaryDelta V out r).edges ↔
      (∃ q, ∃ a ∈ V.edges, leftCopy d q a = z) ∨
      (∃ p, ∃ a ∈ V.edges, rightCopy d p a = z) ∨
      z = enter out ∨
      (∃ i : Fin d, z = debit Q e (hot i) 0 ∨ z = debit Q e 0 (hot i)) ∨
      z = leave Q (d + e) r := by
  simp only [binaryDelta, List.mem_append, List.mem_flatMap, List.mem_map, enumerated,
    true_and, List.mem_cons, List.not_mem_nil, or_false, or_assoc, debit, add_zero,
    zero_add, negCastPad, hotCast, natToInt_zero, neg_zero, appendZero]

-- Reconstruct the two original child markings by adding the cumulative
-- withdrawals to their residuals. This invariant also covers dirty exits.
private def account (k : DeltaState Q) (x : NVec d) (u v : NVec (d + e)) : Prop :=
  match k with
  | some (some (p, q)) => x = 0 ∧ (p, u) ∈ V.ReachSet ∧ (q, v) ∈ V.ReachSet
  | some none => ∃ a b, x = a + b ∧
      (out, u + pad e a) ∈ V.ReachSet ∧ (out, v + pad e b) ∈ V.ReachSet
  | none => ∃ a b, natToInt x = natToInt (a + b) + r ∧
      (out, u + pad e a) ∈ V.ReachSet ∧ (out, v + pad e b) ∈ V.ReachSet

private theorem accounted {k x u v}
    (h : (k, blocks x u v) ∈ (binaryDelta V out r).ReachSet) :
    account V out r k x u v := by
  let P (p : DeltaState Q) (w : NVec (d + CopySpace d e)) :=
    ∀ y s t, w = blocks y s t → account V out r p y s t
  have H : P k (blocks x u v) := by
    refine reachInd P ?_ ?_ h
    · intro z hz
      simp only [binaryDelta, List.mem_flatMap, List.mem_map] at hz
      obtain ⟨l, hl, t, ht, rfl⟩ := hz
      intro y s v eq
      change blocks 0 l.2 t.2 = blocks y s v at eq
      simp only [blocks, appendEq] at eq
      obtain ⟨rfl, rfl, rfl⟩ := eq
      exact ⟨rfl, fromInit hl, fromInit ht⟩
    · intro z hz w w' he ih y s t hw'
      obtain ⟨g, l, k, rfl⟩ := splitBlocks (d := d) (m := d + e) w
      specialize ih g l k rfl
      subst w'
      have loopCase (a b : NVec d) (eq : z = debit Q e a b) :
          account V out r z.dst y s t := by
        subst z
        obtain ⟨j, f, hg, hl, hk⟩ := ih
        obtain ⟨hy, hs, ht⟩ := (debitUpdate a b).mp he
        refine ⟨a + j, b + f, ?_, ?_, ?_⟩
        · rw [hy, hg]; ac_rfl
        · rw [padAdd, ← add_assoc, hs]; exact hl
        · rw [padAdd, ← add_assoc, ht]; exact hk
      rcases (deltaEdges V out r z).mp hz with
        ⟨q, a, ha, rfl⟩ | ⟨p, a, ha, rfl⟩ | rfl | ⟨i, hi | hi⟩ | rfl
      · obtain ⟨hy, hs, ht⟩ := blocksUpdate.mp he
        simp only [add_zero, natToInt_eq_iff] at hy ht
        subst t
        exact ⟨hy.trans ih.1, advance ih.2.1 ⟨a, ha, rfl, rfl, hs⟩, ih.2.2⟩
      · obtain ⟨hy, hs, ht⟩ := blocksUpdate.mp he
        simp only [add_zero, natToInt_eq_iff] at hy hs
        subst s
        exact ⟨hy.trans ih.1, ih.2.1, advance ih.2.2 ⟨a, ha, rfl, rfl, ht⟩⟩
      · have same := natToInt_injective (he.trans (add_zero _))
        simp only [blocks, appendEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        obtain ⟨hg, hl, hk⟩ := ih
        exact ⟨0, 0, by simpa only [add_zero] using hg,
          by simpa only [padZero, add_zero] using hl,
          by simpa only [padZero, add_zero] using hk⟩
      · exact loopCase _ _ hi
      · exact loopCase _ _ hi
      · obtain ⟨hy, hs, ht⟩ := blocksUpdate.mp he
        simp only [add_zero, natToInt_eq_iff] at hs ht
        subst s
        subst t
        obtain ⟨j, f, hg, hl, hk⟩ := ih
        exact ⟨j, f, by simpa only [hg] using hy, hl, hk⟩
  exact H x u v rfl

private theorem pairReach {s t : Q × NVec (d + e)}
    (hs : s ∈ V.ReachSet) (ht : t ∈ V.ReachSet) :
    paired d s t ∈ (binaryDelta V out r).ReachSet := by
  let D := binaryDelta V out r
  obtain ⟨l, hl, pl⟩ := hs
  obtain ⟨k, hk, pk⟩ := ht
  have left : D.CanReach (paired d l k) (paired d s k) := by
    refine mapRun (fun p => pairState p k.1) (fun u => blocks (0 : NVec d) u k.2) ?_ pl
    intro a ha x y he
    exact fire (leftCopy d k.1 a) ((deltaEdges V out r _).2 (.inl ⟨_, a, ha, rfl⟩))
      (blocksUpdate.mpr ⟨(add_zero _).symm, he, (add_zero _).symm⟩)
  have right : D.CanReach (paired d s k) (paired d s t) := by
    refine mapRun (pairState s.1) (fun v => blocks (0 : NVec d) s.2 v) ?_ pk
    intro a ha x y he
    exact fire (rightCopy d s.1 a) ((deltaEdges V out r _).2 (.inr (.inl ⟨_, a, ha, rfl⟩)))
      (blocksUpdate.mpr ⟨(add_zero _).symm, (add_zero _).symm, he⟩)
  refine ⟨paired d l k, ?_, ReflTransGen.trans left right⟩
  exact List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨k, hk, rfl⟩⟩

private theorem generated (P : NVec d → Prop) (base : P 0)
    (add : ∀ a b, P a → P b → P (a + b)) (unit : ∀ i, P (hot i)) (x : NVec d) : P x := by
  -- CHECK: Pi.single_induction (transitive import)
  apply Pi.single_induction (M := fun _ : Fin d => ℕ) P x base add
  intro i k
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have one : (Pi.single i (1 : ℕ) : NVec d) = hot i :=
      funext (Pi.single_apply i 1)
    rw [Nat.succ_eq_add_one, Pi.single_add, one]
    exact add _ _ ih (unit i)

private theorem withdraw (a b x : NVec d) (l k : NVec (d + e)) :
    (binaryDelta V out r).CanReach
      (transferState Q, blocks x (l + pad e a) (k + pad e b))
      (transferState Q, blocks (x + (a + b)) l k) := by
  let T (g : NVec d) (s t : NVec (d + e)) := (transferState Q, blocks g s t)
  let P (j f : NVec d) := ∀ g s t, (binaryDelta V out r).CanReach
    (T g (s + pad e j) (t + pad e f)) (T (g + (j + f)) s t)
  have base : P 0 0 := by
    intro g s t
    simp only [padZero, add_zero]
    exact ReflTransGen.refl
  have plus {i j k l : NVec d} (h : P i j) (h' : P k l) : P (i + k) (j + l) := by
    intro g s t
    have path := ReflTransGen.trans (h g (s + pad e k) (t + pad e l)) (h' (g + (i + j)) s t)
    simpa only [CanReach, padAdd, add_assoc, add_comm, add_left_comm] using path
  have one (i j : NVec d) (hm : debit Q e i j ∈ (binaryDelta V out r).edges) : P i j := by
    intro g s t
    exact ReflTransGen.single (fire _ hm ((debitUpdate i j).2 ⟨rfl, rfl, rfl⟩))
  have pureRuns (z : NVec d) : P z 0 ∧ P 0 z := by
    refine generated (fun f => P f 0 ∧ P 0 f) ⟨base, base⟩ ?_ ?_ z
    · intro u v hu hv
      exact ⟨by simpa only [add_zero] using plus hu.1 hv.1,
        by simpa only [add_zero] using plus hu.2 hv.2⟩
    · intro i
      constructor
      · exact one _ _ ((deltaEdges V out r _).2 (.inr (.inr (.inr (.inl ⟨i, .inl rfl⟩)))))
      · exact one _ _ ((deltaEdges V out r _).2 (.inr (.inr (.inr (.inl ⟨i, .inr rfl⟩)))))
  have both : P a b := by
    simpa only [add_zero, zero_add] using plus (pureRuns a).1 (pureRuns b).2
  exact both x l k

theorem binaryDelta_slice_iff (x : NVec d) :
    x ∈ (binaryDelta V out r).slice (deltaOut Q) ↔
      ∃ u ∈ V.slice out, ∃ v ∈ V.slice out,
        natToInt x = natToInt u + natToInt v + r := by
  let D := binaryDelta V out r
  have clean : Fin.append x (0 : NVec (CopySpace d e)) = blocks x (0 : NVec (d + e)) 0 := by
    simp only [blocks, appendZero]
  change (deltaOut Q, Fin.append x (0 : NVec (CopySpace d e))) ∈ D.ReachSet ↔ _
  rw [clean]
  constructor
  · intro h
    obtain ⟨a, b, he, ha, hb⟩ := accounted V out r h
    simp only [zero_add] at ha hb
    exact ⟨a, ha, b, hb, by simpa only [natToInt_add] using he⟩
  · rintro ⟨a, ha, b, hb, he⟩
    have pair : paired d (out, pad e a) (out, pad e b) ∈ D.ReachSet :=
      pairReach V out r ha hb
    have entry : (transferState Q, blocks 0 (pad e a) (pad e b)) ∈ D.ReachSet :=
      advance pair (fire (enter out) ((deltaEdges V out r _).2 (.inr (.inr (.inl rfl))))
        (add_zero _).symm)
    have path := withdraw V out r a b 0 0 0
    simp only [zero_add] at path
    apply advance (along entry path)
    apply fire (leave Q (d + e) r) ((deltaEdges V out r _).2 (.inr (.inr (.inr (.inr rfl)))))
    exact blocksUpdate.mpr ⟨by simpa only [natToInt_add] using he,
      (add_zero _).symm, (add_zero _).symm⟩

end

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
      init := (ids.flatMap fun i => (V i).init.map fun s => (some (i, s.1), s.2)) ++
        seeds.map fun x => (none, pad e x)
      edges := internal ++ exits ++ suffixes }

section
variable {I : Type} [Fintype I] [Fintype Q]
variable (V : I → VASS Q (d + e)) (out : I → Q)
variable (seeds : List (NVec d)) (unary : List (ZVec d))

private theorem joinInit (s : Option (I × Q) × NVec (d + e)) :
    s ∈ (joinAtOutput V out seeds unary).init ↔
      (∃ i, ∃ t ∈ (V i).init, (some (i, t.1), t.2) = s) ∨
      (∃ y ∈ seeds, (none, pad e y) = s) := by
  simp only [joinAtOutput, List.mem_append, List.mem_flatMap, List.mem_map, enumerated, true_and]

private theorem joinEdges (b : VASSEdge (Option (I × Q)) (d + e)) :
    b ∈ (joinAtOutput V out seeds unary).edges ↔
      (∃ i, ∃ a ∈ (V i).edges, VASSEdge.mk (some (i, a.src)) a.effect (some (i, a.dst)) = b) ∨
      (∃ i, VASSEdge.mk (some (i, out i)) 0 none = b) ∨
      (∃ a ∈ unary, VASSEdge.mk none (Fin.append a (0 : ZVec e)) none = b) := by
  simp only [joinAtOutput, List.mem_append, List.mem_flatMap, List.mem_map, enumerated,
    true_and, or_assoc]

theorem joinAtOutput_slice_iff (x : NVec d) :
    x ∈ (joinAtOutput V out seeds unary).slice none ↔
      ∃ y : NVec d, (y ∈ seeds ∨ ∃ i, y ∈ (V i).slice (out i)) ∧
        VAS.CanReach unary y x := by
  let J := joinAtOutput V out seeds unary
  let clean (y : NVec d) : Option (I × Q) × NVec (d + e) := (none, pad e y)
  have ji := joinInit V out seeds unary
  have je := joinEdges V out seeds unary
  constructor
  · intro hx
    let Good (z : NVec d) := ∃ y : NVec d,
      (y ∈ seeds ∨ ∃ i, y ∈ (V i).slice (out i)) ∧ VAS.CanReach unary y z
    let Inv (p : Option (I × Q)) (w : NVec (d + e)) := match p with
      | some (i, q) => (q, w) ∈ (V i).ReachSet
      | none => ∀ z, w = pad e z → Good z
    have H : Inv none (pad e x) := by
      refine reachInd (V := J) Inv ?_ ?_ (s := clean x) hx
      · intro s hs
        rcases (ji s).1 hs with ⟨i, t, ht, rfl⟩ | ⟨y, hy, rfl⟩
        · exact fromInit ht
        · intro z hz
          obtain rfl := (appendEq.mp hz).1
          exact ⟨_, Or.inl hy, ReflTransGen.refl⟩
      · intro b hb u v he ih
        rcases (je b).1 hb with ⟨i, a, ha, rfl⟩ | ⟨i, rfl⟩ | ⟨a, ha, rfl⟩
        · exact advance ih ⟨a, ha, rfl, rfl, he⟩
        · have hv := natToInt_injective (he.trans (add_zero _))
          intro z hz
          have hu : u = pad e z := hv.symm.trans hz
          rw [hu] at ih
          exact ⟨z, Or.inr ⟨i, ih⟩, ReflTransGen.refl⟩
        · intro z hz
          change v = pad e z at hz
          subst v
          obtain ⟨y, c, rfl⟩ := splitAppend (m := d) u
          obtain ⟨hy, hc⟩ := appendUpdate.mp he
          simp only [add_zero, natToInt_eq_iff] at hc
          subst c
          obtain ⟨w, hw, path⟩ := ih y rfl
          exact ⟨w, hw, ReflTransGen.tail path (show VAS.Step unary y z from ⟨a, ha, hy⟩)⟩
    exact H x rfl
  · rintro ⟨y, origin, path⟩
    have start : clean y ∈ J.ReachSet := by
      rcases origin with hy | ⟨i, hi⟩
      · exact fromInit ((ji _).2 (.inr ⟨y, hy, rfl⟩))
      · obtain ⟨s, hs, run⟩ := hi
        have tagged : J.CanReach (some (i, s.1), s.2) (some (i, out i), pad e y) := by
          refine mapRun (fun q => some (i, q)) id ?_ run
          intro a ha u v he
          exact fire ⟨some (i, a.src), a.effect, some (i, a.dst)⟩
            ((je _).2 (.inl ⟨i, a, ha, rfl⟩)) he
        exact ⟨_, (ji _).2 (.inl ⟨i, s, hs, rfl⟩), ReflTransGen.tail tagged
          (fire ⟨some (i, out i), 0, none⟩ ((je _).2 (.inr (.inl ⟨i, rfl⟩))) (add_zero _).symm)⟩
    apply along start
    refine ReflTransGen.lift (r := VAS.Step unary) (p := J.Step) clean ?_ y x path
    rintro u v ⟨a, ha, he⟩
    exact fire ⟨none, Fin.append a (0 : ZVec e), none⟩ ((je _).2 (.inr (.inr ⟨a, ha, rfl⟩)))
      (appendUpdate.mpr ⟨he, (add_zero _).symm⟩)

end
end VASS

def IsVASSSection {d : ℕ} (X : Set (NVec d)) : Prop :=
  ∃ (e : ℕ) (Q : Type) (V : VASS Q (d + e)) (out : Q), X = V.slice out

namespace VASS

open Relation

variable {Q : Type} {n : ℕ}

abbrev stateCount (V : VASS Q n) := @Fintype.card Q V.states
abbrev controlCount (V : VASS Q n) := V.stateCount + V.edges.length

noncomputable def atState (V : VASS Q n) (q : Q) : NVec V.controlCount :=
  Fin.append (hot ((@Fintype.equivFin Q V.states) q)) (0 : NVec V.edges.length)

def atEdge (V : VASS Q n) (i : Fin V.edges.length) : NVec V.controlCount :=
  Fin.append (0 : NVec V.stateCount) (hot i)

private abbrev Place (V : VASS Q n) := Q ⊕ Fin V.edges.length

private noncomputable def mark (V : VASS Q n) : Place V → NVec V.controlCount
  | .inl q => V.atState q
  | .inr i => V.atEdge i

private noncomputable def slot (V : VASS Q n) : Place V → Fin V.controlCount
  | .inl q => Fin.castAdd V.edges.length ((@Fintype.equivFin Q V.states) q)
  | .inr i => Fin.natAdd V.stateCount i

private theorem readMark (V : VASS Q n) (a b : Place V) :
    mark V a (slot V b) = by classical exact if b = a then 1 else 0 := by
  classical
  cases a <;> cases b <;>
    simp [mark, slot, atState, atEdge, hot, Fin.append_left, Fin.append_right]

private theorem markInj (V : VASS Q n) : Function.Injective (mark V) := by
  classical
  intro a b h
  by_contra hn
  have eq := congrFun h (slot V a)
  simp [readMark, hn] at eq

-- Every action changes places. Testing the consumed coordinate suffices,
-- irrespective of which of the two kinds of action we are decoding.
private theorem tokenUpdate (V : VASS Q n) (a b k : Place V) (c : NVec V.controlCount)
    (hne : a ≠ b) :
    natToInt c = natToInt (mark V k) + (natToInt (mark V b) - natToInt (mark V a)) ↔
      k = a ∧ c = mark V b := by
  classical
  have cancel : natToInt (mark V a) + (natToInt (mark V b) - natToInt (mark V a)) =
      natToInt (mark V b) := by rw [add_comm, sub_add_cancel]
  constructor
  · intro h
    have hk : k = a := by
      by_contra hn
      have neg := congrFun h (slot V a)
      simp only [natToInt_apply, Pi.add_apply, Pi.sub_apply, readMark, if_neg hne,
        if_neg (Ne.symm hn), ↓reduceIte, Nat.cast_zero, Nat.cast_one] at neg
      omega
    subst k
    exact ⟨rfl, natToInt_injective (h.trans cancel)⟩
  · rintro ⟨rfl, rfl⟩
    exact cancel.symm

private noncomputable def action (V : VASS Q n) (a b : Place V) (f : ZVec n) :=
  Fin.append f (natToInt (mark V b) - natToInt (mark V a))

noncomputable def encode (V : VASS Q n) : VAS (n + V.controlCount) :=
  { init := V.init.map fun s => Fin.append s.2 (V.atState s.1)
    actions := (List.ofFn fun i : Fin V.edges.length =>
      action V (.inl (V.edges.get i).src) (.inr i) 0) ++
      (List.ofFn fun i : Fin V.edges.length =>
        action V (.inr i) (.inl (V.edges.get i).dst) (V.edges.get i).effect) }

private theorem choiceUpdate {m : ℕ} (A B : Fin m → ZVec n) (x y : NVec n) :
    VAS.Step (List.ofFn A ++ List.ofFn B) x y ↔
      (∃ i, natToInt y = natToInt x + A i) ∨ (∃ i, natToInt y = natToInt x + B i) := by
  simp only [VAS.Step, List.mem_append, List.mem_ofFn]
  constructor
  · rintro ⟨a, (⟨i, rfl⟩ | ⟨i, rfl⟩), h⟩
    · exact .inl ⟨i, h⟩
    · exact .inr ⟨i, h⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩)
    · exact ⟨_, .inl ⟨i, rfl⟩, h⟩
    · exact ⟨_, .inr ⟨i, rfl⟩, h⟩

private theorem codedStep (V : VASS Q n) (k : Place V) (x y : NVec n)
    (c : NVec V.controlCount) :
    VAS.Step V.encode.actions (Fin.append x (mark V k)) (Fin.append y c) ↔
      (∃ i, y = x ∧ k = .inl (V.edges.get i).src ∧ c = V.atEdge i) ∨
      (∃ i, natToInt y = natToInt x + (V.edges.get i).effect ∧
        k = .inr i ∧ c = V.atState (V.edges.get i).dst) := by
  have reserve (i : Fin V.edges.length) :=
    tokenUpdate V (.inl (V.edges.get i).src) (.inr i) k c (by intro h; cases h)
  have finish (i : Fin V.edges.length) :=
    tokenUpdate V (.inr i) (.inl (V.edges.get i).dst) k c (by intro h; cases h)
  simp only [encode, choiceUpdate, action, appendUpdate, reserve, finish, add_zero,
    natToInt_eq_iff] <;> exact Iff.rfl

private def owner (V : VASS Q n) : Place V → Q
  | .inl q => q
  | .inr i => (V.edges.get i).src

private theorem decodeRun (V : VASS Q n) {s : Q × NVec n} (hs : s ∈ V.init) {z}
    (h : VAS.CanReach V.encode.actions (Fin.append s.2 (V.atState s.1)) z) :
    ∃ k y, z = Fin.append y (mark V k) ∧ (owner V k, y) ∈ V.ReachSet := by
  change ReflTransGen (VAS.Step V.encode.actions) _ z at h
  induction h with
  | refl => exact ⟨.inl s.1, s.2, rfl, fromInit hs⟩
  | @tail mid z _ step ih =>
    obtain ⟨k, x, rfl, hr⟩ := ih
    obtain ⟨y, c, rfl⟩ := splitAppend (m := n) z
    rcases (codedStep V k x y c).mp step with ⟨i, hy, hk, hc⟩ | ⟨i, he, hk, hc⟩
    · subst k
      subst y
      subst c
      exact ⟨.inr i, _, rfl, hr⟩
    · subst k
      subst c
      exact ⟨.inl (V.edges.get i).dst, y, rfl,
        advance hr ⟨_, List.get_mem V.edges i, rfl, rfl, he⟩⟩

private theorem liftEncoded (V : VASS Q n) {s t : Q × NVec n} (h : V.CanReach s t) :
    VAS.CanReach V.encode.actions (Fin.append s.2 (V.atState s.1))
      (Fin.append t.2 (V.atState t.1)) := by
  change ReflTransGen V.Step s t at h
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail u v _ step ih =>
    obtain ⟨a, ha, hp, hq, he⟩ := step
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    have firstStep := (codedStep V (.inl u.1) u.2 u.2 (V.atEdge i)).2
      (.inl ⟨i, rfl, congrArg Sum.inl hp.symm, rfl⟩)
    have secondStep := (codedStep V (.inr i) u.2 v.2 (V.atState v.1)).2
      (.inr ⟨i, he, rfl, congrArg V.atState hq.symm⟩)
    exact ReflTransGen.tail (ReflTransGen.tail ih firstStep) secondStep

private theorem encodedReach (V : VASS Q n) (q : Q) (y : NVec n) :
    (q, y) ∈ V.ReachSet ↔ Fin.append y (V.atState q) ∈ V.encode.ReachSet := by
  constructor
  · rintro ⟨s, hs, run⟩
    exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, liftEncoded V run⟩
  · rintro ⟨z, hz, run⟩
    change z ∈ V.init.map (fun s => Fin.append s.2 (V.atState s.1)) at hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    obtain ⟨k, u, eq, hu⟩ := decodeRun V hs run
    obtain ⟨hy, hc⟩ := appendEq.mp eq
    have hk : Sum.inl q = k := markInj V hc
    subst k
    subst u
    exact hu

private theorem castReach {a b : ℕ} (h : a = b) (U : VAS a) (z : NVec b) :
    (z ∘ Fin.cast h) ∈ U.ReachSet ↔ z ∈ (h ▸ U : VAS b).ReachSet := by
  subst b
  exact Iff.rfl

end VASS

theorem vassSection_isVASSection {d : ℕ} {X : Set (NVec d)}
    (h : IsVASSSection X) : IsVASSection X := by
  obtain ⟨e, Q, V, out, rfl⟩ := h
  let dim := Nat.add_assoc d e V.controlCount
  refine ⟨e + V.controlCount, (dim ▸ V.encode : VAS (d + (e + V.controlCount))),
    Fin.append (0 : NVec e) (V.atState out), ?_⟩
  intro x
  refine (VASS.encodedReach V out (Fin.append x (0 : NVec e))).trans ?_
  rw [Fin.append_assoc]
  exact VASS.castReach dim V.encode _

end BvasReach.M4
