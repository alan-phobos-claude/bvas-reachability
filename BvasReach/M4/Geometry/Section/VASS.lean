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

/-- arXiv:2609.15869, Lemma 5.1, Proof 5.2, plan §§2, 4. At *every*
product state, the two whole vectors are independently reachable. This
includes arbitrary residual auxiliary values and zero-step runs. -/
theorem binaryDelta_pair_iff (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (p q : Q) (x : NVec d) (u v : NVec (d + e)) :
    (pairState p q, blocks x u v) ∈ (binaryDelta V out r).ReachSet ↔
      x = 0 ∧ (p, u) ∈ V.ReachSet ∧ (q, v) ∈ V.ReachSet := by
  sorry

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
  sorry

/-- arXiv:2609.15869, Lemma 5.1, binary rule image, plan §§2, 4.
A clean exit forces complete transfer and clean child sections. -/
theorem binaryDelta_slice_iff (V : VASS Q (d + e)) (out : Q) (r : ZVec d)
    (x : NVec d) :
    x ∈ (binaryDelta V out r).slice (deltaOut Q) ↔
      ∃ u ∈ V.slice out, ∃ v ∈ V.slice out,
        natToInt x = natToInt u + natToInt v + r := by
  sorry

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

/-- arXiv:2609.15869, Lemma 5.1, disjoint unions, plan §2. Empty seed
and unary lists give the finite union, including the empty union. With
suffixes, all hidden coordinates retain their value after the exit. -/
theorem joinAtOutput_slice_iff {I : Type} [Fintype I] [Fintype Q]
    (V : I → VASS Q (d + e)) (out : I → Q)
    (seeds : List (NVec d)) (unary : List (ZVec d)) (x : NVec d) :
    x ∈ (joinAtOutput V out seeds unary).slice none ↔
      ∃ y : NVec d, (y ∈ seeds ∨ ∃ i, y ∈ (V i).slice (out i)) ∧
        VAS.CanReach unary y x := by
  sorry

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

/-- arXiv:2609.15869, Lemma 5.1, finite-control encoding in plan §4.
From a state marking one action can only reserve an outgoing occurrence. -/
theorem encode_step_from_state (V : VASS Q n) (q : Q) (x : NVec n)
    (z : NVec (n + V.controlCount)) :
    VAS.Step V.encode.actions (Fin.append x (V.atState q)) z ↔
      ∃ i : Fin V.edges.length, (V.edges.get i).src = q ∧
        z = Fin.append x (V.atEdge i) := by
  sorry

/-- arXiv:2609.15869, Lemma 5.1, finite-control encoding in plan §4.
Only the reserved occurrence can finish. A disabled effect leaves a dead end. -/
theorem encode_step_from_edge (V : VASS Q n) (i : Fin V.edges.length)
    (x : NVec n) (z : NVec (n + V.controlCount)) :
    VAS.Step V.encode.actions (Fin.append x (V.atEdge i)) z ↔
      ∃ y : NVec n, natToInt y = natToInt x + (V.edges.get i).effect ∧
        z = Fin.append y (V.atState (V.edges.get i).dst) := by
  sorry

/-- arXiv:2609.15869, Lemma 5.1, finite-control encoding in plan §4.
Paths between state markings are exactly complete simulated VASS paths. -/
theorem encode_path_iff (V : VASS Q n) (p q : Q) (x y : NVec n) :
    VAS.CanReach V.encode.actions (Fin.append x (V.atState p))
      (Fin.append y (V.atState q)) ↔ V.CanReach (p, x) (q, y) := by
  sorry

/-- arXiv:2609.15869, Lemma 5.1, finite-control encoding in plan §4.
Reassociation moves the child auxiliary zeroes and the final state marking
into one fixed suffix of the frozen boundary. -/
theorem encode_exact_slice {d e : ℕ} (V : VASS Q (d + e)) (out : Q) :
    ∃ W : VAS (d + (e + V.controlCount)), ∀ x : NVec d,
      x ∈ V.slice out ↔
        Fin.append x (Fin.append (0 : NVec e) (V.atState out)) ∈ W.ReachSet := by
  sorry

end VASS

/-- arXiv:2609.15869, Lemma 5.1 to Theorem 5.3, plan §§2, 4.
Encode finite control in the exact extra coordinates of `IsVASSection`. -/
theorem vassSection_isVASSection {d : ℕ} {X : Set (NVec d)}
    (h : IsVASSSection X) : IsVASSection X := by
  obtain ⟨e, Q, V, out, rfl⟩ := h
  obtain ⟨W, hW⟩ := V.encode_exact_slice out
  exact ⟨e + V.controlCount, W, Fin.append (0 : NVec e) (V.atState out), hW⟩

end BvasReach.M4
