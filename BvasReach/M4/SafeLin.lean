import BvasReach.M4.Asymptotic
import BvasReach.M4.Amalgamation
import BvasReach.M4.WSVAS

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ}

def closedLinNat (P : AddSubmonoid (NVec d)) : AddSubmonoid (NVec d) :=
  (closedLin (P.map natToInt)).comap natToInt

/-- Lemma 5.4, M4.9. Natural periods recover the entire integer
linearization, and its finite generation transfers back to naturals. -/
theorem closedLinNat_transport (P : AddSubmonoid (NVec d))
    (h : AsymptoticallyDefinable (P.map natToInt)) :
    (closedLinNat P).map natToInt = closedLin (P.map natToInt) ∧
    (closedLinNat P).FG := by
  sorry

def WStep (V : WSVAS d) (x y : NVec d) : Prop :=
  ∃ t : V.Transition, toZ y = toZ x + V.action t

def WReach (V : WSVAS d) (X : Set (NVec d)) : Set (NVec d) :=
  {y | ∃ x ∈ X, Nonempty (WPath V x y)}

def BVSideStep (b : Bvas d) (I : Set (NVec d)) (x y : NVec d) : Prop :=
  (∃ r ∈ b.unaryRules, toZ y = toZ x + r) ∨
  ∃ r ∈ b.binaryRules, ∃ z ∈ I, toZ y = toZ x + toZ z + r

/-- Lemma 5.4, M4.9, risk 5.9. Select one pair simultaneously in the
run order, the period order and one linear component of the bad set.
The two additive witnesses avoid truncated subtraction. -/
theorem safe_bad_pair (V : WSVAS d) (T : Set (NVec d)) (hT : IsSemilinearSet T)
    (Q : AddSubmonoid (NVec d)) (hQ : Q.FG)
    (r : ℕ → WRun V) (q : ℕ → NVec d)
    (hq : ∀ n, q n ∈ Q) (hbad : ∀ n, (r n).tgt ∉ T) :
    ∃ m n : ℕ, m < n ∧ WRunEmb (r m) (r n) ∧
      ∃ dq ∈ Q, q n = q m + dq ∧
      ∃ dt : NVec d, (r n).tgt = (r m).tgt + dt ∧
        ∀ k : ℕ, (r m).tgt + k • dt ∉ T := by
  sorry

/-- Lemmas 4.7 and 5.4, M4.9, risk 5.9. The multiplier used by
`wrun_pump` is strictly positive. -/
theorem safe_positive_multiplier (P : AddSubmonoid (NVec d)) :
    ∃ p ∈ P, ∀ y ∈ closedLinNat P, ∀ x ∈ ({p} + (closedLinNat P : Set (NVec d))),
      ∃ k : ℕ, 0 < k ∧ y + k • x ∈ P := by
  sorry

/-- Lemma 5.4, M4.9, risk 5.9. The two representatives are compared
at the same indices as the embedding. -/
theorem safe_source_increment (Q : AddSubmonoid (NVec d))
    {m n : ℕ} (hmn : m < n) {p u v : NVec d} (hp : p ∈ Q)
    (hu : u ∈ Q) (huv : PLe Q u v) :
    ∃ y ∈ Q, ∃ x ∈ ({p} + (Q : Set (NVec d))),
      y = m • p + u ∧ y + x = n • p + v := by
  sorry

/-- Lemma 5.4, M4.9. Safe linearization for paths in any WSVAS. -/
theorem wsvas_safe_linearization (V : WSVAS d) (a : NVec d)
    (P : AddSubmonoid (NVec d)) (hP : AsymptoticallyDefinable (P.map natToInt))
    (T : Set (NVec d)) (hT : IsSemilinearSet T)
    (hs : WReach V ({a} + (P : Set (NVec d))) ⊆ T) :
    ∃ p ∈ P, WReach V ({a + p} + (closedLinNat P : Set (NVec d))) ⊆ T := by
  sorry

structure LinearCover (A : Set (NVec d)) where
  count : ℕ
  base : Fin count → NVec d
  periods : Fin count → AddSubmonoid (NVec d)
  fg : ∀ i, (periods i).FG
  covers : A = ⋃ i, ({base i} + (periods i : Set (NVec d)))

/-- Lemma 5.6, M4.9. Choose component tags even when components overlap. -/
theorem exists_linearCover {A : Set (NVec d)} (hA : IsSemilinearSet A) :
    Nonempty (LinearCover A) := by
  sorry

variable {A : Set (NVec d)}

abbrev SideWitness (b : Bvas d) (L : LinearCover A) :=
  IRun b ⊕ (Σ i : Fin L.count, ↥(L.periods i))

def sideTarget (b : Bvas d) (L : LinearCover A) : SideWitness b L → NVec d
  | .inl r => r.tgt
  | .inr ⟨i, p⟩ => L.base i + p.val

def sideLE (b : Bvas d) (L : LinearCover A) (u v : SideWitness b L) : Prop :=
  (∃ r s : IRun b, u = .inl r ∧ v = .inl s ∧ IRunEmb r s) ∨
  ∃ (i : Fin L.count) (p q : L.periods i),
    u = .inr ⟨i, p⟩ ∧ v = .inr ⟨i, q⟩ ∧ PLe (L.periods i) p.val q.val

/-- Lemma 5.6, M4.9, risk 5.10. The tagged witnesses cover exactly the
side configurations, with a monotone diamond map on each component. -/
theorem sideWitness_spec (b : Bvas d) (L : LinearCover A) :
    Set.range (sideTarget b L) = A ∪ ReachSet b ∧
    Reflexive (sideLE b L) ∧ Transitive (sideLE b L) ∧
    WellQuasiOrdered (sideLE b L) ∧
    (∀ u v, sideLE b L u v → sideTarget b L u ≤ sideTarget b L v) ∧
    Diamond (sideLE b L) (sideTarget b L) := by
  sorry

abbrev SideTransition (b : Bvas d) (L : LinearCover A) :=
  UnaryRule b ⊕ (BinaryRule b × SideWitness b L)

def sideAction (b : Bvas d) (L : LinearCover A) : SideTransition b L → ZVec d
  | .inl r => r.val
  | .inr (r, s) => r.val + toZ (sideTarget b L s)

def sideTransitionLE (b : Bvas d) (L : LinearCover A) :
    SideTransition b L → SideTransition b L → Prop
  | .inl r, .inl t => r = t
  | .inr (r, u), .inr (t, v) => r = t ∧ sideLE b L u v
  | _, _ => False

/-- Lemma 5.6, M4.9, risk 5.10. Supply the WSVAS fields for the
specified tagged transition alphabet. -/
theorem sideTransition_spec (b : Bvas d) (L : LinearCover A) :
    Reflexive (sideTransitionLE b L) ∧ Transitive (sideTransitionLE b L) ∧
    WellQuasiOrdered (sideTransitionLE b L) ∧
    (∀ u v, sideTransitionLE b L u v → sideAction b L u ≤ sideAction b L v) ∧
    Diamond (sideTransitionLE b L) (sideAction b L) := by
  sorry

def sideWSVAS (b : Bvas d) (L : LinearCover A) : WSVAS d where
  Transition := SideTransition b L
  le := sideTransitionLE b L
  refl := (sideTransition_spec b L).1
  trans := (sideTransition_spec b L).2.1
  wqo := (sideTransition_spec b L).2.2.1
  action := sideAction b L
  action_mono := fun h => (sideTransition_spec b L).2.2.2.1 _ _ h
  action_diamond := (sideTransition_spec b L).2.2.2.2

/-- Lemma 5.6, M4.9. Exact simulation at one step. -/
theorem exists_wsvas_simulation (b : Bvas d) (hA : IsSemilinearSet A) :
    ∃ V : WSVAS d, ∀ x y, BVSideStep b (A ∪ ReachSet b) x y ↔ WStep V x y := by
  sorry

/-- Lemma 5.5, M4.9. Closed side leaves allow steps on the designated
branch to describe the complete one-source language. -/
theorem reachOne_eq_wReach (b : Bvas d) (V : WSVAS d) (I X : Set (NVec d))
    (hI : ReachAll b I ⊆ I) (h : ∀ x y, BVSideStep b I x y ↔ WStep V x y) :
    ReachOne b X I = WReach V X := by
  sorry

/-- Lemma 5.7, M4.9, risk 5.10. Run induction includes a designated
leaf as its base case. Periods transferred between binary children are natural. -/
theorem reachOne_eq_reachMany (b : Bvas d) (P : AddSubmonoid (NVec d))
    (X I : Set (NVec d)) (hI : ReachAll b I ⊆ I) (hX : Cylindric P X)
    (hbound : ReachOne b X I ⊆ I + (P : Set (NVec d))) :
    ReachOne b X I = ReachMany b X I := by
  sorry

/-- Lemma 5.1, M4.9. The input controls one marked occurrence and the
conclusion controls every positive number of marked occurrences. -/
theorem bvas_safe_linearization (b : Bvas d) (hA : IsSemilinearSet A)
    (hI : IsInductive b (A ∪ ReachSet b)) (a : NVec d)
    (P : AddSubmonoid (NVec d)) (hP : AsymptoticallyDefinable (P.map natToInt))
    (T : Set (NVec d)) (hT : IsSemilinearSet T)
    (hs : ReachOne b ({a} + (P : Set (NVec d))) (A ∪ ReachSet b) ⊆ T)
    (hb : T ⊆ (A ∪ ReachSet b) + (closedLinNat P : Set (NVec d))) :
    ∃ p ∈ P, ReachMany b ({a + p} + (closedLinNat P : Set (NVec d)))
      (A ∪ ReachSet b) ⊆ T := by
  sorry

end BvasReach.M4
