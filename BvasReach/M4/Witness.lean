import BvasReach.M4.Transformers

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ} {b : Bvas d}

/-- Both endpoints must be members of `W`, even on a path of length zero. -/
def NodePath (W : Finset (DirectedIRun b)) (u v : DirectedIRun b) : Prop :=
  ∃ (hu : u ∈ W) (hv : v ∈ W),
    Relation.ReflTransGen (fun x y : ↥W => DirectedEdge x.val y.val)
      ⟨u, hu⟩ ⟨v, hv⟩

def Homogeneous (W : Finset (DirectedIRun b)) : Prop :=
  ∀ u v, NodePath W u v → NodePath W v u → u.cone = v.cone

structure IsBottomSCC (W Γ : Finset (DirectedIRun b)) : Prop where
  nonempty : Γ.Nonempty
  subset : Γ ⊆ W
  connected : ∀ u ∈ Γ, ∀ v ∈ Γ, NodePath Γ u v
  closed_edges : ∀ u ∈ Γ, ∀ v ∈ W, DirectedEdge u v → v ∈ Γ

structure SafetyWitness (b : Bvas d) (Φ : Set (NVec d)) where
  attractor : Set (NVec d)
  nodes : Finset (DirectedIRun b)
  semilinear : IsSemilinearSet attractor
  isAttractor : Attractor b attractor
  safe : attractor ⊆ Φ
  homogeneous : Homogeneous nodes
  covers : ∀ r : IRun b, r.tgt ∈ attractor ∨ ∃ w ∈ nodes, r ∈ w.concretization

noncomputable def rank (W : Finset (DirectedIRun b)) : Fin (d + 1) → ℕ := by
  classical
  exact fun i => (W.filter (fun w => w.cone.dim = i.val)).card

def RankLT (u v : Fin (d + 1) → ℕ) : Prop :=
  ∃ i, u i < v i ∧ ∀ j, i < j → u j = v j

def WitnessLT (U W : Finset (DirectedIRun b)) : Prop :=
  RankLT (rank U) (rank W)

/-- §7 before Lemma 7.1, M4.11, risk 5.14. Compare highest dimensions first. -/
theorem rankLT_wellFounded : WellFounded (@RankLT d) := by
  sorry

/-- §7 before Lemma 7.1, M4.11. Pull the rank relation back to finite covers. -/
theorem witnessLT_wellFounded : WellFounded (@WitnessLT d b) := by
  sorry

/-- §3 initial witness, M4.11. A finite run basis with the nonnegative
orthant as common cone covers every initialized run. -/
theorem initial_safetyWitness (b : Bvas d) (Φ : Set (NVec d)) :
    ∃ s : SafetyWitness b Φ, s.attractor = ∅ := by
  sorry

/-- §7 base case of Theorem 3.3, M4.11. An empty cover puts every
initial configuration in the attractor. -/
theorem empty_witness_inductive {Φ : Set (NVec d)} (s : SafetyWitness b Φ)
    (he : s.nodes = ∅) : IsInductive b s.attractor := by
  sorry

/-- Lemma 7.1, M4.11, risk 5.14. Finite-graph existence requires no
decidable abstract edge relation in the interface. -/
theorem exists_bottom_scc (W : Finset (DirectedIRun b)) (hW : W.Nonempty) :
    ∃ Γ : Finset (DirectedIRun b), IsBottomSCC W Γ := by
  sorry

/-- On a homogeneous SCC this supremum equals the periods of every member.
It also defines a monoid without a choice of representative. -/
noncomputable def sccPeriodsZ (Γ : Finset (DirectedIRun b)) :
    AddSubmonoid (ZVec d) :=
  ⨆ w : ↥Γ, w.val.linearPeriods

noncomputable def sccPeriods (Γ : Finset (DirectedIRun b)) :
    AddSubmonoid (NVec d) :=
  (sccPeriodsZ Γ).comap natToInt

def sccEnvelope (Γ : Finset (DirectedIRun b)) : Set (NVec d) :=
  ⋃ w ∈ Γ, linearEnvelope w

/-- Lemmas 3.13 and 7.1, M4.11, risk 5.14. Use paths inside the
component to get both inclusions of its closed linear periods. -/
theorem bottom_periods_eq {W Γ : Finset (DirectedIRun b)}
    (hW : Homogeneous W) (hΓ : IsBottomSCC W Γ) :
    ∀ w ∈ Γ, sccPeriodsZ Γ = w.linearPeriods := by
  sorry

/-- Lemma 7.1, M4.11. The common integer monoid is full and has no
negative periods. The natural and integer envelopes use the same lattice. -/
theorem bottom_geometry {W Γ : Finset (DirectedIRun b)}
    (hW : Homogeneous W) (hΓ : IsBottomSCC W Γ) :
    (sccPeriodsZ Γ).FG ∧ Full (sccPeriodsZ Γ) ∧
    (sccPeriods Γ).FG ∧ (sccPeriods Γ).map natToInt = sccPeriodsZ Γ ∧
    FinitaryCylindric (sccPeriods Γ) (sccEnvelope Γ) ∧
    ∀ w ∈ Γ, coneOf (sccPeriodsZ Γ) ≤ w.cone := by
  sorry

noncomputable def replaceNodes (W Γ N : Finset (DirectedIRun b)) :
    Finset (DirectedIRun b) := by
  classical
  exact (W \ Γ) ∪ N

/-- Lemma 7.1 rank calculation, M4.11, risk 5.14. The replacement may
share nodes with the surviving cover. Only dimensions at least `k`
matter for this strict decrease. -/
theorem replaceNodes_lt {W Γ N : Finset (DirectedIRun b)} {k : ℕ}
    (hk : k ≤ d) (hne : Γ.Nonempty) (hsub : Γ ⊆ W)
    (hold : ∀ w ∈ Γ, w.cone.dim = k)
    (hnew : ∀ w ∈ N, w.cone.dim < k) :
    WitnessLT (replaceNodes W Γ N) W := by
  sorry

end BvasReach.M4
