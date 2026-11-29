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
  -- CHECK: wellFounded_lt uses Pi.Colex.wellFoundedLT for this finite index type.
  have hwf : WellFounded
      ((· < ·) : Colex (Fin (d + 1) → ℕ) → Colex (Fin (d + 1) → ℕ) → Prop) :=
    wellFounded_lt
  refine Subrelation.wf ?_
    (InvImage.wf (fun u : Fin (d + 1) → ℕ => toColex u) hwf)
  intro u v huv
  obtain ⟨i, hlt, heq⟩ := huv
  change ∃ i : Fin (d + 1), (∀ j, i < j → u j = v j) ∧ u i < v i
  exact ⟨i, heq, hlt⟩

/-- §7 before Lemma 7.1, M4.11. Pull the rank relation back to finite covers. -/
theorem witnessLT_wellFounded : WellFounded (@WitnessLT d b) := by
  exact InvImage.wf (@rank d b) (rankLT_wellFounded (d := d))

open scoped BigOperators in
private theorem witness_exists_orthant (d : ℕ) :
    ∃ C : RatCone d, C.FG ∧ ∀ x : QVec d, x ∈ C ↔ 0 ≤ x := by
  classical
  let e (i : Fin d) : QVec d := fun j => if i = j then 1 else 0
  have hcoords (a : QVec d) : (∑ i, a i • e i) = a := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, mul_ite]
  refine ⟨coneSpan (Set.range e), MinkowskiWeylAux.coneSpan_range_fg e, ?_⟩
  intro x
  rw [MinkowskiWeylAux.mem_coneSpan_range_iff]
  constructor
  · rintro ⟨a, ha, hax⟩
    have heq : a = x := (hcoords a).symm.trans hax
    rw [← heq]
    exact ha
  · intro hx
    exact ⟨x, hx, hcoords x⟩

/-- §3 initial witness, M4.11. A finite run basis with the nonnegative
orthant as common cone covers every initialized run. -/
theorem initial_safetyWitness (b : Bvas d) (Φ : Set (NVec d)) :
    ∃ s : SafetyWitness b Φ, s.attractor = ∅ := by
  classical
  obtain ⟨C, hfg, hC⟩ := witness_exists_orthant d
  obtain ⟨B, hB⟩ := wqo_exists_finset_basis (irunEmb_wqo (b := b))
  let node (a : IRun b) : DirectedIRun b :=
    ⟨a, C, hfg, fun x hx => (hC x).1 hx⟩
  refine ⟨{
    attractor := ∅
    nodes := B.image node
    semilinear := IsSemilinearSet.empty
    isAttractor := attractor_empty b
    safe := Set.empty_subset _
    homogeneous := ?_
    covers := ?_
  }, rfl⟩
  · intro u v huv _
    obtain ⟨hu, hv, _⟩ := huv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    rfl
  · intro r
    obtain ⟨a, ha, har⟩ := hB r
    refine Or.inr ⟨node a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ?_⟩
    change IRunEmb a r ∧ zToQ (toZ r.tgt - toZ a.tgt) ∈ C
    refine ⟨har, (hC _).2 ?_⟩
    intro i
    have ht : a.val.tgt ≤ r.val.tgt := RunEmb.tgt_le har
    have hi : a.tgt i ≤ r.tgt i := ht i
    have hz : (0 : ℤ) ≤ (r.tgt i : ℤ) - (a.tgt i : ℤ) := by omega
    change (0 : ℚ) ≤ (((r.tgt i : ℤ) - (a.tgt i : ℤ) : ℤ) : ℚ)
    exact_mod_cast hz

/-- §7 base case of Theorem 3.3, M4.11. An empty cover puts every
initial configuration in the attractor. -/
theorem empty_witness_inductive {Φ : Set (NVec d)} (s : SafetyWitness b Φ)
    (he : s.nodes = ∅) : IsInductive b s.attractor := by
  apply (attractor_inductive_iff s.isAttractor).2
  intro x hx
  let r : IRun b :=
    ⟨⟨x, .leaf x⟩, (leavesIn_singleton (Initial b) x).2 hx⟩
  rcases s.covers r with hr | ⟨w, hw, _⟩
  · exact hr
  · simp [he] at hw

/-- Lemma 7.1, M4.11, risk 5.14. Finite-graph existence requires no
decidable abstract edge relation in the interface. -/
theorem exists_bottom_scc (W : Finset (DirectedIRun b)) (hW : W.Nonempty) :
    ∃ Γ : Finset (DirectedIRun b), IsBottomSCC W Γ := by
  classical
  let candidates : Set (Finset (DirectedIRun b)) :=
    {S | S.Nonempty ∧ S ⊆ W ∧
      ∀ u ∈ S, ∀ v ∈ W, DirectedEdge u v → v ∈ S}
  have hself : W ∈ candidates :=
    ⟨hW, fun _ hx => hx, fun _ _ _ hv _ => hv⟩
  obtain ⟨Γ, hΓ, hmin⟩ := Finset.lt_wf.has_min candidates ⟨W, hself⟩
  obtain ⟨hne, hsub, hclosed⟩ := hΓ
  refine ⟨Γ, ⟨hne, hsub, ?_, hclosed⟩⟩
  intro u hu v hv
  let R := Γ.filter (NodePath Γ u)
  have memR (z : DirectedIRun b) :
      z ∈ R ↔ z ∈ Γ ∧ NodePath Γ u z :=
    Finset.mem_filter
  have hRu : u ∈ R := (memR u).2 ⟨hu, hu, hu, .refl⟩
  have hRsub : R ⊆ Γ := by
    intro z hz
    exact ((memR z).1 hz).1
  have hRc : R ∈ candidates := by
    refine ⟨⟨u, hRu⟩, fun z hz => hsub (hRsub hz), ?_⟩
    intro z hz t ht he
    obtain ⟨hzΓ, hu', hz', p⟩ := (memR z).1 hz
    have htΓ : t ∈ Γ := hclosed z hzΓ t ht he
    exact (memR t).2 ⟨htΓ, hu', htΓ, p.tail he⟩
  have hRΓ : R = Γ := by
    by_contra hne'
    exact hmin R hRc (lt_of_le_of_ne hRsub hne')
  have hvR : v ∈ R := by simpa only [hRΓ] using hv
  exact ((memR v).1 hvR).2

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

private theorem witness_nodePath_mono {S T : Finset (DirectedIRun b)}
    (hST : S ⊆ T) {u v : DirectedIRun b} (p : NodePath S u v) :
    NodePath T u v := by
  obtain ⟨hu, hv, hp⟩ := p
  let f (x : ↥S) : ↥T := ⟨x.val, hST x.property⟩
  refine ⟨hST hu, hST hv, ?_⟩
  exact Relation.ReflTransGen.lift
    (r := fun x y : ↥S => DirectedEdge x.val y.val)
    (p := fun x y : ↥T => DirectedEdge x.val y.val)
    f (fun _ _ he => he) _ _ hp

private theorem witness_path_linearPeriods {Γ : Finset (DirectedIRun b)}
    (hC : ∀ x y : ↥Γ, x.val.cone = y.val.cone)
    {x y : ↥Γ}
    (p : Relation.ReflTransGen (fun a c : ↥Γ => DirectedEdge a.val c.val) x y) :
    x.val.linearPeriods ≤ y.val.linearPeriods := by
  induction p with
  | refl => exact le_rfl
  | @tail a c _ he ih =>
      exact le_trans ih (directed_linearPeriods_mono he (hC a c).le)

/-- Lemmas 3.13 and 7.1, M4.11, risk 5.14. Use paths inside the
component to get both inclusions of its closed linear periods. -/
theorem bottom_periods_eq {W Γ : Finset (DirectedIRun b)}
    (hW : Homogeneous W) (hΓ : IsBottomSCC W Γ) :
    ∀ w ∈ Γ, sccPeriodsZ Γ = w.linearPeriods := by
  have hC (x y : ↥Γ) : x.val.cone = y.val.cone :=
    hW x.val y.val
      (witness_nodePath_mono hΓ.subset
        (hΓ.connected x.val x.property y.val y.property))
      (witness_nodePath_mono hΓ.subset
        (hΓ.connected y.val y.property x.val x.property))
  intro w hw
  unfold sccPeriodsZ
  apply le_antisymm
  · apply iSup_le
    intro x
    obtain ⟨_, _, hp⟩ := hΓ.connected x.val x.property w hw
    intro z hz
    exact witness_path_linearPeriods hC hp hz
  · intro z hz
    exact AddSubmonoid.mem_iSup_of_mem (S := fun x : ↥Γ => x.val.linearPeriods) ⟨w, hw⟩ hz

private theorem witness_linearPeriods_cone_le (w : DirectedIRun b) :
    coneOf w.linearPeriods ≤ w.cone := by
  have hcone : coneOf w.periods ≤ w.cone :=
    MinkowskiWeylAux.coneOf_le_of_mem w.periods w.cone (fun _ hp => hp.2)
  have hsub : (coneOf w.periods : Set (QVec d)) ⊆ (w.cone : Set (QVec d)) := by
    intro x hx
    exact hcone hx
  apply MinkowskiWeylAux.coneOf_le_of_mem
  intro z hz
  exact closure_minimal hsub (fg_cone_closed w.cone_fg)
    ((mem_closedLin w.periods z).1 hz).2

/-- Lemma 7.1, M4.11. The common integer monoid is full and has no
negative periods. The natural and integer envelopes use the same lattice. -/
theorem bottom_geometry {W Γ : Finset (DirectedIRun b)}
    (hW : Homogeneous W) (hΓ : IsBottomSCC W Γ) :
    (sccPeriodsZ Γ).FG ∧ Full (sccPeriodsZ Γ) ∧
    (sccPeriods Γ).FG ∧ (sccPeriods Γ).map natToInt = sccPeriodsZ Γ ∧
    FinitaryCylindric (sccPeriods Γ) (sccEnvelope Γ) ∧
    ∀ w ∈ Γ, coneOf (sccPeriodsZ Γ) ≤ w.cone := by
  classical
  have hZ := bottom_periods_eq hW hΓ
  have hN (w : DirectedIRun b) (hw : w ∈ Γ) :
      sccPeriods Γ = linearPeriodsNat w := by
    unfold sccPeriods linearPeriodsNat
    rw [hZ w hw]
  obtain ⟨w₀, hw₀⟩ := hΓ.nonempty
  have hfg : (sccPeriodsZ Γ).FG := by
    rw [hZ w₀ hw₀]
    exact directed_linearPeriods_fg w₀
  have hfull : Full (sccPeriodsZ Γ) := by
    rw [hZ w₀ hw₀]
    exact (fg_full_iff_closedLin_eq (directed_linearPeriods_fg w₀)).2
      (closedLin_idempotent w₀.periods)
  have hmap : (sccPeriods Γ).map natToInt = sccPeriodsZ Γ := by
    rw [hN w₀ hw₀, hZ w₀ hw₀]
    exact (directed_periods_transport w₀).2
  refine ⟨hfg, hfull, ?_, hmap, ?_, ?_⟩
  · -- CHECK: AddSubmonoid.FG.map_injective is the additive declaration.
    apply AddSubmonoid.FG.map_injective natToInt natToInt_injective
    rwa [hmap]
  · refine ⟨Γ.image (fun w => w.base.tgt), ?_⟩
    ext x
    simp only [sccEnvelope, Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, hx⟩
      unfold linearEnvelope at hx
      rw [← hN w hw] at hx
      obtain ⟨a, ha, p, hp, hap⟩ := hx
      have ha' : a = w.base.tgt := Set.mem_singleton_iff.mp ha
      exact ⟨a, Finset.mem_image.mpr ⟨w, hw, ha'.symm⟩, p, hp, hap⟩
    · rintro ⟨a, ha, p, hp, rfl⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
      refine ⟨w, hw, ?_⟩
      unfold linearEnvelope
      rw [← hN w hw]
      exact ⟨w.base.tgt, rfl, p, hp, rfl⟩
  · intro w hw
    rw [hZ w hw]
    exact witness_linearPeriods_cone_le w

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
  classical
  let R := replaceNodes W Γ N
  let layer (S : Finset (DirectedIRun b)) (n : ℕ) :=
    S.filter (fun w => w.cone.dim = n)
  have mem_layer (w : DirectedIRun b) (n : ℕ) (hn : k ≤ n) :
      w ∈ layer R n ↔ w ∈ layer W n ∧ w ∉ Γ := by
    simp only [layer, R, replaceNodes, Finset.mem_filter,
      Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hs | hN, hd⟩
      · exact ⟨⟨hs.1, hd⟩, hs.2⟩
      · exfalso
        have hlt := hnew w hN
        omega
    · rintro ⟨⟨hw, hd⟩, hΓ⟩
      exact ⟨Or.inl ⟨hw, hΓ⟩, hd⟩
  refine ⟨(⟨k, by omega⟩ : Fin (d + 1)), ?_, ?_⟩
  · change (layer R k).card < (layer W k).card
    apply Finset.card_lt_card
    apply lt_of_le_of_ne
    · intro w hw
      exact ((mem_layer w k le_rfl).1 hw).1
    · intro heq
      obtain ⟨w, hw⟩ := hne
      have hwW : w ∈ layer W k :=
        Finset.mem_filter.mpr ⟨hsub hw, hold w hw⟩
      have hwR : w ∈ layer R k := by simpa only [heq] using hwW
      exact ((mem_layer w k le_rfl).1 hwR).2 hw
  · intro j hj
    have hj' : k < j.val := hj
    change (layer R j.val).card = (layer W j.val).card
    apply congrArg Finset.card
    ext w
    rw [mem_layer w j.val hj'.le]
    constructor
    · exact And.left
    · intro hw
      refine ⟨hw, ?_⟩
      intro hΓ
      have hd : w.cone.dim = j.val := (Finset.mem_filter.mp hw).2
      have hk' := hold w hΓ
      omega

end BvasReach.M4
