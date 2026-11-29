import BvasReach.M4.Witness
import BvasReach.M4.SafeLin
import BvasReach.M4.FaceStrip

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ} {b : Bvas d} {Φ : Set (NVec d)}

/-- Lemma 7.2, M4.12. Graft at the designated occurrence and keep the
resulting subrun as the edge witness. -/
theorem witness_successors_cover (s : SafetyWitness b Φ) {u : DirectedIRun b}
    (hu : u ∈ s.nodes) :
    ReachOne b (directedTargets u) (Initial b) ⊆
      s.attractor ∪ {x | ∃ v ∈ s.nodes, DirectedEdge u v ∧ x ∈ directedTargets v} := by
  intro y hy
  obtain ⟨x, hx, C, hC⟩ := reachOne_iff_context.mp hy
  obtain ⟨r, hr, rfl⟩ := hx
  let t : IRun b :=
    ⟨⟨y, C.plug r.val.2⟩, C.leavesIn_plug hC r.val.2 r.property⟩
  rcases s.covers t with ha | ⟨v, hv, ht⟩
  · exact Or.inl ha
  · have he : DirectedEdge u v := ⟨r, hr, t, ht, C, rfl⟩
    exact Or.inr ⟨v, hv, he, t, ht, rfl⟩

private theorem directedTargets_subset_linearEnvelope (w : DirectedIRun b) :
    directedTargets w ⊆ linearEnvelope w := by
  rw [directedTargets_eq]
  rintro x ⟨a, ha, p, hp, rfl⟩
  exact ⟨a, ha, p, closedLin_extensive w.periods
    (show natToInt p ∈ w.periods from hp), rfl⟩

private theorem linearEnvelope_offset {w : DirectedIRun b} {x : NVec d}
    (hx : x ∈ linearEnvelope w) :
    ∃ p ∈ linearPeriodsNat w, x = w.base.tgt + p := by
  obtain ⟨a, ha, p, hp, he⟩ := hx
  have ha' : a = w.base.tgt := ha
  exact ⟨p, hp, by simpa only [ha'] using he.symm⟩

private theorem period_translate_cylindric (a : NVec d)
    (Q : AddSubmonoid (NVec d)) :
    Cylindric Q ({a} + (Q : Set (NVec d))) := by
  rintro x ⟨y, ⟨c, hc, p, hp, rfl⟩, q, hq, rfl⟩
  exact ⟨c, hc, p + q, Q.add_mem hp hq, (add_assoc c p q).symm⟩

private theorem linearEnvelope_shift_to_contact {w : DirectedIRun b}
    {A : Set (NVec d)} (hc : Cylindric (linearPeriodsNat w) A)
    (ht : (A ∩ linearEnvelope w).Nonempty) {x : NVec d}
    (hx : x ∈ linearEnvelope w) :
    ∃ p ∈ linearPeriodsNat w, x + p ∈ A := by
  obtain ⟨y, hyA, hyE⟩ := ht
  obtain ⟨p, hp, hy⟩ := linearEnvelope_offset hyE
  obtain ⟨q, hq, hx'⟩ := linearEnvelope_offset hx
  have he : x + p = y + q := by
    rw [hx', hy]
    ac_rfl
  refine ⟨p, hp, ?_⟩
  rw [he]
  exact hc ⟨y, hyA, q, hq, rfl⟩

private theorem attractor_mem_of_context {A : Set (NVec d)}
    (hA : Attractor b A) {x y : NVec d} (hx : x ∈ A)
    (C : Context b x y) (hC : C.SideIn (Initial b)) : y ∈ A := by
  apply hA
  rw [reachMany_eq_reachOne]
  exact reachOne_iff_context.mpr
    ⟨x, hx, C, C.sideIn_mono hC (fun _ hz => Or.inr hz)⟩

/-- Lemma 7.3, M4.12. A common period translates both ends of the
initialized one-hole context. -/
theorem attractor_touches_successor {A : Set (NVec d)} {Q : AddSubmonoid (NVec d)}
    {u v : DirectedIRun b} (hA : Attractor b A) (hc : Cylindric Q A)
    (he : DirectedEdge u v) (hu : linearPeriodsNat u = Q)
    (hv : linearPeriodsNat v = Q) (ht : (A ∩ linearEnvelope u).Nonempty) :
    (A ∩ linearEnvelope v).Nonempty := by
  obtain ⟨α, hα, β, hβ, C, hplug⟩ := he
  have hside : C.SideIn (Initial b) := by
    apply C.sideIn_of_leavesIn_plug α.val.2
    rw [hplug]
    exact β.property
  have hαE : α.tgt ∈ linearEnvelope u :=
    directedTargets_subset_linearEnvelope u ⟨α, hα, rfl⟩
  have hβE : β.tgt ∈ linearEnvelope v :=
    directedTargets_subset_linearEnvelope v ⟨β, hβ, rfl⟩
  have hcu : Cylindric (linearPeriodsNat u) A := by
    simpa only [hu] using hc
  obtain ⟨p, hpu, hαA⟩ := linearEnvelope_shift_to_contact hcu ht hαE
  have hpv : p ∈ linearPeriodsNat v := by
    simpa only [hu, hv] using hpu
  refine ⟨β.tgt + p, ?_, ?_⟩
  · exact attractor_mem_of_context hA hαA (C.raise p)
      ((C.sideIn_raise p (Initial b)).mpr hside)
  · exact period_translate_cylindric v.base.tgt (linearPeriodsNat v)
      ⟨β.tgt, hβE, p, hpv, rfl⟩

def bottomSafeSet (s : SafetyWitness b Φ) (Γ : Finset (DirectedIRun b)) :
    Set (NVec d) :=
  s.attractor ∪ (sccEnvelope Γ ∩ Φ)

private theorem bottom_component_periods_nat {W Γ : Finset (DirectedIRun b)}
    (hW : Homogeneous W) (hΓ : IsBottomSCC W Γ)
    {w : DirectedIRun b} (hw : w ∈ Γ) :
    linearPeriodsNat w = sccPeriods Γ := by
  unfold linearPeriodsNat sccPeriods
  rw [bottom_periods_eq hW hΓ w hw]

private theorem mem_sccEnvelope_iff_node {Γ : Finset (DirectedIRun b)}
    {x : NVec d} :
    x ∈ sccEnvelope Γ ↔ ∃ v ∈ Γ, x ∈ linearEnvelope v := by
  simp only [sccEnvelope, Set.mem_iUnion, exists_prop]

private theorem directedTargets_subset_reachSet (w : DirectedIRun b) :
    directedTargets w ⊆ ReachSet b := by
  rintro x ⟨r, hr, rfl⟩
  exact mem_reachSet_iff_irun.mpr ⟨r, rfl⟩

private theorem reachOne_attractor_side_cases {A X : Set (NVec d)}
    (hA : Attractor b A) (hX : X ⊆ ReachSet b) :
    ReachOne b X (A ∪ ReachSet b) ⊆ A ∪ ReachOne b X (Initial b) := by
  classical
  intro y hy
  obtain ⟨ρ, pre, x, post, hsrc, hx, hpre, hpost⟩ :=
    mem_reachOne_iff_split.mp hy
  have hall : LeavesIn (A ∪ ReachSet b) ρ.src := by
    rw [hsrc]
    exact (leavesIn_append _ _ _).mpr
      ⟨hpre, (leavesIn_cons _ _ _).mpr ⟨Or.inr (hX hx), hpost⟩⟩
  by_cases hhit : LeavesHit A ρ.src
  · exact Or.inl ((attractor_iff_reachSet.mp hA) ⟨ρ, hall, hhit⟩)
  · have hreach := LeavesIn.resolve_left hall hhit
    rw [hsrc] at hreach
    obtain ⟨hpre', htail⟩ := (leavesIn_append _ _ _).mp hreach
    have hpost' := ((leavesIn_cons _ _ _).mp htail).2
    apply Or.inr
    rw [← reachOne_reachSet_eq]
    exact mem_reachOne_iff_split.mpr ⟨ρ, pre, x, post, hsrc, hx, hpre', hpost'⟩

/-- First half of Lemma 7.1, M4.12. These are the three safe-set
premises at the exact `I`, `T` and node used in Lemma 5.1. -/
theorem bottom_safe_bounds (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) {Γ : Finset (DirectedIRun b)}
    (hΓ : IsBottomSCC s.nodes Γ) {w : DirectedIRun b} (hw : w ∈ Γ) :
    IsSemilinearSet (bottomSafeSet s Γ) ∧
    ReachOne b (directedTargets w) (s.attractor ∪ ReachSet b) ⊆ bottomSafeSet s Γ ∧
    bottomSafeSet s Γ ⊆ (s.attractor ∪ ReachSet b) + (sccPeriods Γ : Set (NVec d)) := by
  obtain ⟨_, _, hfg, _, hfin, _⟩ := bottom_geometry s.homogeneous hΓ
  have hE : IsSemilinearSet (sccEnvelope Γ) :=
    finitaryCylindric_isSemilinearSet hfg hfin
  refine ⟨s.semilinear.union (hE.inter hΦ), ?_, ?_⟩
  · intro y hy
    rcases reachOne_attractor_side_cases s.isAttractor
        (directedTargets_subset_reachSet w) hy with ha | hi
    · exact Or.inl ha
    · rcases witness_successors_cover s (hΓ.subset hw) hi with ha | ⟨v, hv, he, ht⟩
      · exact Or.inl ha
      · have hvΓ := hΓ.closed_edges w hw v hv he
        exact Or.inr
          ⟨mem_sccEnvelope_iff_node.mpr
              ⟨v, hvΓ, directedTargets_subset_linearEnvelope v ht⟩,
            hr (directedTargets_subset_reachSet v ht)⟩
  · rintro x (ha | hx)
    · exact ⟨x, Or.inl ha, 0, (sccPeriods Γ).zero_mem, add_zero x⟩
    · obtain ⟨v, hv, hxv⟩ := mem_sccEnvelope_iff_node.mp hx.1
      obtain ⟨q, hq, he⟩ := linearEnvelope_offset hxv
      have hb : v.base.tgt ∈ ReachSet b :=
        mem_reachSet_iff_irun.mpr ⟨v.base, rfl⟩
      have hqΓ : q ∈ sccPeriods Γ := by
        simpa only [bottom_component_periods_nat s.homogeneous hΓ hv] using hq
      exact ⟨v.base.tgt, Or.inr hb, q, hqΓ, he.symm⟩

def bottomReach (s : SafetyWitness b Φ) (w : DirectedIRun b) (p : NVec d) :
    Set (NVec d) :=
  ReachMany b ({w.base.tgt + p} + (linearPeriodsNat w : Set (NVec d)))
    (s.attractor ∪ ReachSet b)

/-- Lemmas 5.1 and 7.1, M4.12. Choose the safe shift from the actual
restricted run periods. -/
theorem bottom_safe_shift (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) {Γ : Finset (DirectedIRun b)}
    (hΓ : IsBottomSCC s.nodes Γ) {w : DirectedIRun b} (hw : w ∈ Γ) :
    ∃ p : NVec d, natToInt p ∈ w.periods ∧ bottomReach s w p ⊆ bottomSafeSet s Γ := by
  let P := w.periods.comap natToInt
  have hmap : P.map natToInt = w.periods := (directed_periods_transport w).1
  have hP : AsymptoticallyDefinable (P.map natToInt) := by
    rw [hmap]
    exact directed_periods_asymptoticallyDefinable w
  have hlin : closedLinNat P = linearPeriodsNat w := by
    change (closedLin (P.map natToInt)).comap natToInt =
      (closedLin w.periods).comap natToInt
    rw [hmap]
  obtain ⟨hT, hstep, hbound⟩ := bottom_safe_bounds s hΦ hr hΓ hw
  have hcommon := bottom_component_periods_nat s.homogeneous hΓ hw
  obtain ⟨p, hp, hsafe⟩ :=
    bvas_safe_linearization b s.semilinear
      (attractor_union_reach_inductive s.isAttractor) w.base.tgt P hP
      (bottomSafeSet s Γ) hT
      (by simpa only [directedTargets_eq] using hstep)
      (by simpa only [hlin, hcommon] using hbound)
  exact ⟨p, hp, by simpa only [bottomReach, hlin] using hsafe⟩

structure BottomExpansion (s : SafetyWitness b Φ) (Γ : Finset (DirectedIRun b)) where
  X : Set (NVec d)
  finitary : FinitaryCylindric (sccPeriods Γ) X
  subset_envelope : X ⊆ sccEnvelope Γ
  expanded_attractor : Attractor b (s.attractor ∪ X)
  safe : X ⊆ Φ
  cofinal : zImage (sccEnvelope Γ) ⊆ zImage X - (sccPeriodsZ Γ : Set (ZVec d))
  no_escape : ∀ x ∈ X, ∀ y ∈ sccEnvelope Γ \ X, ¬ ContextReach b x y

private theorem bottomReach_properties (s : SafetyWitness b Φ)
    (w : DirectedIRun b) (p : NVec d) :
    Attractor b (bottomReach s w p) ∧
      Cylindric (linearPeriodsNat w) (bottomReach s w p) := by
  let S : Set (NVec d) := {w.base.tgt + p} + (linearPeriodsNat w : Set (NVec d))
  let I : Set (NVec d) := s.attractor ∪ ReachSet b
  change Attractor b (ReachMany b S I) ∧
    Cylindric (linearPeriodsNat w) (ReachMany b S I)
  constructor
  · intro y hy
    have hI : Initial b ⊆ I := fun _ hz => Or.inr (initial_subset_reachSet hz)
    apply reachMany_flatten (b := b) (X := S) (Y := I)
    exact reachMany_mono (fun _ hz => hz) hI hy
  · have hS : Cylindric (linearPeriodsNat w) S :=
      period_translate_cylindric (w.base.tgt + p) (linearPeriodsNat w)
    rw [reachMany_eq_reachOne]
    rintro y ⟨z, hz, q, hq, rfl⟩
    obtain ⟨x, hx, C, hC⟩ := reachOne_iff_context.mp hz
    exact reachOne_iff_context.mpr
      ⟨x + q, hS ⟨x, hx, q, hq, rfl⟩, C.raise q,
        (C.sideIn_raise q (S ∪ I)).mpr hC⟩

private theorem propagate_on_nodePath {Γ : Finset (DirectedIRun b)}
    {P : DirectedIRun b → Prop}
    (step : ∀ u ∈ Γ, ∀ v ∈ Γ, DirectedEdge u v → P u → P v)
    {u v : DirectedIRun b} (h : NodePath Γ u v) (hu : P u) : P v := by
  obtain ⟨huΓ, hvΓ, hp⟩ := h
  have walk {a z : ↥Γ}
      (path : Relation.ReflTransGen (fun i j : ↥Γ => DirectedEdge i.val j.val) a z) :
      P a.val → P z.val := by
    induction path with
    | refl => exact id
    | @tail i j _ he ih =>
      exact fun ha => step i.val i.property j.val j.property he (ih ha)
  exact walk hp hu

/-- Lemma 7.1, M4.12. Propagate contact around the component using the
cylindric attractor `bottomReach`, then intersect with the envelope. -/
theorem bottom_shift_cofinal (s : SafetyWitness b Φ) {Γ : Finset (DirectedIRun b)}
    (hΓ : IsBottomSCC s.nodes Γ) {w : DirectedIRun b} (hw : w ∈ Γ)
    {p : NVec d} (hp : natToInt p ∈ w.periods) :
    zImage (sccEnvelope Γ) ⊆
      zImage (bottomReach s w p ∩ sccEnvelope Γ) - (sccPeriodsZ Γ : Set (ZVec d)) := by
  obtain ⟨hA, hcw⟩ := bottomReach_properties s w p
  have common (v : DirectedIRun b) (hv : v ∈ Γ) :
      linearPeriodsNat v = sccPeriods Γ :=
    bottom_component_periods_nat s.homogeneous hΓ hv
  have hc : Cylindric (sccPeriods Γ) (bottomReach s w p) := by
    simpa only [common w hw] using hcw
  have seed : (bottomReach s w p ∩ linearEnvelope w).Nonempty := by
    refine ⟨w.base.tgt + p, ?_, ?_⟩
    · apply subset_reachMany b _ _
      exact ⟨w.base.tgt + p, rfl, 0, (linearPeriodsNat w).zero_mem, add_zero _⟩
    · exact ⟨w.base.tgt, rfl, p, closedLin_extensive w.periods hp, rfl⟩
  have touch (v : DirectedIRun b) (hv : v ∈ Γ) :
      (bottomReach s w p ∩ linearEnvelope v).Nonempty :=
    propagate_on_nodePath
      (P := fun t => (bottomReach s w p ∩ linearEnvelope t).Nonempty)
      (fun i hi j hj he =>
        attractor_touches_successor hA hc he (common i hi) (common j hj))
      (hΓ.connected w hw v hv) seed
  rintro z ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hxv⟩ := mem_sccEnvelope_iff_node.mp hx
  have hcv : Cylindric (linearPeriodsNat v) (bottomReach s w p) := by
    simpa only [common v hv] using hc
  obtain ⟨q, hq, hR⟩ := linearEnvelope_shift_to_contact hcv (touch v hv) hxv
  have hE : x + q ∈ sccEnvelope Γ :=
    mem_sccEnvelope_iff_node.mpr
      ⟨v, hv, period_translate_cylindric v.base.tgt (linearPeriodsNat v)
        ⟨x, hxv, q, hq, rfl⟩⟩
  have hqΓ : q ∈ sccPeriods Γ := by
    simpa only [common v hv] using hq
  exact ⟨natToInt (x + q), ⟨x + q, ⟨hR, hE⟩, rfl⟩,
    natToInt q, hqΓ, by simp⟩

/-- Lemma 7.1, M4.12. Expansion uses the standing §7 safety hypotheses. -/
theorem expand_bottom_scc (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) {Γ : Finset (DirectedIRun b)}
    (hΓ : IsBottomSCC s.nodes Γ) : Nonempty (BottomExpansion s Γ) := by
  obtain ⟨w, hw⟩ := hΓ.nonempty
  obtain ⟨p, hp, hsafe⟩ := bottom_safe_shift s hΦ hr hΓ hw
  let R := bottomReach s w p
  let E := sccEnvelope Γ
  obtain ⟨hRA, hRw⟩ := bottomReach_properties s w p
  have hRc : Cylindric (sccPeriods Γ) R := by
    simpa only [bottom_component_periods_nat s.homogeneous hΓ hw] using hRw
  obtain ⟨_, _, hfg, _, hfin, _⟩ := bottom_geometry s.homogeneous hΓ
  have hXc : Cylindric (sccPeriods Γ) (R ∩ E) := by
    rintro x ⟨y, hy, q, hq, rfl⟩
    exact ⟨hRc ⟨y, hy.1, q, hq, rfl⟩,
      hfin.cylindric ⟨y, hy.2, q, hq, rfl⟩⟩
  have hunion : s.attractor ∪ (R ∩ E) = s.attractor ∪ R := by
    ext x
    constructor
    · rintro (ha | hx)
      · exact Or.inl ha
      · exact Or.inr hx.1
    · rintro (ha | hR)
      · exact Or.inl ha
      · rcases hsafe hR with ha | he
        · exact Or.inl ha
        · exact Or.inr ⟨hR, he.1⟩
  refine ⟨{
    X := R ∩ E
    finitary := finitaryCylindric_of_subset hfg hXc hfin (fun _ hx => hx.2)
    subset_envelope := fun _ hx => hx.2
    expanded_attractor := ?_
    safe := ?_
    cofinal := bottom_shift_cofinal s hΓ hw hp
    no_escape := ?_
  }⟩
  · rw [hunion]
    exact attractor_extend s.isAttractor
      (attractor_union_reach_inductive s.isAttractor) (fun _ hx => Or.inl hx)
  · intro x hx
    rcases hsafe hx.1 with ha | he
    · exact s.safe ha
    · exact he.2
  · intro x hx y hy hxy
    obtain ⟨C, hC⟩ := contextReach_iff_context.mp hxy
    exact hy.2 ⟨attractor_mem_of_context hRA hx.1 C hC, hy.1⟩

/-- Integer lift of the one-hole relation. Both endpoints have natural
representatives. -/
def integerContext (b : Bvas d) (x y : ZVec d) : Prop :=
  ∃ a c : NVec d, natToInt a = x ∧ natToInt c = y ∧ ContextReach b a c

/-- Lemmas 6.3 and 7.5, M4.12. Only nonnegative periods translate
integer context witnesses. -/
theorem integerContext_diagonal (Q : AddSubmonoid (ZVec d))
    (hQ : ∀ q ∈ Q, 0 ≤ q) : Diagonal Q (integerContext b) := by
  rintro x y ⟨a, c, rfl, rfl, hac⟩ q hq
  have hn : natToInt (toN q) = q := BvasReach.toZ_toN (hQ q hq)
  obtain ⟨C, hC⟩ := contextReach_iff_context.mp hac
  refine ⟨a + toN q, c + toN q, ?_, ?_, ?_⟩
  · rw [natToInt_add, hn]
  · rw [natToInt_add, hn]
  · exact contextReach_iff_context.mpr
      ⟨C.raise (toN q), (C.sideIn_raise (toN q) (Initial b)).mpr hC⟩

def residualRuns (Γ : Finset (DirectedIRun b)) (S : Set (ZVec d)) : Set (IRun b) :=
  {r | (∃ w ∈ Γ, r ∈ w.concretization) ∧ toZ r.tgt ∈ S}

def stripRunLE (D : AddSubmonoid (ZVec d)) (r t : IRun b) : Prop :=
  IRunEmb r t ∧ PLe D (toZ r.tgt) (toZ t.tgt)

/-- Lemma 7.1, M4.12, risk 5.14. A finite basis internal to the strip
for the simultaneous order. Minimality is stated up to equivalence. -/
theorem residual_run_basis (Γ : Finset (DirectedIRun b)) (S : Set (ZVec d))
    (D : AddSubmonoid (ZVec d)) (hD : D.FG) (hS : FinitaryCylindric D S) :
    ∃ B : Finset (IRun b), (B : Set (IRun b)) ⊆ residualRuns Γ S ∧
      (∀ r ∈ residualRuns Γ S, ∃ t ∈ B, stripRunLE D t r) ∧
      ∀ t ∈ B, ∀ r ∈ residualRuns Γ S, stripRunLE D r t → stripRunLE D t r := by
  sorry

structure StripRefinement (Γ : Finset (DirectedIRun b))
    (fs : FaceEnumeration (coneOf (sccPeriodsZ Γ)))
    (S : Fin fs.length → Set (ZVec d)) where
  nodes : Fin fs.length → Finset (DirectedIRun b)
  origins : ∀ i, ∀ u ∈ nodes i, u.base ∈ residualRuns Γ (S i) ∧ u.cone = fs.face i
  basis : ∀ i, ∀ r ∈ residualRuns Γ (S i), ∃ u ∈ nodes i,
    stripRunLE (facePeriods (sccPeriodsZ Γ) (fs.face i)) u.base r

noncomputable def StripRefinement.allNodes {Γ : Finset (DirectedIRun b)}
    {fs : FaceEnumeration (coneOf (sccPeriodsZ Γ))}
    {S : Fin fs.length → Set (ZVec d)} (f : StripRefinement Γ fs S) :
    Finset (DirectedIRun b) := by
  classical
  exact Finset.univ.biUnion f.nodes

section Replacement

variable {s : SafetyWitness b Φ} {Γ : Finset (DirectedIRun b)}
variable {fs : FaceEnumeration (coneOf (sccPeriodsZ Γ))}
variable {S : Fin fs.length → Set (ZVec d)}

/-- Lemma 7.1, M4.12. Transfer both finitary sets to integers using
the common period monoid, and strip their difference. -/
theorem bottom_stripping (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (fs : FaceEnumeration (coneOf (sccPeriodsZ Γ))) :
    FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs
      (strips (sccPeriodsZ Γ) fs (zImage e.X) (zImage (sccEnvelope Γ))) := by
  sorry

/-- Lemma 7.1, M4.12. Package the finite product-order bases as nodes
whose cones are exactly the assigned faces. -/
theorem exists_stripRefinement (hΓ : IsBottomSCC s.nodes Γ)
    (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S) :
    Nonempty (StripRefinement Γ fs S) := by
  sorry

/-- Lemmas 7.4–7.5, M4.12, risk 5.14. Refinement stays inside a single
old concretization, and each embedded target difference is in the face monoid. -/
theorem refined_run_control (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {i : Fin fs.length} {u : DirectedIRun b}
    (hu : u ∈ f.nodes i) :
    (∃ w ∈ Γ, u.concretization ⊆ w.concretization) ∧
    ∀ r ∈ u.concretization, IRunEmb u.base r ∧
      toZ r.tgt - toZ u.base.tgt ∈ facePeriods (sccPeriodsZ Γ) (fs.face i) := by
  sorry

/-- Lemma 7.5, M4.12. Every target represented by a refined node
stays in its own strip. -/
theorem refined_targets_in_strip (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {i : Fin fs.length}
    (hc : Cylindric (facePeriods (sccPeriodsZ Γ) (fs.face i)) (S i))
    {u : DirectedIRun b} (hu : u ∈ f.nodes i) :
    zImage (directedTargets u) ⊆ S i := by
  sorry

/-- Lemma 7.5, M4.12. An outgoing edge to an old survivor would give
an outgoing edge from the old bottom component. -/
theorem refined_no_old_edge (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {u v : DirectedIRun b}
    (hu : u ∈ f.allNodes) (hv : v ∈ s.nodes) (hout : v ∉ Γ) :
    ¬ DirectedEdge u v := by
  sorry

/-- Lemma 7.5, M4.12, risks 5.13–5.14. No backward edge between strips. -/
theorem refined_edge_index (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) {i j : Fin fs.length} {u v : DirectedIRun b}
    (hu : u ∈ f.nodes i) (hv : v ∈ f.nodes j) (he : DirectedEdge u v) : i ≤ j := by
  sorry

/-- Lemma 7.5, M4.12, risk 5.14. Mutual paths in the replacement
graph force equal strip indices for their refined endpoints. -/
theorem refined_scc_index (W : Finset (DirectedIRun b)) (f : StripRefinement Γ fs S)
    (hclosed : ∀ u ∈ f.allNodes, ∀ v ∈ W, DirectedEdge u v → v ∈ f.allNodes)
    (horder : ∀ i j, ∀ u ∈ f.nodes i, ∀ v ∈ f.nodes j, DirectedEdge u v → i ≤ j)
    {i j : Fin fs.length} {u v : DirectedIRun b}
    (hu : u ∈ f.nodes i) (hv : v ∈ f.nodes j)
    (hp : NodePath W u v) (hq : NodePath W v u) : i = j := by
  sorry

/-- Lemma 7.1, M4.12, risk 5.14. Cofinality removes the whole-cone
strip. The second dimension comparison is only weak. -/
theorem refined_dimension (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) {u : DirectedIRun b} (hu : u ∈ f.allNodes) :
    u.cone.dim < (coneOf (sccPeriodsZ Γ)).dim ∧
    ∀ w ∈ Γ, (coneOf (sccPeriodsZ Γ)).dim ≤ w.cone.dim := by
  sorry

/-- Lemma 7.1, M4.12, risk 5.14. In dimension zero cofinality exhausts
the envelope, so there are no residual runs to cover. -/
theorem bottom_zero_residual (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hz : (coneOf (sccPeriodsZ Γ)).dim = 0) :
    e.X = sccEnvelope Γ := by
  sorry

/-- Lemma 7.1, M4.12. Coverage of old runs uses both comparisons in
the basis property to enter the new concretization. -/
theorem replacement_covers (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) :
    ∀ r : IRun b, r.tgt ∈ s.attractor ∪ e.X ∨
      ∃ w ∈ replaceNodes s.nodes Γ f.allNodes, r ∈ w.concretization := by
  sorry

/-- Lemma 7.1, M4.12. The specified expansion and replacement give
a smaller witness with the expanded attractor. -/
theorem replace_bottom_scc (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ) :
    ∃ t : SafetyWitness b Φ, t.attractor = s.attractor ∪ e.X ∧
      WitnessLT t.nodes s.nodes := by
  sorry

end Replacement

/-- Lemma 7.1, M4.12. One strict witness reduction at fixed `Φ`. -/
theorem safetyWitness_step (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) (hne : s.nodes.Nonempty) :
    ∃ t : SafetyWitness b Φ, WitnessLT t.nodes s.nodes := by
  sorry

end BvasReach.M4
