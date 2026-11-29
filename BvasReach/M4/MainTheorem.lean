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

private theorem strip_minimal_below {α : Type*} {R : α → α → Prop}
    [IsPreorder α R] (h : WellQuasiOrdered R) (x : α) :
    ∃ m, R m x ∧ ∀ y, R y m → R m y := by
  classical
  let minimal (m : α) : Prop := ∀ y, R y m → R m y
  refine h.wellFounded.induction (C := fun a => ∃ m, R m a ∧ minimal m) x ?_
  intro a ih
  by_cases hs : ∃ y, R y a ∧ ¬ R a y
  · obtain ⟨y, hya, hay⟩ := hs
    obtain ⟨m, hmy, hm⟩ := ih y ⟨hya, hay⟩
    exact ⟨m, trans_of R hmy hya, hm⟩
  · refine ⟨a, refl_of R a, ?_⟩
    intro y hya
    by_contra hay
    exact hs ⟨y, hya, hay⟩

/-- Lemma 7.1, M4.12, risk 5.14. A finite basis internal to the strip
for the simultaneous order. Minimality is stated up to equivalence. -/
theorem residual_run_basis (Γ : Finset (DirectedIRun b)) (S : Set (ZVec d))
    (D : AddSubmonoid (ZVec d)) (hD : D.FG) (hS : FinitaryCylindric D S) :
    ∃ B : Finset (IRun b), (B : Set (IRun b)) ⊆ residualRuns Γ S ∧
      (∀ r ∈ residualRuns Γ S, ∃ t ∈ B, stripRunLE D t r) ∧
      ∀ t ∈ B, ∀ r ∈ residualRuns Γ S, stripRunLE D r t → stripRunLE D t r := by
  classical
  let A := ↥(residualRuns Γ S)
  let R (x y : A) : Prop := stripRunLE D x.val y.val
  letI : IsPreorder (IRun b) (@IRunEmb d b) :=
    { refl := irunEmb_refl
      trans := fun _ _ _ h k => irunEmb_trans h k }
  have htarget : WellQuasiOrdered (fun x y : ↥S => PLe D x.val y.val) :=
    hS.wqo hD
  have hR : WellQuasiOrdered R := by
    intro v
    let seq (n : ℕ) : IRun b × ↥S :=
      ((v n).val, ⟨toZ (v n).val.tgt, (v n).property.2⟩)
    exact ((irunEmb_wqo (b := b)).prod htarget) seq
  letI : IsPreorder A R :=
    { refl := fun x => ⟨irunEmb_refl x.val, PLe.refl D _⟩
      trans := fun _ _ _ h k => ⟨irunEmb_trans h.1 k.1, PLe.trans h.2 k.2⟩ }
  obtain ⟨C, hC⟩ := wqo_exists_finset_basis hR
  choose m hm using (fun x : A => strip_minimal_below hR x)
  refine ⟨C.image (fun c => (m c).val), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
    exact (m c).property
  · intro r hr
    obtain ⟨c, hc, hcr⟩ := hC (⟨r, hr⟩ : A)
    exact ⟨(m c).val, Finset.mem_image.mpr ⟨c, hc, rfl⟩,
      trans_of R (hm c).1 hcr⟩
  · intro t ht r hr hrt
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp ht
    exact (hm c).2 (⟨r, hr⟩ : A) hrt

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

private theorem strip_zImage_finitary {Q : AddSubmonoid (NVec d)}
    {A : Set (NVec d)} (h : FinitaryCylindric Q A) :
    FinitaryCylindric (Q.map natToInt) (zImage A) := by
  classical
  obtain ⟨B, rfl⟩ := h
  refine ⟨B.image (fun a => natToInt a), ?_⟩
  apply Set.ext
  intro z
  constructor
  · rintro ⟨y, ⟨a, ha, p, hp, rfl⟩, rfl⟩
    exact ⟨natToInt a, Finset.mem_image.mpr ⟨a, ha, rfl⟩,
      natToInt p, ⟨p, hp, rfl⟩, (natToInt_add a p).symm⟩
  · rintro ⟨a, ha, q, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨x + p, ⟨x, hx, p, hp, rfl⟩, natToInt_add x p⟩

/-- Lemma 7.1, M4.12. Transfer both finitary sets to integers using
the common period monoid, and strip their difference. -/
theorem bottom_stripping (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (fs : FaceEnumeration (coneOf (sccPeriodsZ Γ))) :
    FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs
      (strips (sccPeriodsZ Γ) fs (zImage e.X) (zImage (sccEnvelope Γ))) := by
  obtain ⟨hfg, hfull, _, hmap, henv, _⟩ := bottom_geometry s.homogeneous hΓ
  refine face_stripping hfg hfull ?_ ?_ ?_ fs
  · simpa only [hmap] using strip_zImage_finitary e.finitary
  · simpa only [hmap] using strip_zImage_finitary henv
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨x, e.subset_envelope hx, rfl⟩

private theorem strip_face_le {C F : RatCone d} (h : IsFace C F) : F ≤ C := by
  obtain ⟨_, _, hmem⟩ := h
  intro x hx
  exact ((hmem x).mp hx).1

/-- Lemma 7.1, M4.12. Package the finite product-order bases as nodes
whose cones are exactly the assigned faces. -/
theorem exists_stripRefinement (hΓ : IsBottomSCC s.nodes Γ)
    (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S) :
    Nonempty (StripRefinement Γ fs S) := by
  classical
  obtain ⟨hfg, _, _, _, _, hcones⟩ := bottom_geometry s.homogeneous hΓ
  obtain ⟨w, hw⟩ := hΓ.nonempty
  let node (i : Fin fs.length) (r : IRun b) : DirectedIRun b :=
    { base := r
      cone := fs.face i
      cone_fg := face_fg (coneOf_fg hfg) (fs.isFace i)
      cone_nonneg := fun x hx =>
        w.cone_nonneg x (hcones w hw (strip_face_le (fs.isFace i) hx)) }
  have hb (i : Fin fs.length) :=
    residual_run_basis Γ (S i) (facePeriods (sccPeriodsZ Γ) (fs.face i))
      (facePeriods_fg hfg (fs.isFace i)) (hs.finitary i)
  choose B hB using hb
  refine ⟨{ nodes := fun i => (B i).image (node i)
            origins := ?_
            basis := ?_ }⟩
  · intro i u hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨(hB i).1 hr, rfl⟩
  · intro i r hr
    obtain ⟨t, ht, htr⟩ := (hB i).2.1 r hr
    exact ⟨node i t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, htr⟩

/-- Lemmas 7.4–7.5, M4.12, risk 5.14. Refinement stays inside a single
old concretization, and each embedded target difference is in the face monoid. -/
theorem refined_run_control (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {i : Fin fs.length} {u : DirectedIRun b}
    (hu : u ∈ f.nodes i) :
    (∃ w ∈ Γ, u.concretization ⊆ w.concretization) ∧
    ∀ r ∈ u.concretization, IRunEmb u.base r ∧
      toZ r.tgt - toZ u.base.tgt ∈ facePeriods (sccPeriodsZ Γ) (fs.face i) := by
  obtain ⟨horigin, hface⟩ := f.origins i u hu
  obtain ⟨w, hw, hbase⟩ := horigin.1
  obtain ⟨_, _, _, _, _, hcones⟩ := bottom_geometry s.homogeneous hΓ
  have hle : u.cone ≤ w.cone := by
    rw [hface]
    exact le_trans (strip_face_le (fs.isFace i)) (hcones w hw)
  obtain ⟨hruns, hperiods⟩ := directed_rebase hbase
  refine ⟨⟨w, hw, ?_⟩, ?_⟩
  · intro r hr
    exact hruns ⟨hr.1, hle hr.2⟩
  · intro r hr
    have hd : toZ r.tgt - toZ u.base.tgt ∈ (rebase w u.base).periods :=
      ⟨⟨r, hr.1, rfl⟩, hle hr.2⟩
    have hQ : toZ r.tgt - toZ u.base.tgt ∈ sccPeriodsZ Γ := by
      rw [bottom_periods_eq s.homogeneous hΓ w hw]
      exact hperiods hd
    refine ⟨hr.1, hQ, ?_⟩
    change zToQ (toZ r.tgt - toZ u.base.tgt) ∈ fs.face i
    rw [← hface]
    exact hr.2

/-- Lemma 7.5, M4.12. Every target represented by a refined node
stays in its own strip. -/
theorem refined_targets_in_strip (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {i : Fin fs.length}
    (hc : Cylindric (facePeriods (sccPeriodsZ Γ) (fs.face i)) (S i))
    {u : DirectedIRun b} (hu : u ∈ f.nodes i) :
    zImage (directedTargets u) ⊆ S i := by
  rintro z ⟨x, ⟨r, hr, rfl⟩, rfl⟩
  have hbase : toZ u.base.tgt ∈ S i := (f.origins i u hu).1.2
  have hd := ((refined_run_control hΓ f hu).2 r hr).2
  apply hc
  refine ⟨toZ u.base.tgt, hbase, toZ r.tgt - toZ u.base.tgt, hd, ?_⟩
  change toZ u.base.tgt + (toZ r.tgt - toZ u.base.tgt) = toZ r.tgt
  abel

private theorem strip_mem_allNodes_iff (f : StripRefinement Γ fs S)
    {u : DirectedIRun b} : u ∈ f.allNodes ↔ ∃ i, u ∈ f.nodes i := by
  classical
  simp [StripRefinement.allNodes, Finset.mem_biUnion]

/-- Lemma 7.5, M4.12. An outgoing edge to an old survivor would give
an outgoing edge from the old bottom component. -/
theorem refined_no_old_edge (hΓ : IsBottomSCC s.nodes Γ)
    (f : StripRefinement Γ fs S) {u v : DirectedIRun b}
    (hu : u ∈ f.allNodes) (hv : v ∈ s.nodes) (hout : v ∉ Γ) :
    ¬ DirectedEdge u v := by
  obtain ⟨i, hui⟩ := (strip_mem_allNodes_iff f).mp hu
  obtain ⟨w, hw, hsub⟩ := (refined_run_control hΓ f hui).1
  rintro ⟨a, ha, c, hc, hac⟩
  exact hout (hΓ.closed_edges w hw v hv ⟨a, hsub ha, c, hc, hac⟩)

private theorem strip_context_of_subrun {a c : IRun b}
    (h : Subrun a.val c.val) : ContextReach b a.tgt c.tgt := by
  rcases a with ⟨⟨x, p⟩, hp⟩
  rcases c with ⟨⟨y, q⟩, hq⟩
  change ∃ C : Context b x y, C.plug p = q at h
  obtain ⟨C, hplug⟩ := h
  change LeavesIn (Initial b) q.src at hq
  rw [← hplug] at hq
  exact contextReach_iff_context.mpr ⟨C, C.sideIn_of_leavesIn_plug p hq⟩

/-- Lemma 7.5, M4.12, risks 5.13–5.14. No backward edge between strips. -/
theorem refined_edge_index (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) {i j : Fin fs.length} {u v : DirectedIRun b}
    (hu : u ∈ f.nodes i) (hv : v ∈ f.nodes j) (he : DirectedEdge u v) : i ≤ j := by
  obtain ⟨_, _, _, hmap, _, _⟩ := bottom_geometry s.homogeneous hΓ
  have hnonneg (q : ZVec d) (hq : q ∈ sccPeriodsZ Γ) : 0 ≤ q := by
    rw [← hmap] at hq
    obtain ⟨p, _, rfl⟩ := hq
    exact toZ_nonneg p
  have hsafe : ∀ x ∈ zImage e.X, ∀ y ∈ zImage (sccEnvelope Γ) \ zImage e.X,
      ¬ integerContext b x y := by
    rintro x hx y hy ⟨a, c, rfl, rfl, hac⟩
    obtain ⟨p, hp, hpa⟩ := hx
    obtain ⟨q, hq, hqc⟩ := hy.1
    have ha : a ∈ e.X := natToInt_injective hpa ▸ hp
    have hc : c ∈ sccEnvelope Γ := natToInt_injective hqc ▸ hq
    exact e.no_escape a ha c ⟨hc, fun h => hy.2 ⟨c, h, rfl⟩⟩ hac
  obtain ⟨a, ha, c, hc, hac⟩ := he
  have hai : natToInt a.tgt ∈ S i :=
    refined_targets_in_strip hΓ f (hs.finitary i).cylindric hu
      ⟨a.tgt, ⟨a, ha, rfl⟩, rfl⟩
  have hcj : natToInt c.tgt ∈ S j :=
    refined_targets_in_strip hΓ f (hs.finitary j).cylindric hv
      ⟨c.tgt, ⟨c, hc, rfl⟩, rfl⟩
  apply le_of_not_gt
  intro hji
  exact face_stripping_no_backward_edges hs
    (integerContext_diagonal (b := b) (sccPeriodsZ Γ) hnonneg) hsafe
    j i hji _ hai _ hcj ⟨a.tgt, c.tgt, rfl, rfl, strip_context_of_subrun hac⟩

/-- Lemma 7.5, M4.12, risk 5.14. Mutual paths in the replacement
graph force equal strip indices for their refined endpoints. -/
theorem refined_scc_index (W : Finset (DirectedIRun b)) (f : StripRefinement Γ fs S)
    (hclosed : ∀ u ∈ f.allNodes, ∀ v ∈ W, DirectedEdge u v → v ∈ f.allNodes)
    (horder : ∀ i j, ∀ u ∈ f.nodes i, ∀ v ∈ f.nodes j, DirectedEdge u v → i ≤ j)
    {i j : Fin fs.length} {u v : DirectedIRun b}
    (hu : u ∈ f.nodes i) (hv : v ∈ f.nodes j)
    (hp : NodePath W u v) (hq : NodePath W v u) : i = j := by
  have walk {k : Fin fs.length} {a z : ↥W}
      (p : Relation.ReflTransGen (fun x y : ↥W => DirectedEdge x.val y.val) a z) :
      (∃ l, a.val ∈ f.nodes l ∧ k ≤ l) →
        ∃ l, z.val ∈ f.nodes l ∧ k ≤ l := by
    induction p with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro ha
      obtain ⟨m, hm, hkm⟩ := ih ha
      have hx : x.val ∈ f.allNodes := (strip_mem_allNodes_iff f).mpr ⟨m, hm⟩
      have hy : y.val ∈ f.allNodes := hclosed x.val hx y.val y.property hxy
      obtain ⟨l, hl⟩ := (strip_mem_allNodes_iff f).mp hy
      exact ⟨l, hl, le_trans hkm (horder m l x.val hm y.val hl hxy)⟩
  have path_le {k l : Fin fs.length} {a z : DirectedIRun b}
      (ha : a ∈ f.nodes k) (hz : z ∈ f.nodes l) (p : NodePath W a z) :
      k ≤ l := by
    obtain ⟨haW, hzW, steps⟩ := p
    obtain ⟨m, hm, hkm⟩ := walk (k := k) steps ⟨k, ha, le_rfl⟩
    have hml : m = l :=
      fs.injective ((f.origins m z hm).2.symm.trans (f.origins l z hz).2)
    simpa only [hml] using hkm
  exact le_antisymm (path_le hu hv hp) (path_le hv hu hq)

private theorem replacement_mem_allNodes (f : StripRefinement Γ fs S)
    {u : DirectedIRun b} :
    u ∈ f.allNodes ↔ ∃ i, u ∈ f.nodes i := by
  classical
  simp [StripRefinement.allNodes]

/-- Lemma 7.1, M4.12, risk 5.14. Cofinality removes the whole-cone
strip. The second dimension comparison is only weak. -/
theorem refined_dimension (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) {u : DirectedIRun b} (hu : u ∈ f.allNodes) :
    u.cone.dim < (coneOf (sccPeriodsZ Γ)).dim ∧
    ∀ w ∈ Γ, (coneOf (sccPeriodsZ Γ)).dim ≤ w.cone.dim := by
  obtain ⟨i, hi⟩ := (replacement_mem_allNodes f).mp hu
  obtain ⟨hbase, hcone⟩ := f.origins i u hi
  have hx : toZ u.base.tgt ∈ S i := hbase.2
  have hproper : fs.face i ≠ coneOf (sccPeriodsZ Γ) := by
    intro heq
    have hempty := hs.full_empty e.cofinal i heq
    simpa [hempty] using hx
  constructor
  · rw [hcone]
    exact proper_face_dim_lt (fs.isFace i) hproper
  · intro w hw
    obtain ⟨_, _, _, _, _, hle⟩ := bottom_geometry s.homogeneous hΓ
    have hsub : (coneOf (sccPeriodsZ Γ) : Set (QVec d)) ⊆
        (w.cone : Set (QVec d)) :=
      fun _ hx => hle w hw hx
    have hspan : (coneOf (sccPeriodsZ Γ)).span ≤ w.cone.span :=
      Submodule.span_mono hsub
    exact Submodule.finrank_mono hspan

/-- Lemma 7.1, M4.12, risk 5.14. In dimension zero cofinality exhausts
the envelope, so there are no residual runs to cover. -/
theorem bottom_zero_residual (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hz : (coneOf (sccPeriodsZ Γ)).dim = 0) :
    e.X = sccEnvelope Γ := by
  have hspan : (coneOf (sccPeriodsZ Γ)).span = ⊥ :=
    Submodule.finrank_eq_zero.mp hz
  apply le_antisymm e.subset_envelope
  intro x hx
  have hco : natToInt x ∈ zImage e.X - (sccPeriodsZ Γ : Set (ZVec d)) :=
    e.cofinal ⟨x, hx, rfl⟩
  obtain ⟨z, ⟨y, hy, rfl⟩, q, hq, heq⟩ := hco
  have hlin : zToQ q ∈ (coneOf (sccPeriodsZ Γ)).span :=
    Submodule.subset_span (zToQ_mem_coneOf hq)
  rw [hspan] at hlin
  have hq0 : q = 0 :=
    zToQ_injective (((Submodule.mem_bot _).mp hlin).trans (map_zero zToQ).symm)
  have hyx : y = x := by
    apply natToInt_injective
    simpa only [hq0, sub_zero] using heq
  exact hyx ▸ hy

private theorem replacement_target_mem_envelope {w : DirectedIRun b}
    {r : IRun b} (hw : w ∈ Γ) (hr : r ∈ w.concretization) :
    r.tgt ∈ sccEnvelope Γ := by
  have ht : r.tgt ∈ directedTargets w := ⟨r, hr, rfl⟩
  rw [directedTargets_eq] at ht
  obtain ⟨a, ha, p, hp, heq⟩ := ht
  have hlin : r.tgt ∈ linearEnvelope w :=
    ⟨a, ha, p, closedLin_extensive w.periods
      (show natToInt p ∈ w.periods from hp), heq⟩
  exact Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hw, hlin⟩⟩

/-- Lemma 7.1, M4.12. Coverage of old runs uses both comparisons in
the basis property to enter the new concretization. -/
theorem replacement_covers (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) :
    ∀ r : IRun b, r.tgt ∈ s.attractor ∪ e.X ∨
      ∃ w ∈ replaceNodes s.nodes Γ f.allNodes, r ∈ w.concretization := by
  classical
  intro r
  by_cases ha : r.tgt ∈ s.attractor ∪ e.X
  · exact Or.inl ha
  right
  rcases s.covers r with hat | ⟨w, hw, hr⟩
  · exact (ha (Or.inl hat)).elim
  by_cases hwΓ : w ∈ Γ
  · have hdiff : natToInt r.tgt ∈ zImage (sccEnvelope Γ) \ zImage e.X := by
      refine ⟨⟨r.tgt, replacement_target_mem_envelope hwΓ hr, rfl⟩, ?_⟩
      rintro ⟨x, hx, heq⟩
      have hxt : x = r.tgt := natToInt_injective heq
      exact ha (Or.inr (hxt ▸ hx))
    rw [← hs.covers] at hdiff
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hdiff
    have hres : r ∈ residualRuns Γ (S i) := ⟨⟨w, hwΓ, hr⟩, hi⟩
    obtain ⟨u, hu, hemb, p, hp, heq⟩ := f.basis i r hres
    have hdelta : toZ r.tgt - toZ u.base.tgt = p := by
      rw [heq]
      abel
    refine ⟨u, ?_, ?_⟩
    · apply Finset.mem_union.mpr
      exact Or.inr ((replacement_mem_allNodes f).mpr ⟨i, hu⟩)
    · change IRunEmb u.base r ∧ zToQ (toZ r.tgt - toZ u.base.tgt) ∈ u.cone
      refine ⟨hemb, ?_⟩
      rw [hdelta, (f.origins i u hu).2]
      exact hp.2
  · refine ⟨w, ?_, hr⟩
    apply Finset.mem_union.mpr
    exact Or.inl (Finset.mem_sdiff.mpr ⟨hw, hwΓ⟩)

private theorem replacement_restrict_path {U V : Finset (DirectedIRun b)}
    {P : DirectedIRun b → Prop}
    (hmem : ∀ x ∈ U, P x → x ∈ V)
    (hback : ∀ x ∈ U, ∀ y ∈ U, DirectedEdge x y → P y → P x)
    {u v : DirectedIRun b} (path : NodePath U u v) (hv : P v) :
    P u ∧ NodePath V u v := by
  have walk {a z : ↥U}
      (p : Relation.ReflTransGen (fun x y : ↥U => DirectedEdge x.val y.val) a z) :
      P z.val → P a.val ∧ NodePath V a.val z.val := by
    induction p with
    | refl =>
        intro ha
        have haV := hmem a.val a.property ha
        exact ⟨ha, haV, haV, .refl⟩
    | @tail m n _ he ih =>
        intro hn
        have hm := hback m.val m.property n.val n.property he hn
        obtain ⟨ha, haV, hmV, pV⟩ := ih hm
        refine ⟨ha, haV, hmem n.val n.property hn, ?_⟩
        exact pV.tail he
  obtain ⟨_, _, p⟩ := path
  exact walk p hv

private theorem replacement_homogeneous (hΓ : IsBottomSCC s.nodes Γ)
    (e : BottomExpansion s Γ)
    (hs : FaceStrippingSpec (sccPeriodsZ Γ) (zImage e.X) (zImage (sccEnvelope Γ)) fs S)
    (f : StripRefinement Γ fs S) :
    Homogeneous (replaceNodes s.nodes Γ f.allNodes) := by
  classical
  let W := replaceNodes s.nodes Γ f.allNodes
  have memW {v : DirectedIRun b} (hv : v ∈ W) :
      (v ∈ s.nodes ∧ v ∉ Γ) ∨ v ∈ f.allNodes := by
    simpa only [W, replaceNodes, Finset.mem_union, Finset.mem_sdiff] using hv
  have hclosed : ∀ u ∈ f.allNodes, ∀ v ∈ W, DirectedEdge u v → v ∈ f.allNodes := by
    intro u hu v hv he
    rcases memW hv with hold | hnew
    · exact (refined_no_old_edge hΓ f hu hold.1 hold.2 he).elim
    · exact hnew
  have oldPath {u v : DirectedIRun b} (p : NodePath W u v) (hv : v ∉ f.allNodes) :
      u ∉ f.allNodes ∧ NodePath s.nodes u v := by
    refine replacement_restrict_path (U := W) (V := s.nodes)
      (P := fun x => x ∉ f.allNodes) ?_ ?_ p hv
    · intro x hx hn
      rcases memW hx with hold | hnew
      · exact hold.1
      · exact (hn hnew).elim
    · intro x _ y hy he hny hx
      exact hny (hclosed x hx y hy he)
  intro u v hp hq
  by_cases hu : u ∈ f.allNodes
  · have hv : v ∈ f.allNodes := by
      by_contra hn
      exact (oldPath hp hn).1 hu
    obtain ⟨i, hui⟩ := (replacement_mem_allNodes f).mp hu
    obtain ⟨j, hvj⟩ := (replacement_mem_allNodes f).mp hv
    have hij : i = j :=
      refined_scc_index W f hclosed
        (fun i j x hx y hy he => refined_edge_index hΓ e hs f hx hy he)
        hui hvj hp hq
    calc
      u.cone = fs.face i := (f.origins i u hui).2
      _ = fs.face j := congrArg fs.face hij
      _ = v.cone := (f.origins j v hvj).2.symm
  · obtain ⟨hv, hqOld⟩ := oldPath hq hu
    exact s.homogeneous u v (oldPath hp hv).2 hqOld

/-- Lemma 7.1, M4.12. The specified expansion and replacement give
a smaller witness with the expanded attractor. -/
theorem replace_bottom_scc (hΓ : IsBottomSCC s.nodes Γ) (e : BottomExpansion s Γ) :
    ∃ t : SafetyWitness b Φ, t.attractor = s.attractor ∪ e.X ∧
      WitnessLT t.nodes s.nodes := by
  classical
  obtain ⟨hfgZ, _, hfgNat, _, _, _⟩ := bottom_geometry s.homogeneous hΓ
  obtain ⟨faces⟩ := exists_faceEnumeration (coneOf_fg hfgZ)
  have hs := bottom_stripping hΓ e faces
  obtain ⟨f⟩ := exists_stripRefinement hΓ e hs
  obtain ⟨w₀, hw₀⟩ := hΓ.nonempty
  have liftΓ {u v : DirectedIRun b} (p : NodePath Γ u v) :
      NodePath s.nodes u v :=
    (replacement_restrict_path (U := Γ) (V := s.nodes) (P := fun _ => True)
      (fun _ hw _ => hΓ.subset hw) (fun _ _ _ _ _ _ => True.intro)
      p True.intro).2
  have hold (w : DirectedIRun b) (hw : w ∈ Γ) : w.cone.dim = w₀.cone.dim :=
    congrArg RatCone.dim (s.homogeneous w w₀
      (liftΓ (hΓ.connected w hw w₀ hw₀))
      (liftΓ (hΓ.connected w₀ hw₀ w hw)))
  have hk : w₀.cone.dim ≤ d := by
    calc
      w₀.cone.dim ≤ Module.finrank ℚ (Fin d → ℚ) := Submodule.finrank_le w₀.cone.span
      _ = d := Module.finrank_fin_fun ℚ
  have hlt : WitnessLT (replaceNodes s.nodes Γ f.allNodes) s.nodes := by
    refine replaceNodes_lt hk hΓ.nonempty hΓ.subset hold ?_
    intro u hu
    obtain ⟨hsmall, hbound⟩ := refined_dimension hΓ e hs f hu
    exact lt_of_lt_of_le hsmall (hbound w₀ hw₀)
  exact ⟨{
    attractor := s.attractor ∪ e.X
    nodes := replaceNodes s.nodes Γ f.allNodes
    semilinear := s.semilinear.union (finitaryCylindric_isSemilinearSet hfgNat e.finitary)
    isAttractor := e.expanded_attractor
    safe := by
      rintro x (hx | hx)
      · exact s.safe hx
      · exact e.safe hx
    homogeneous := replacement_homogeneous hΓ e hs f
    covers := replacement_covers hΓ e hs f
  }, rfl, hlt⟩

end Replacement

/-- Lemma 7.1, M4.12. One strict witness reduction at fixed `Φ`. -/
theorem safetyWitness_step (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) (hne : s.nodes.Nonempty) :
    ∃ t : SafetyWitness b Φ, WitnessLT t.nodes s.nodes := by
  obtain ⟨Γ, hΓ⟩ := exists_bottom_scc s.nodes hne
  obtain ⟨e⟩ := expand_bottom_scc s hΦ hr hΓ
  obtain ⟨t, _, hlt⟩ := replace_bottom_scc hΓ e
  exact ⟨t, hlt⟩

end BvasReach.M4
