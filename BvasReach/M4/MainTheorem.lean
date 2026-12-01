import BvasReach.M4.Witness
import BvasReach.M4.SafeLin
import BvasReach.M4.FaceStrip

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ} {b : Bvas d} {Φ : Set (NVec d)}
variable {W Γ : Finset (DirectedIRun b)}

private theorem pathInd {u v : DirectedIRun b} (p : NodePath W u v)
    {P : DirectedIRun b → Prop} (start : u ∈ W → P u)
    (step : ∀ x ∈ W, ∀ y ∈ W, DirectedEdge x y → P x → P y) : P v := by
  obtain ⟨hu, _, h⟩ := p
  have walk {a z : ↥W}
      (t : Relation.ReflTransGen (fun i j : ↥W => DirectedEdge i.val j.val) a z) :
      P a.val → P z.val := by
    induction t with
    | refl => exact id
    | @tail x y _ e ih => exact fun ha => step _ x.property _ y.property e (ih ha)
  exact walk h (start hu)

private theorem restrictPath {V : Finset (DirectedIRun b)} {P : DirectedIRun b → Prop}
    (mem : ∀ x ∈ W, P x → x ∈ V)
    (back : ∀ x ∈ W, ∀ y ∈ W, DirectedEdge x y → P y → P x)
    {u v : DirectedIRun b} (p : NodePath W u v) : P v → P u ∧ NodePath V u v := by
  apply pathInd p (P := fun z => P z → P u ∧ NodePath V u z)
  · intro hu h
    exact ⟨h, mem u hu h, mem u hu h, .refl⟩
  · intro x hx y hy e ih h
    obtain ⟨ha, huV, _, t⟩ := ih (back x hx y hy e h)
    exact ⟨ha, huV, mem y hy h, t.tail e⟩

private theorem inEnvelope {x : NVec d} :
    x ∈ sccEnvelope Γ ↔ ∃ v ∈ Γ, x ∈ linearEnvelope v := by
  simp only [sccEnvelope, Set.mem_iUnion, exists_prop]

private theorem runEnvelope {v : DirectedIRun b} {r : IRun b}
    (hr : r ∈ v.concretization) : r.tgt ∈ linearEnvelope v := by
  have ht : r.tgt ∈ directedTargets v := ⟨r, hr, rfl⟩
  rw [directedTargets_eq] at ht
  obtain ⟨a, ha, p, hp, he⟩ := ht
  exact ⟨a, ha, p, closedLin_extensive v.periods (show natToInt p ∈ v.periods from hp), he⟩

private theorem alongSubrun {A : Set (NVec d)} (hA : Attractor b A)
    {a c : IRun b} (e : Subrun a.val c.val) {p : NVec d}
    (ha : a.tgt + p ∈ A) : c.tgt + p ∈ A := by
  obtain ⟨C, he⟩ := e
  have hC : C.SideIn (Initial b) := by
    apply C.sideIn_of_leavesIn_plug a.val.2
    rw [he]
    exact c.property
  apply hA
  rw [reachMany_eq_reachOne]
  exact reachOne_iff_context.mpr ⟨_, ha, C.raise p,
    (C.raise p).sideIn_mono ((C.sideIn_raise p (Initial b)).mpr hC) (fun _ hz => Or.inr hz)⟩

private theorem bottomStep (s : SafetyWitness b Φ) (hr : ReachSet b ⊆ Φ)
    (hΓ : IsBottomSCC s.nodes Γ) {w : DirectedIRun b} (hw : w ∈ Γ) :
    ReachOne b (directedTargets w) (s.attractor ∪ ReachSet b) ⊆
      s.attractor ∪ (sccEnvelope Γ ∩ Φ) := by
  classical
  intro y hy
  obtain ⟨ρ, pre, x, post, hsrc, hx, hpre, hpost⟩ := mem_reachOne_iff_split.mp hy
  obtain ⟨r, hrw, rfl⟩ := hx
  have hall : LeavesIn (s.attractor ∪ ReachSet b) ρ.src := by
    rw [hsrc]
    exact (leavesIn_append _ _ _).mpr ⟨hpre, (leavesIn_cons _ _ _).mpr
      ⟨Or.inr (mem_reachSet_iff_irun.mpr ⟨r, rfl⟩), hpost⟩⟩
  by_cases hit : LeavesHit s.attractor ρ.src
  · exact Or.inl ((attractor_iff_reachSet.mp s.isAttractor) ⟨ρ, hall, hit⟩)
  have hi : y ∈ ReachOne b (directedTargets w) (Initial b) := by
    have h := LeavesIn.resolve_left hall hit
    rw [hsrc] at h
    obtain ⟨hl, ht⟩ := (leavesIn_append _ _ _).mp h
    rw [← reachOne_reachSet_eq]
    exact mem_reachOne_iff_split.mpr
      ⟨ρ, pre, _, post, hsrc, ⟨r, hrw, rfl⟩, hl, ((leavesIn_cons _ _ _).mp ht).2⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, C, hC⟩ := reachOne_iff_context.mp hi
  let t : IRun b := ⟨⟨y, C.plug a.val.2⟩, C.leavesIn_plug hC a.val.2 a.property⟩
  rcases s.covers t with h | ⟨v, hv, ht⟩
  · exact Or.inl h
  · have edge : DirectedEdge w v := ⟨a, ha, t, ht, C, rfl⟩
    exact Or.inr ⟨inEnvelope.mpr ⟨v, hΓ.closed_edges w hw v hv edge, runEnvelope ht⟩,
      hr (mem_reachSet_iff_irun.mpr ⟨t, rfl⟩)⟩

private theorem expandRegion (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) (hΓ : IsBottomSCC s.nodes Γ)
    {w : DirectedIRun b} (hw : w ∈ Γ) :
    ∃ R : Set (NVec d), let X := R ∩ sccEnvelope Γ
      Attractor b R ∧ FinitaryCylindric (sccPeriods Γ) X ∧
      Attractor b (s.attractor ∪ X) ∧ s.attractor ∪ X ⊆ Φ ∧
      zImage (sccEnvelope Γ) ⊆ zImage X - (sccPeriodsZ Γ : Set (ZVec d)) := by
  let Q := sccPeriods Γ
  let E := sccEnvelope Γ
  let I := s.attractor ∪ ReachSet b
  let T := s.attractor ∪ (E ∩ Φ)
  obtain ⟨_, _, hfg, _, hfin, _⟩ := bottom_geometry s.homogeneous hΓ
  have common {v : DirectedIRun b} (hv : v ∈ Γ) : linearPeriodsNat v = Q := by
    change v.linearPeriods.comap natToInt = (sccPeriodsZ Γ).comap natToInt
    rw [bottom_periods_eq s.homogeneous hΓ v hv]
  have offset {v : DirectedIRun b} (hv : v ∈ Γ) {x : NVec d}
      (hx : x ∈ linearEnvelope v) : ∃ k ∈ Q, v.base.tgt + k = x := by
    obtain ⟨a, ha, k, hk, he⟩ := hx
    have eq : a = v.base.tgt := ha
    exact ⟨k, by rw [← common hv]; exact hk, eq ▸ he⟩
  let P := w.periods.comap natToInt
  have hm : P.map natToInt = w.periods := (directed_periods_transport w).1
  have hlin : closedLinNat P = Q := by rw [closedLinNat, hm]; exact common hw
  have hind := attractor_union_reach_inductive s.isAttractor
  have hT : IsSemilinearSet T :=
    s.semilinear.union ((finitaryCylindric_isSemilinearSet hfg hfin).inter hΦ)
  obtain ⟨p, hp, hsafe⟩ := bvas_safe_linearization b s.semilinear hind w.base.tgt P
    (by rw [hm]; exact directed_periods_asymptoticallyDefinable w) T hT
    (by simpa only [directedTargets_eq] using bottomStep s hr hΓ hw) (by
      rw [hlin]
      rintro x (ha | ⟨he, _⟩)
      · exact ⟨x, Or.inl ha, 0, Q.zero_mem, add_zero _⟩
      · obtain ⟨v, hv, hx⟩ := inEnvelope.mp he
        obtain ⟨k, hk, eq⟩ := offset hv hx
        exact ⟨v.base.tgt, Or.inr (mem_reachSet_iff_irun.mpr ⟨v.base, rfl⟩), k, hk, eq⟩)
  rw [hlin] at hsafe
  let B : Set (NVec d) := {w.base.tgt + p} + (Q : Set (NVec d))
  let R := ReachMany b B I
  have hA : Attractor b R := by
    intro y hy
    apply reachMany_flatten (b := b) (X := B) (Y := I)
    exact reachMany_mono (fun _ hz => hz) (fun _ hz => Or.inr (initial_subset_reachSet hz)) hy
  have cyl : Cylindric Q R := by
    have base : Cylindric Q B := by
      rintro _ ⟨_, ⟨a, ha, k, hk, rfl⟩, q, hq, rfl⟩
      exact ⟨a, ha, k + q, Q.add_mem hk hq, (add_assoc ..).symm⟩
    change Cylindric Q (ReachMany b B I)
    rw [reachMany_eq_reachOne]
    rintro _ ⟨z, hz, q, hq, rfl⟩
    obtain ⟨x, hx, C, hC⟩ := reachOne_iff_context.mp hz
    exact reachOne_iff_context.mpr ⟨x + q, base ⟨x, hx, q, hq, rfl⟩,
      C.raise q, (C.sideIn_raise q (B ∪ I)).mpr hC⟩
  have interCyl : Cylindric Q (R ∩ E) := by
    rintro _ ⟨y, ⟨hy, he⟩, q, hq, rfl⟩
    exact ⟨cyl ⟨y, hy, q, hq, rfl⟩, hfin.cylindric ⟨y, he, q, hq, rfl⟩⟩
  refine ⟨R, hA, finitaryCylindric_of_subset hfg interCyl hfin (fun _ hx => hx.2), ?_, ?_, ?_⟩
  · have eq : s.attractor ∪ (R ∩ E) = s.attractor ∪ R := by
      ext x
      have bound : x ∈ R → x ∈ s.attractor ∨ (x ∈ E ∧ x ∈ Φ) := fun h => hsafe h
      change (_ ∨ _ ∧ _) ↔ _ ∨ _
      tauto
    rw [eq]
    exact attractor_extend s.isAttractor hind (fun _ hx => Or.inl hx)
  · rintro x (ha | ⟨hx, _⟩)
    · exact s.safe ha
    · exact Or.elim (hsafe hx) (fun ha => s.safe ha) (fun h => h.2)
  · let Touch (v : DirectedIRun b) := ∃ q ∈ Q, v.base.tgt + q ∈ R
    have enter {v : DirectedIRun b} (hv : v ∈ Γ) {x q : NVec d}
        (hx : x ∈ linearEnvelope v) (hit : v.base.tgt + q ∈ R) : x + q ∈ R := by
      obtain ⟨k, hk, rfl⟩ := offset hv hx
      exact cyl ⟨_, hit, k, hk, by change (v.base.tgt + q) + k = _; ac_rfl⟩
    have seed : Touch w := by
      refine ⟨p, ?_, subset_reachMany b B I ⟨_, rfl, 0, Q.zero_mem, add_zero _⟩⟩
      rw [← common hw]
      exact closedLin_extensive w.periods hp
    have touch {v : DirectedIRun b} (hv : v ∈ Γ) : Touch v := by
      apply pathInd (hΓ.connected w hw v hv) (P := Touch) (fun _ => seed)
      rintro i hi j hj ⟨a, ha, c, hc, edge⟩ ⟨q, hq, hit⟩
      obtain ⟨k, hk, eq⟩ := offset hj (runEnvelope hc)
      refine ⟨k + q, Q.add_mem hk hq, ?_⟩
      rw [← add_assoc, eq]
      exact alongSubrun hA edge (enter hi (runEnvelope ha) hit)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, he⟩ := inEnvelope.mp hx
    obtain ⟨q, hq, hit⟩ := touch hv
    exact ⟨natToInt (x + q), ⟨_, ⟨enter hv he hit, hfin.cylindric ⟨x, hx, q, hq, rfl⟩⟩, rfl⟩,
      natToInt q, hq, by simp⟩

private theorem liftFinitary {Q : AddSubmonoid (NVec d)} {A : Set (NVec d)}
    (h : FinitaryCylindric Q A) : FinitaryCylindric (Q.map natToInt) (zImage A) := by
  classical
  obtain ⟨B, rfl⟩ := h
  refine ⟨B.image (fun a => natToInt a), ?_⟩
  rw [Finset.coe_image]
  exact Set.image_add natToInt

private theorem liftMem {A : Set (NVec d)} {x : NVec d} :
    natToInt x ∈ zImage A ↔ x ∈ A :=
  ⟨fun ⟨y, hy, he⟩ => natToInt_injective he ▸ hy, fun h => ⟨x, h, rfl⟩⟩

private structure StripNode (Γ : Finset (DirectedIRun b)) (F : RatCone d)
    (S : Set (ZVec d)) (u : DirectedIRun b) : Prop where
  face : u.cone = F
  base_mem : toZ u.base.tgt ∈ S
  origin : ∃ w ∈ Γ, u.concretization ⊆ w.concretization
  targets : ∀ r ∈ u.concretization, toZ r.tgt ∈ S

private theorem stripBasis (hW : Homogeneous W) (hΓ : IsBottomSCC W Γ)
    {F : RatCone d} (hf : IsFace (coneOf (sccPeriodsZ Γ)) F)
    {S : Set (ZVec d)} (hs : FinitaryCylindric (facePeriods (sccPeriodsZ Γ) F) S) :
    ∃ N : Finset (DirectedIRun b), (∀ u ∈ N, StripNode Γ F S u) ∧
      ∀ r : IRun b, (∃ w ∈ Γ, r ∈ w.concretization) → toZ r.tgt ∈ S →
        ∃ u ∈ N, r ∈ u.concretization := by
  classical
  obtain ⟨fg, _, _, _, _, cones⟩ := bottom_geometry hW hΓ
  have sub : F ≤ coneOf (sccPeriodsZ Γ) := by
    obtain ⟨_, _, h⟩ := hf
    exact fun x hx => ((h x).mp hx).1
  obtain ⟨w₀, hw₀⟩ := hΓ.nonempty
  let D := facePeriods (sccPeriodsZ Γ) F
  let A := {r : IRun b // (∃ w ∈ Γ, r ∈ w.concretization) ∧ toZ r.tgt ∈ S}
  let node (a : A) : DirectedIRun b :=
    { base := a.val
      cone := F
      cone_fg := face_fg (coneOf_fg fg) hf
      cone_nonneg := fun x hx => w₀.cone_nonneg x (cones w₀ hw₀ (sub hx)) }
  let L (a c : A) := IRunEmb a.val c.val ∧ PLe D (toZ a.val.tgt) (toZ c.val.tgt)
  letI : IsPreorder (IRun b) (@IRunEmb d b) :=
    { refl := irunEmb_refl, trans := fun _ _ _ h k => irunEmb_trans h k }
  letI : IsPreorder A L :=
    { refl := fun a => ⟨irunEmb_refl _, PLe.refl D _⟩
      trans := fun _ _ _ h k => ⟨irunEmb_trans h.1 k.1, PLe.trans h.2 k.2⟩ }
  have order : WellQuasiOrdered L := by
    intro f
    have ht := hs.wqo (facePeriods_fg fg hf)
    exact ((irunEmb_wqo (b := b)).prod ht)
      (fun n => ((f n).val, (⟨toZ (f n).val.tgt, (f n).property.2⟩ : ↥S)))
  obtain ⟨B, basis⟩ := wqo_exists_finset_basis order
  refine ⟨B.image node, ?_, ?_⟩
  · intro u hu
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w, hw, hbase⟩ := a.property.1
    have leCone := le_trans sub (cones w hw)
    obtain ⟨runs, periods⟩ := directed_rebase hbase
    refine ⟨rfl, a.property.2, ⟨w, hw, fun r hr => runs ⟨hr.1, leCone hr.2⟩⟩, ?_⟩
    intro r hr
    have hd : toZ r.tgt - toZ a.val.tgt ∈ D := by
      refine ⟨?_, hr.2⟩
      rw [bottom_periods_eq hW hΓ w hw]
      exact periods ⟨⟨r, hr.1, rfl⟩, leCone hr.2⟩
    exact hs.cylindric ⟨_, a.property.2, _, hd, by
      change toZ a.val.tgt + (toZ r.tgt - toZ a.val.tgt) = toZ r.tgt
      abel⟩
  · intro r hr hz
    obtain ⟨a, ha, emb, p, hp, eq⟩ := basis (⟨r, hr, hz⟩ : A)
    have he : toZ r.tgt = toZ a.val.tgt + p := eq
    have hd : toZ r.tgt - toZ a.val.tgt = p := by rw [he]; abel
    refine ⟨node a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, emb, ?_⟩
    change zToQ (toZ r.tgt - toZ a.val.tgt) ∈ F
    rw [hd]
    exact hp.2

-- Paths starting in a layer can only move up. Paths ending outside all
-- layers lie entirely in the original graph.
private theorem layeredHomogeneous {O : Finset (DirectedIRun b)} {n : ℕ}
    {N : Fin n → Finset (DirectedIRun b)} {F : Fin n → RatCone d}
    (hO : Homogeneous O) (inj : Function.Injective F)
    (label : ∀ i, ∀ u ∈ N i, u.cone = F i)
    (old : ∀ u ∈ W, (¬ ∃ i, u ∈ N i) → u ∈ O)
    (step : ∀ i, ∀ u ∈ N i, ∀ v ∈ W, DirectedEdge u v → ∃ j, v ∈ N j ∧ i ≤ j) :
    Homogeneous W := by
  classical
  have forward {u v i} (p : NodePath W u v) (hi : u ∈ N i) :
      ∃ j, v ∈ N j ∧ i ≤ j := by
    apply pathInd p (P := fun z => ∃ j, z ∈ N j ∧ i ≤ j) (fun _ => ⟨i, hi, le_rfl⟩)
    rintro x _ y hy e ⟨k, hk, hik⟩
    obtain ⟨j, hj, hkj⟩ := step k x hk y hy e
    exact ⟨j, hj, hik.trans hkj⟩
  have backward {u v} (p : NodePath W u v) := restrictPath
    (P := fun x => ¬ ∃ i, x ∈ N i) old (by
      rintro x _ y hy e hn ⟨i, hi⟩
      obtain ⟨j, hj, _⟩ := step i x hi y hy e
      exact hn ⟨j, hj⟩) p
  intro u v hp hq
  by_cases hu : ∃ i, u ∈ N i
  · obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj, hij⟩ := forward hp hi
    obtain ⟨k, hk, hjk⟩ := forward hq hj
    have eq : k = i := inj ((label k u hk).symm.trans (label i u hi))
    subst k
    exact (label i u hi).trans ((congrArg F (le_antisymm hij hjk)).trans (label j v hj).symm)
  · obtain ⟨hv, q⟩ := backward hq hu
    exact hO u v (backward hp hv).2 q

theorem safetyWitness_step (s : SafetyWitness b Φ) (hΦ : IsSemilinearSet Φ)
    (hr : ReachSet b ⊆ Φ) (hne : s.nodes.Nonempty) :
    ∃ t : SafetyWitness b Φ, WitnessLT t.nodes s.nodes := by
  classical
  obtain ⟨Γ, hΓ⟩ := exists_bottom_scc s.nodes hne
  obtain ⟨w, hw⟩ := hΓ.nonempty
  obtain ⟨R, hR, hX, attract, safe, cofinal⟩ := expandRegion s hΦ hr hΓ hw
  let E := sccEnvelope Γ
  let X := R ∩ E
  let Q := sccPeriodsZ Γ
  obtain ⟨fg, full, fgN, hmap, env, cones⟩ := bottom_geometry s.homogeneous hΓ
  obtain ⟨fs⟩ := exists_faceEnumeration (coneOf_fg fg)
  let S := strips Q fs (zImage X) (zImage E)
  have lifted {A : Set (NVec d)} (h : FinitaryCylindric (sccPeriods Γ) A) :
      FinitaryCylindric Q (zImage A) := by
    rw [show Q = (sccPeriods Γ).map natToInt from hmap.symm]; exact liftFinitary h
  have hs : FaceStrippingSpec Q (zImage X) (zImage E) fs S :=
    face_stripping fg full (lifted hX) (lifted env)
      (fun _ ⟨x, hx, he⟩ => ⟨x, hx.2, he⟩) fs
  choose N spec cover using fun i => stripBasis s.homogeneous hΓ (fs.isFace i) (hs.finitary i)
  let U := Finset.univ.biUnion N
  let W := replaceNodes s.nodes Γ U
  have memU {u} : u ∈ U ↔ ∃ i, u ∈ N i := by simp [U]
  have memW {u} : u ∈ W ↔ (u ∈ s.nodes ∧ u ∉ Γ) ∨ ∃ i, u ∈ N i := by
    simp only [W, replaceNodes, Finset.mem_union, Finset.mem_sdiff, memU]
  have advance (i) (u) (hu : u ∈ N i) (v) (hv : v ∈ W) (edge : DirectedEdge u v) :
      ∃ j, v ∈ N j ∧ i ≤ j := by
    obtain ⟨a, ha, c, hc, e⟩ := edge
    rcases memW.mp hv with ⟨hv, hout⟩ | ⟨j, hj⟩
    · obtain ⟨z, hz, sub⟩ := (spec i u hu).origin
      exact (hout (hΓ.closed_edges z hz v hv ⟨a, sub ha, c, hc, e⟩)).elim
    · refine ⟨j, hj, le_of_not_gt ?_⟩
      intro hji
      obtain ⟨q, hq, hit⟩ :=
        strip_translate_into_X hs hji ((spec i u hu).targets a ha)
      have hqQ : q ∈ (sccPeriods Γ).map natToInt := by rw [hmap]; exact hq.1
      obtain ⟨p, _, rfl⟩ := hqQ
      have source : a.tgt + p ∈ X := liftMem.mp (by rw [natToInt_add]; exact hit)
      have dest : natToInt (c.tgt + p) ∈ S j := by
        rw [natToInt_add]
        exact (hs.finitary j).cylindric ⟨_, (spec j v hj).targets c hc, _, hq, rfl⟩
      have diff : natToInt (c.tgt + p) ∈ zImage E \ zImage X := by
        rw [← hs.covers]
        exact Set.mem_iUnion.mpr ⟨j, dest⟩
      exact diff.2 (liftMem.mpr ⟨alongSubrun hR e source.1, liftMem.mp diff.1⟩)
  refine ⟨{
    attractor := s.attractor ∪ X
    nodes := W
    semilinear := s.semilinear.union (finitaryCylindric_isSemilinearSet fgN hX)
    isAttractor := attract
    safe := safe
    homogeneous := layeredHomogeneous s.homogeneous fs.injective
      (fun i u hu => (spec i u hu).face)
      (fun _ hu hn => ((memW.mp hu).resolve_right hn).1) advance
    covers := ?_
  }, ?_⟩
  · intro r
    rcases s.covers r with ha | ⟨v, hv, hrv⟩
    · exact Or.inl (Or.inl ha)
    by_cases h : v ∈ Γ
    · by_cases hx : r.tgt ∈ X
      · exact Or.inl (Or.inr hx)
      have diff : natToInt r.tgt ∈ zImage E \ zImage X :=
        ⟨liftMem.mpr (inEnvelope.mpr ⟨v, h, runEnvelope hrv⟩), fun hz => hx (liftMem.mp hz)⟩
      rw [← hs.covers] at diff
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp diff
      obtain ⟨u, hu, hru⟩ := cover i r ⟨v, h, hrv⟩ hi
      exact Or.inr ⟨u, memW.mpr (Or.inr ⟨i, hu⟩), hru⟩
    · exact Or.inr ⟨v, memW.mpr (Or.inl ⟨hv, h⟩), hrv⟩
  · have liftPath {u v} (p : NodePath Γ u v) : NodePath s.nodes u v :=
      (restrictPath (P := fun _ => True) (fun _ h _ => hΓ.subset h)
        (fun _ _ _ _ _ _ => True.intro) p True.intro).2
    have bound : w.cone.dim ≤ d := by
      calc
        _ ≤ Module.finrank ℚ (Fin d → ℚ) := Submodule.finrank_le w.cone.span
        _ = d := Module.finrank_fin_fun ℚ
    apply replaceNodes_lt bound hΓ.nonempty hΓ.subset
    · intro v hv
      exact congrArg RatCone.dim (s.homogeneous v w (liftPath (hΓ.connected v hv w hw))
        (liftPath (hΓ.connected w hw v hv)))
    · intro u hu
      obtain ⟨i, hi⟩ := memU.mp hu
      have node := spec i u hi
      have proper : fs.face i ≠ coneOf Q := by
        intro he
        have hx := node.base_mem
        simpa [hs.full_empty cofinal i he] using hx
      rw [node.face]
      apply lt_of_lt_of_le (proper_face_dim_lt (fs.isFace i) proper)
      have sub : (coneOf Q : Set (QVec d)) ⊆ (w.cone : Set (QVec d)) :=
        fun _ hx => cones w hw hx
      exact Submodule.finrank_mono (Submodule.span_mono sub)

end BvasReach.M4
