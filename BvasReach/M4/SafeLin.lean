import BvasReach.M4.Asymptotic
import BvasReach.M4.Amalgamation
import BvasReach.M4.WSVAS

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ}

def closedLinNat (P : AddSubmonoid (NVec d)) : AddSubmonoid (NVec d) :=
  (closedLin (P.map natToInt)).comap natToInt

private theorem safe_closedLin_nonneg (P : AddSubmonoid (NVec d))
    {z : ZVec d} (hz : z ∈ closedLin (P.map natToInt)) :
    0 ≤ z := by
  have hcl := ((mem_closedLin (P.map natToInt) z).mp hz).2
  intro i
  -- CHECK: isClosed_le and continuous_apply for the product topology on QVec.
  have hc : IsClosed {v : QVec d | 0 ≤ v i} :=
    isClosed_le continuous_const (continuous_apply i)
  have hcone : (coneOf (P.map natToInt) : Set (QVec d)) ⊆
      {v : QVec d | 0 ≤ v i} := by
    intro v hv
    obtain ⟨n, hn, u, hu, he⟩ :=
      (mem_coneOf_iff (P.map natToInt) v).mp hv
    obtain ⟨w, _, rfl⟩ := hu
    have hi := congrFun he i
    change (n : ℚ) * v i = ((w i : ℤ) : ℚ) at hi
    have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
    have hwq : 0 ≤ ((w i : ℤ) : ℚ) := by positivity
    change 0 ≤ v i
    by_contra! hneg
    have hprod := mul_neg_of_pos_of_neg hnq hneg
    rw [hi] at hprod
    exact (not_lt_of_ge hwq) hprod
  have hi : 0 ≤ zToQ z i := closure_minimal hcone hc hcl
  change 0 ≤ (z i : ℚ) at hi
  change 0 ≤ z i
  exact_mod_cast hi

/-- Lemma 5.4, M4.9. Natural periods recover the entire integer
linearization, and its finite generation transfers back to naturals. -/
theorem closedLinNat_transport (P : AddSubmonoid (NVec d))
    (h : AsymptoticallyDefinable (P.map natToInt)) :
    (closedLinNat P).map natToInt = closedLin (P.map natToInt) ∧
    (closedLinNat P).FG := by
  have hm : (closedLinNat P).map natToInt = closedLin (P.map natToInt) := by
    apply le_antisymm
    · rintro z ⟨u, hu, rfl⟩
      exact hu
    · intro z hz
      have he : natToInt (toN z) = z :=
        toZ_toN (safe_closedLin_nonneg P hz)
      refine ⟨toN z, ?_, he⟩
      change natToInt (toN z) ∈ closedLin (P.map natToInt)
      rwa [he]
  refine ⟨hm, AddSubmonoid.FG.map_injective natToInt natToInt_injective ?_⟩
  rw [hm]
  exact closedLin_fg h

def WStep (V : WSVAS d) (x y : NVec d) : Prop :=
  ∃ t : V.Transition, toZ y = toZ x + V.action t

def WReach (V : WSVAS d) (X : Set (NVec d)) : Set (NVec d) :=
  {y | ∃ x ∈ X, Nonempty (WPath V x y)}

def BVSideStep (b : Bvas d) (I : Set (NVec d)) (x y : NVec d) : Prop :=
  (∃ r ∈ b.unaryRules, toZ y = toZ x + r) ∨
  ∃ r ∈ b.binaryRules, ∃ z ∈ I, toZ y = toZ x + toZ z + r

private theorem safe_linear_subsequence {S : Set (NVec d)}
    (hS : IsSemilinearSet S) (f : ℕ → NVec d) (hf : ∀ n, f n ∈ S) :
    ∃ (g : ℕ ↪o ℕ) (b : NVec d) (D : AddSubmonoid (NVec d)),
      D.FG ∧ (∀ w ∈ D, b + w ∈ S) ∧
      ∀ n : ℕ, ∃ w ∈ D, b + w = f (g n) := by
  classical
  obtain ⟨F, hF, hU⟩ := isSemilinearSet_iff.mp hS
  have hex (n : ℕ) : ∃ t : ↥F, f n ∈ t.val := by
    have hn := hf n
    rw [hU] at hn
    obtain ⟨t, htF, hnt⟩ := Set.mem_sUnion.mp hn
    exact ⟨⟨t, htF⟩, hnt⟩
  choose tag htag using hex
  letI : IsPreorder ↥F (@Eq ↥F) :=
    { refl := fun _ => rfl
      trans := fun _ _ _ h₁ h₂ => h₁.trans h₂ }
  letI : Std.Refl (@Eq ↥F) := ⟨fun _ => rfl⟩
  have heq : WellQuasiOrdered (@Eq ↥F) := Finite.wellQuasiOrdered _
  obtain ⟨g, hg⟩ := heq.exists_monotone_subseq tag
  obtain ⟨b, D, hD, hdesc⟩ :=
    isLinearSet_iff_exists_fg_eq_vadd.mp (hF _ (tag (g 0)).property)
  have hsub : (tag (g 0)).val ⊆ S := by
    intro z hz
    rw [hU]
    exact Set.mem_sUnion.mpr ⟨_, (tag (g 0)).property, hz⟩
  refine ⟨g, b, D, hD, ?_, ?_⟩
  · intro w hw
    apply hsub
    rw [hdesc]
    exact ⟨w, hw, rfl⟩
  · intro n
    have hn : f (g n) ∈ (tag (g 0)).val := by
      rw [hg 0 n (Nat.zero_le n)]
      exact htag (g n)
    rw [hdesc] at hn
    exact hn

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
  classical
  obtain ⟨g, b, D, hD, hinside, hrep⟩ :=
    safe_linear_subsequence (S := Tᶜ) hT.compl (fun n => (r n).tgt) hbad
  choose w hw hbw using hrep
  letI : IsPreorder ↥Q (fun u v : ↥Q => PLe Q u.val v.val) :=
    { refl := fun u => PLe.refl Q u.val
      trans := fun _ _ _ huv hvw => PLe.trans huv hvw }
  have hQw : WellQuasiOrdered (fun u v : ↥Q => PLe Q u.val v.val) :=
    periodic_wqo_of_fg Q hQ
  have hDw : WellQuasiOrdered (fun u v : ↥D => PLe D u.val v.val) :=
    periodic_wqo_of_fg D hD
  let f (j : ℕ) : WRun V × ↥Q × ↥D :=
    (r (g j), ⟨q (g j), hq (g j)⟩, ⟨w j, hw j⟩)
  obtain ⟨i, j, hij, hemb, hqq, hww⟩ :=
    ((wrunEmb_wqo (V := V)).prod (hQw.prod hDw)) f
  change WRunEmb (r (g i)) (r (g j)) at hemb
  change PLe Q (q (g i)) (q (g j)) at hqq
  change PLe D (w i) (w j) at hww
  obtain ⟨dq, hdq, hqeq⟩ := hqq
  obtain ⟨dt, hdt, hweq⟩ := hww
  refine ⟨g i, g j, g.strictMono hij, hemb, dq, hdq, hqeq, dt, ?_, ?_⟩
  · calc
      (r (g j)).tgt = b + w j := (hbw j).symm
      _ = b + (w i + dt) := congrArg (fun v => b + v) hweq
      _ = (r (g i)).tgt + dt := by rw [← hbw i, add_assoc]
  · intro k
    rw [← hbw i, add_assoc]
    exact hinside _ (D.add_mem (hw i) (D.nsmul_mem hdt k))

/-- Lemmas 4.7 and 5.4, M4.9, risk 5.9. The multiplier used by
`wrun_pump` is strictly positive. -/
theorem safe_positive_multiplier (P : AddSubmonoid (NVec d)) :
    ∃ p ∈ P, ∀ y ∈ closedLinNat P, ∀ x ∈ ({p} + (closedLinNat P : Set (NVec d))),
      ∃ k : ℕ, 0 < k ∧ y + k • x ∈ P := by
  obtain ⟨z, hz, hcenter⟩ := exists_center_translate (P.map natToInt)
  obtain ⟨p, hp, rfl⟩ := hz
  refine ⟨p, hp, ?_⟩
  intro y hy x hx
  obtain ⟨b, hb, v, hv, rfl⟩ := hx
  have hbp : b = p := hb
  subst b
  change natToInt y ∈ closedLin (P.map natToInt) at hy
  change natToInt v ∈ closedLin (P.map natToInt) at hv
  have hyg := ((mem_closedLin (P.map natToInt) (natToInt y)).mp hy).1
  have hxz : natToInt (p + v) ∈
      ({natToInt p} + (closedLin (P.map natToInt) : Set (ZVec d))) :=
    ⟨natToInt p, rfl, natToInt v, hv, (natToInt_add p v).symm⟩
  obtain ⟨r, hr⟩ := hcenter (natToInt y) hyg (natToInt (p + v)) hxz
  refine ⟨r + 1, by omega, ?_⟩
  have hmem : natToInt (y + (r + 1) • (p + v)) ∈ P.map natToInt := by
    rw [map_add, map_nsmul]
    exact hr 1
  obtain ⟨w, hw, he⟩ := hmem
  exact natToInt_injective he ▸ hw

/-- Lemma 5.4, M4.9, risk 5.9. The two representatives are compared
at the same indices as the embedding. -/
theorem safe_source_increment (Q : AddSubmonoid (NVec d))
    {m n : ℕ} (hmn : m < n) {p u v : NVec d} (hp : p ∈ Q)
    (hu : u ∈ Q) (huv : PLe Q u v) :
    ∃ y ∈ Q, ∃ x ∈ ({p} + (Q : Set (NVec d))),
      y = m • p + u ∧ y + x = n • p + v := by
  obtain ⟨w, hw, hv⟩ := huv
  let l := n - (m + 1)
  have hn : n = (m + 1) + l := by
    dsimp [l]
    omega
  refine ⟨m • p + u, Q.add_mem (Q.nsmul_mem hp m) hu,
    p + (l • p + w),
    ⟨p, rfl, l • p + w, Q.add_mem (Q.nsmul_mem hp l) hw, rfl⟩,
    rfl, ?_⟩
  calc
    (m • p + u) + (p + (l • p + w)) =
        ((m + 1) + l) • p + (u + w) := by
          simp only [add_nsmul, one_nsmul]
          ac_rfl
    _ = n • p + v := by rw [← hn, hv]

private theorem safe_pump_endpoints {V : WSVAS d} {ρ σ : WRun V}
    (h : WRunEmb ρ σ) {x dt : NVec d}
    (hs : σ.src = ρ.src + x) (ht : σ.tgt = ρ.tgt + dt)
    (k : ℕ) (hk : 0 < k) :
    ∃ τ : WRun V, τ.src = ρ.src + k • x ∧ τ.tgt = ρ.tgt + k • dt := by
  obtain ⟨τ, _, he⟩ := wrun_pump h k hk
  have hdiff : σ.dirZ - ρ.dirZ = (natToInt x, natToInt dt) := by
    apply Prod.ext
    · change natToInt σ.src - natToInt ρ.src = natToInt x
      rw [hs, map_add] <;> abel
    · change natToInt σ.tgt - natToInt ρ.tgt = natToInt dt
      rw [ht, map_add] <;> abel
  rw [hdiff] at he
  refine ⟨τ, ?_, ?_⟩
  · apply natToInt_injective
    rw [map_add, map_nsmul]
    exact congrArg Prod.fst he
  · apply natToInt_injective
    rw [map_add, map_nsmul]
    exact congrArg Prod.snd he

/-- Lemma 5.4, M4.9. Safe linearization for paths in any WSVAS. -/
theorem wsvas_safe_linearization (V : WSVAS d) (a : NVec d)
    (P : AddSubmonoid (NVec d)) (hP : AsymptoticallyDefinable (P.map natToInt))
    (T : Set (NVec d)) (hT : IsSemilinearSet T)
    (hs : WReach V ({a} + (P : Set (NVec d))) ⊆ T) :
    ∃ p ∈ P, WReach V ({a + p} + (closedLinNat P : Set (NVec d))) ⊆ T := by
  classical
  let Q := closedLinNat P
  have hQ : Q.FG := (closedLinNat_transport P hP).2
  obtain ⟨p, hp, hshift⟩ := safe_positive_multiplier P
  have hpZ : natToInt p ∈ P.map natToInt := ⟨p, hp, rfl⟩
  have hpQ : p ∈ Q := closedLin_extensive (P.map natToInt) hpZ
  by_contra hnone
  have hfail (n : ℕ) :
      ∃ u ∈ Q, ∃ ρ : WRun V, ρ.src = a + n • p + u ∧ ρ.tgt ∉ T := by
    by_contra hmissing
    apply hnone
    refine ⟨n • p, P.nsmul_mem hp n, ?_⟩
    intro t ht
    obtain ⟨s, hs', ⟨path⟩⟩ := ht
    obtain ⟨b, hb, u, hu, hsum⟩ := hs'
    have hb' : b = a + n • p := hb
    subst b
    by_contra hout
    exact hmissing ⟨u, hu, ⟨s, t, path⟩, hsum.symm, hout⟩
  choose u hu r hsrc hbad using hfail
  obtain ⟨m, n, hmn, hemb, dq, hdq, hqeq, dt, htgt, hline⟩ :=
    safe_bad_pair V T hT Q hQ r u hu hbad
  have huv : PLe Q (u m) (u n) := ⟨dq, hdq, hqeq⟩
  obtain ⟨y, hyQ, x, hx, hy, hyx⟩ :=
    safe_source_increment Q hmn hpQ (hu m) huv
  have hsm : (r m).src = a + y := by
    rw [hsrc m, hy, add_assoc]
  have hsn : (r n).src = (r m).src + x := by
    calc
      (r n).src = a + (n • p + u n) := by rw [hsrc n, add_assoc]
      _ = a + (y + x) := congrArg (fun v => a + v) hyx.symm
      _ = (r m).src + x := by rw [hsm, add_assoc]
  obtain ⟨k, hk, hperiod⟩ := hshift y hyQ x hx
  obtain ⟨τ, hτs, hτt⟩ := safe_pump_endpoints hemb hsn htgt k hk
  have hstart : τ.src ∈ ({a} + (P : Set (NVec d))) := by
    refine ⟨a, rfl, y + k • x, hperiod, ?_⟩
    rw [hτs, hsm, add_assoc]
  apply hline k
  rw [← hτt]
  exact hs ⟨τ.src, hstart, ⟨τ.path⟩⟩

structure LinearCover (A : Set (NVec d)) where
  count : ℕ
  base : Fin count → NVec d
  periods : Fin count → AddSubmonoid (NVec d)
  fg : ∀ i, (periods i).FG
  covers : A = ⋃ i, ({base i} + (periods i : Set (NVec d)))

/-- Lemma 5.6, M4.9. Choose component tags even when components overlap. -/
theorem exists_linearCover {A : Set (NVec d)} (hA : IsSemilinearSet A) :
    Nonempty (LinearCover A) := by
  classical
  obtain ⟨S, hfin, hlin, hAeq⟩ := hA
  letI : Fintype S := hfin.fintype
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  have component (s : S) :
      ∃ (a : NVec d) (P : AddSubmonoid (NVec d)),
        P.FG ∧ s.val = {a} + (P : Set (NVec d)) := by
    obtain ⟨a, P, hP, hs⟩ :=
      isLinearSet_iff_exists_fg_eq_vadd.mp (hlin s.val s.property)
    refine ⟨a, P, hP, ?_⟩
    rw [hs, Set.singleton_add]
    ext x
    simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add, SetLike.mem_coe]
  choose a P hfg hcomponent using component
  refine ⟨⟨Fintype.card S, fun i => a (e.symm i),
    fun i => P (e.symm i), fun i => hfg (e.symm i), ?_⟩⟩
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp (hAeq.le hx)
    let t : S := ⟨s, hs⟩
    apply Set.mem_iUnion_of_mem (e t)
    simpa only [e.symm_apply_apply] using (hcomponent t).le hxs
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact hAeq.ge (Set.mem_sUnion.mpr
      ⟨(e.symm i).val, (e.symm i).property, (hcomponent (e.symm i)).ge hi⟩)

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

private theorem side_wqo_of_finite_family
    {K X : Type*} [Finite K] {R : X → X → Prop}
    (F : K → Type*) (put : (k : K) → F k → X)
    (cover : ∀ x, ∃ k, ∃ a : F k, put k a = x)
    (hw : ∀ k, WellQuasiOrdered (fun a b : F k => R (put k a) (put k b))) :
    WellQuasiOrdered R := by
  classical
  intro f
  choose tag a ha using fun n : ℕ => cover (f n)
  have heq : WellQuasiOrdered (@Eq K) := Finite.wellQuasiOrdered _
  obtain ⟨g, hg⟩ := heq.exists_monotone_subseq tag
  have rep (n : ℕ) : ∃ u : F (tag (g 0)), put (tag (g 0)) u = f (g n) := by
    rw [hg 0 n (Nat.zero_le n)]
    exact ⟨a (g n), ha (g n)⟩
  choose u hu using rep
  obtain ⟨m, n, hmn, h⟩ := hw (tag (g 0)) u
  exact ⟨g m, g n, g.strictMono hmn, by simpa only [hu] using h⟩

private theorem sideLE_from_run
    {b : Bvas d} {L : LinearCover A} {r : IRun b} {u : SideWitness b L}
    (h : sideLE b L (.inl r) u) :
    ∃ s : IRun b, u = .inl s ∧ IRunEmb r s := by
  rcases h with ⟨a, s, he, hu, has⟩ | ⟨i, p, q, he, _, _⟩
  · cases Sum.inl.inj he
    exact ⟨s, hu, has⟩
  · cases he

private theorem sideLE_from_period
    {b : Bvas d} {L : LinearCover A}
    {s : Σ i : Fin L.count, ↥(L.periods i)} {u : SideWitness b L}
    (h : sideLE b L (.inr s) u) :
    ∃ q : L.periods s.1,
      u = .inr ⟨s.1, q⟩ ∧ PLe (L.periods s.1) s.2.val q.val := by
  rcases h with ⟨r, t, he, _, _⟩ | ⟨i, p, q, he, hu, hpq⟩
  · cases he
  · have hs : s = ⟨i, p⟩ := Sum.inr.inj he
    subst s
    exact ⟨q, hu, hpq⟩

/-- Lemma 5.6, M4.9, risk 5.10. The tagged witnesses cover exactly the
side configurations, with a monotone diamond map on each component. -/
theorem sideWitness_spec (b : Bvas d) (L : LinearCover A) :
    Set.range (sideTarget b L) = A ∪ ReachSet b ∧
    Reflexive (sideLE b L) ∧ Transitive (sideLE b L) ∧
    WellQuasiOrdered (sideLE b L) ∧
    (∀ u v, sideLE b L u v → sideTarget b L u ≤ sideTarget b L v) ∧
    Diamond (sideLE b L) (sideTarget b L) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Set.ext
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      rcases u with r | ⟨i, p⟩
      · exact Or.inr (mem_reachSet_iff_irun.mpr ⟨r, rfl⟩)
      · apply Or.inl
        apply L.covers.ge
        exact Set.mem_iUnion_of_mem i ⟨L.base i, rfl, p.val, p.property, rfl⟩
    · rintro (hx | hx)
      · obtain ⟨i, c, hc, p, hp, he⟩ := Set.mem_iUnion.mp (L.covers.le hx)
        change c = L.base i at hc
        subst c
        exact ⟨.inr ⟨i, ⟨p, hp⟩⟩, he⟩
      · obtain ⟨r, hr⟩ := mem_reachSet_iff_irun.mp hx
        exact ⟨.inl r, hr⟩
  · rintro (r | ⟨i, p⟩)
    · exact Or.inl ⟨r, r, rfl, rfl, irunEmb_refl r⟩
    · exact Or.inr ⟨i, p, p, rfl, rfl, PLe.refl _ _⟩
  · intro u v w huv hvw
    rcases huv with ⟨r, s, rfl, rfl, hrs⟩ | ⟨i, p, q, rfl, rfl, hpq⟩
    · obtain ⟨t, rfl, hst⟩ := sideLE_from_run hvw
      exact Or.inl ⟨r, t, rfl, rfl, irunEmb_trans hrs hst⟩
    · obtain ⟨t, rfl, hqt⟩ := sideLE_from_period hvw
      exact Or.inr ⟨i, p, t, rfl, rfl, PLe.trans hpq hqt⟩
  · let F : Option (Fin L.count) → Type
      | none => IRun b
      | some i => ↥(L.periods i)
    let put : (k : Option (Fin L.count)) → F k → SideWitness b L
      | none, r => .inl r
      | some i, p => .inr ⟨i, p⟩
    refine side_wqo_of_finite_family (R := sideLE b L) F put ?_ ?_
    · rintro (r | ⟨i, p⟩)
      · exact ⟨none, r, rfl⟩
      · exact ⟨some i, p, rfl⟩
    · intro k
      cases k with
      | none =>
          intro f
          obtain ⟨m, n, hmn, h⟩ := irunEmb_wqo (b := b) f
          exact ⟨m, n, hmn, Or.inl ⟨f m, f n, rfl, rfl, h⟩⟩
      | some i =>
          intro f
          obtain ⟨m, n, hmn, h⟩ := periodic_wqo_of_fg (L.periods i) (L.fg i) f
          exact ⟨m, n, hmn, Or.inr ⟨i, f m, f n, rfl, rfl, h⟩⟩
  · intro u v huv
    rcases huv with ⟨r, s, rfl, rfl, hrs⟩ | ⟨i, p, q, rfl, rfl, hpq⟩
    · exact RunEmb.tgt_le (ρ := r.val) (σ := s.val) hrs
    · simp only [sideTarget]
      exact add_le_add (le_refl (L.base i)) (PLe.nat_le hpq)
  · intro x u v hxu hxv
    rcases hxu with ⟨r, s, rfl, rfl, hrs⟩ | ⟨i, p, q, rfl, rfl, hpq⟩
    · obtain ⟨t, rfl, hrt⟩ := sideLE_from_run hxv
      obtain ⟨w, hsw, htw, hbal, _⟩ := irun_amalgamation hrs hrt
      refine ⟨.inl w, Or.inl ⟨s, w, rfl, rfl, hsw⟩,
        Or.inl ⟨t, w, rfl, rfl, htw⟩, ?_⟩
      apply toZ_injective
      simpa only [sideTarget, IRun.tgt, toZ_add] using hbal
    · obtain ⟨t, rfl, hpt⟩ := sideLE_from_period hxv
      obtain ⟨a, ha, hq⟩ := hpq
      obtain ⟨c, hc, ht⟩ := hpt
      dsimp only at ht
      let w : L.periods i := ⟨q.val + c, (L.periods i).add_mem q.property hc⟩
      refine ⟨.inr ⟨i, w⟩,
        Or.inr ⟨i, q, w, rfl, rfl, c, hc, rfl⟩,
        Or.inr ⟨i, t, w, rfl, rfl, a, ha, ?_⟩, ?_⟩
      · change q.val + c = t.val + a
        rw [hq, ht] <;> ac_rfl
      · change (L.base i + p.val) + (L.base i + (q.val + c)) =
            (L.base i + q.val) + (L.base i + t.val)
        rw [ht] <;> ac_rfl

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
  classical
  obtain ⟨_, hrefl, htrans, hwqo, hmono, hdiamond⟩ := sideWitness_spec b L
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (r | ⟨r, u⟩)
    · exact rfl
    · exact ⟨rfl, hrefl u⟩
  · rintro (r | ⟨r, u⟩) (s | ⟨s, v⟩) (t | ⟨t, w⟩) hrs hst <;>
      simp only [sideTransitionLE] at hrs hst ⊢
    · exact hrs.trans hst
    · exact ⟨hrs.1.trans hst.1, htrans hrs.2 hst.2⟩
  · let F : UnaryRule b ⊕ BinaryRule b → Type
      | .inl _ => Unit
      | .inr _ => SideWitness b L
    let put : (k : UnaryRule b ⊕ BinaryRule b) → F k → SideTransition b L
      | .inl r, _ => .inl r
      | .inr r, u => .inr (r, u)
    refine side_wqo_of_finite_family (R := sideTransitionLE b L) F put ?_ ?_
    · rintro (r | ⟨r, u⟩)
      · exact ⟨.inl r, (), rfl⟩
      · exact ⟨.inr r, u, rfl⟩
    · intro k
      cases k with
      | inl r =>
          intro f
          exact ⟨0, 1, Nat.zero_lt_one, rfl⟩
      | inr r =>
          intro f
          obtain ⟨m, n, hmn, h⟩ := hwqo f
          exact ⟨m, n, hmn, rfl, h⟩
  · rintro (r | ⟨r, u⟩) (s | ⟨s, v⟩) h <;>
      simp only [sideTransitionLE] at h
    · subst s
      exact le_rfl
    · obtain ⟨hrs, huv⟩ := h
      subst s
      change r.val + toZ (sideTarget b L u) ≤ r.val + toZ (sideTarget b L v)
      refine add_le_add (le_refl r.val) ?_
      intro j
      have hj : sideTarget b L u j ≤ sideTarget b L v j := hmono u v huv j
      change (↑(sideTarget b L u j) : ℤ) ≤ (↑(sideTarget b L v j) : ℤ)
      exact_mod_cast hj
  · rintro (r | ⟨r, x⟩) (s | ⟨s, u⟩) (t | ⟨t, v⟩) hrs hrt <;>
      simp only [sideTransitionLE] at hrs hrt
    · subst s
      subst t
      exact ⟨.inl r, rfl, rfl, rfl⟩
    · obtain ⟨hrs', hxu⟩ := hrs
      obtain ⟨hrt', hxv⟩ := hrt
      subst s
      subst t
      obtain ⟨w, huw, hvw, hbal⟩ := hdiamond x u v hxu hxv
      refine ⟨.inr (r, w), ⟨rfl, huw⟩, ⟨rfl, hvw⟩, ?_⟩
      have hz := congrArg (fun z : NVec d => toZ z) hbal
      simp only [toZ_add] at hz
      simp only [sideAction]
      calc
        _ = (r.val + r.val) +
            (toZ (sideTarget b L x) + toZ (sideTarget b L w)) := by ac_rfl
        _ = _ := by rw [hz] <;> ac_rfl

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
  obtain ⟨L⟩ := exists_linearCover hA
  have hrange := (sideWitness_spec b L).1
  refine ⟨sideWSVAS b L, ?_⟩
  intro x y
  change BVSideStep b (A ∪ ReachSet b) x y ↔
    ∃ t : SideTransition b L, toZ y = toZ x + sideAction b L t
  constructor
  · rintro (⟨r, hr, he⟩ | ⟨r, hr, z, hz, he⟩)
    · exact ⟨.inl ⟨r, hr⟩, he⟩
    · obtain ⟨s, hs⟩ := hrange.ge hz
      refine ⟨.inr (⟨r, hr⟩, s), ?_⟩
      change toZ y = toZ x + (r + toZ (sideTarget b L s))
      rw [hs]
      exact he.trans (by ac_rfl)
  · rintro ⟨(r | ⟨r, s⟩), he⟩
    · exact Or.inl ⟨r.val, r.property, he⟩
    · refine Or.inr ⟨r.val, r.property, sideTarget b L s,
        hrange.le ⟨s, rfl⟩, ?_⟩
      change toZ y = toZ x + (r.val + toZ (sideTarget b L s)) at he
      exact he.trans (by ac_rfl)

private theorem safeLin_reachOne_step {b : Bvas d} {X I : Set (NVec d)}
    {x y : NVec d} (hx : x ∈ ReachOne b X I) (hxy : BVSideStep b I x y) :
    y ∈ ReachOne b X I := by
  obtain ⟨ρ, hρ⟩ := hx
  rcases hxy with ⟨r, hr, hw⟩ | ⟨r, hr, z, hz, hw⟩
  · exact ⟨.unary r hr ρ hw, hρ⟩
  · exact ⟨.binary r hr ρ (.leaf z) hw,
      (oneSource_append X I ρ.src [z]).2
        (Or.inl ⟨hρ, (leavesIn_singleton I z).2 hz⟩)⟩

/-- Lemma 5.5, M4.9. Closed side leaves allow steps on the designated
branch to describe the complete one-source language. -/
theorem reachOne_eq_wReach (b : Bvas d) (V : WSVAS d) (I X : Set (NVec d))
    (hI : ReachAll b I ⊆ I) (h : ∀ x y, BVSideStep b I x y ↔ WStep V x y) :
    ReachOne b X I = WReach V X := by
  have extendPath {a x y : NVec d} (hp : Nonempty (WPath V a x))
      (hs : BVSideStep b I x y) : Nonempty (WPath V a y) := by
    obtain ⟨p⟩ := hp
    obtain ⟨t, ht⟩ := (h x y).1 hs
    exact ⟨p.append (.cons t ht (.nil y))⟩

  have fromContext {x y : NVec d} (C : Context b x y) :
      C.SideIn I → Nonempty (WPath V x y) := by
    induction C with
    | hole =>
        intro _
        exact ⟨.nil _⟩
    | unary r hr C hw ih =>
        intro hC
        exact extendPath (ih hC) (Or.inl ⟨r, hr, hw⟩)
    | left r hr C σ hw ih =>
        rintro ⟨hC, hσ⟩
        exact extendPath (ih hC) (Or.inr ⟨r, hr, _, hI ⟨σ, hσ⟩, hw⟩)
    | right r hr σ C hw ih =>
        rintro ⟨hσ, hC⟩
        refine extendPath (ih hC) (Or.inr ⟨r, hr, _, hI ⟨σ, hσ⟩, ?_⟩)
        simpa only [add_comm] using hw

  have followPath {x y : NVec d} (p : WPath V x y) :
      x ∈ ReachOne b X I → y ∈ ReachOne b X I := by
    induction p with
    | nil _ => exact fun hx => hx
    | cons t ht tail ih =>
        intro hx
        exact ih (safeLin_reachOne_step hx ((h _ _).2 ⟨t, ht⟩))

  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨x, hx, C, hC⟩ := reachOne_iff_context.1 hy
    exact ⟨x, hx, fromContext C hC⟩
  · rintro y ⟨x, hx, ⟨p⟩⟩
    exact followPath p (subset_reachOne b X I hx)

/-- Lemma 5.7, M4.9, risk 5.10. Run induction includes a designated
leaf as its base case. Periods transferred between binary children are natural. -/
theorem reachOne_eq_reachMany (b : Bvas d) (P : AddSubmonoid (NVec d))
    (X I : Set (NVec d)) (hI : ReachAll b I ⊆ I) (hX : Cylindric P X)
    (hbound : ReachOne b X I ⊆ I + (P : Set (NVec d))) :
    ReachOne b X I = ReachMany b X I := by
  have sideBound {v : NVec d} (ρ : Derivation b v)
      (hall : LeavesIn (X ∪ I) ρ.src)
      (ih : LeavesHit X ρ.src → v ∈ ReachOne b X I) :
      v ∈ I + (P : Set (NVec d)) := by
    by_cases hh : LeavesHit X ρ.src
    · exact hbound (ih hh)
    · exact ⟨v, hI ⟨ρ, hall.resolve_left hh⟩, 0, P.zero_mem, add_zero v⟩

  have combine {u v w : NVec d} {r : ZVec d} (hr : r ∈ b.binaryRules)
      (hu : u ∈ ReachOne b X I) (hv : v ∈ I + (P : Set (NVec d)))
      (hw : toZ w = toZ u + toZ v + r) : w ∈ ReachOne b X I := by
    obtain ⟨i, hi, p, hp, rfl⟩ := hv
    obtain ⟨x, hx, C, hC⟩ := reachOne_iff_context.1 hu
    have hxp : x + p ∈ X := hX ⟨x, hx, p, hp, rfl⟩
    have hup : u + p ∈ ReachOne b X I :=
      reachOne_iff_context.2
        ⟨x + p, hxp, C.raise p, (C.sideIn_raise p I).2 hC⟩
    refine safeLin_reachOne_step hup (Or.inr ⟨r, hr, i, hi, ?_⟩)
    simpa only [toZ_add, add_assoc, add_left_comm, add_comm] using hw

  have collapse {y : NVec d} (ρ : Derivation b y) :
      LeavesIn (X ∪ I) ρ.src → LeavesHit X ρ.src → y ∈ ReachOne b X I := by
    induction ρ with
    | leaf c =>
        intro _ hh
        exact subset_reachOne b X I ((leavesHit_singleton X c).1 hh)
    | unary r hr ρ hw ih =>
        intro hall hh
        exact safeLin_reachOne_step (ih hall hh) (Or.inl ⟨r, hr, hw⟩)
    | binary r hr ρ₁ ρ₂ hw ih₁ ih₂ =>
        intro hall hh
        obtain ⟨hall₁, hall₂⟩ := (leavesIn_append (X ∪ I) ρ₁.src ρ₂.src).1 hall
        rcases (leavesHit_append X ρ₁.src ρ₂.src).1 hh with hh₁ | hh₂
        · exact combine hr (ih₁ hall₁ hh₁) (sideBound ρ₂ hall₂ (ih₂ hall₂)) hw
        · refine combine hr (ih₂ hall₂ hh₂) (sideBound ρ₁ hall₁ (ih₁ hall₁)) ?_
          simpa only [add_comm] using hw

  apply Set.Subset.antisymm
  · rw [reachMany_eq_reachOne]
    exact reachOne_mono (fun _ hx => hx) (fun _ hi => Or.inr hi)
  · rintro y ⟨ρ, hall, hh⟩
    exact collapse ρ hall hh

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
  have hclosed : ReachAll b (A ∪ ReachSet b) ⊆ A ∪ ReachSet b :=
    reachAll_subset_of_inductive hI
  obtain ⟨V, hV⟩ := exists_wsvas_simulation b hA
  have hsim (S : Set (NVec d)) :
      ReachOne b S (A ∪ ReachSet b) = WReach V S :=
    reachOne_eq_wReach b V (A ∪ ReachSet b) S hclosed hV
  rw [hsim] at hs
  obtain ⟨p, hp, hshift⟩ := wsvas_safe_linearization V a P hP T hT hs

  let Q := closedLinNat P
  let X : Set (NVec d) := {a + p} + (Q : Set (NVec d))
  have hone : ReachOne b X (A ∪ ReachSet b) ⊆ T := by
    rw [hsim]
    exact hshift
  have hcyl : Cylindric Q X := by
    rintro y ⟨u, hu, q, hq, rfl⟩
    obtain ⟨c, hc, s, hs', rfl⟩ := hu
    exact ⟨c, hc, s + q, Q.add_mem hs' hq, (add_assoc c s q).symm⟩
  have hbound : ReachOne b X (A ∪ ReachSet b) ⊆
      (A ∪ ReachSet b) + (Q : Set (NVec d)) := fun _ hy => hb (hone hy)
  refine ⟨p, hp, ?_⟩
  change ReachMany b X (A ∪ ReachSet b) ⊆ T
  rw [← reachOne_eq_reachMany b Q X (A ∪ ReachSet b) hclosed hcyl hbound]
  exact hone

end BvasReach.M4
