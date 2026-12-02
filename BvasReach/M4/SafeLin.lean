import BvasReach.M4.Asymptotic
import BvasReach.M4.Amalgamation
import BvasReach.M4.WSVAS

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ}

def closedLinNat (P : AddSubmonoid (NVec d)) : AddSubmonoid (NVec d) :=
  (closedLin (P.map natToInt)).comap natToInt

namespace SafeLinAux

private theorem charts {S : Set (NVec d)} (hS : IsSemilinearSet S) :
    ∃ (I : Type) (_ : Finite I) (a : I → NVec d) (k : I → ℕ)
      (D : ∀ i, NVec (k i) →+ NVec d),
      ∀ x, x ∈ S ↔ ∃ i u, a i + D i u = x := by
  classical
  obtain ⟨F, hF, rfl⟩ := isSemilinearSet_iff.mp hS
  -- CHECK: isLinearSet_iff_exists_fin_addMonoidHom
  choose a k D he using fun i : ↥F =>
    isLinearSet_iff_exists_fin_addMonoidHom.mp (hF i.1 i.2)
  refine ⟨↥F, inferInstance, a, k, D, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨s, hs, h⟩ := Set.mem_sUnion.mp hx
    let i : ↥F := ⟨s, hs⟩
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (he i).le h
    exact ⟨i, u, hu⟩
  · rintro ⟨i, u, rfl⟩
    exact Set.mem_sUnion.mpr ⟨i.1, i.2, (he i).ge ⟨_, ⟨u, rfl⟩, rfl⟩⟩

private theorem oneFiber {I X : Type} [Finite I] {F : I → Type}
    {s : ℕ → X} {R : (i : I) → F i → X → Prop}
    (h : ∀ n, ∃ i u, R i u (s n)) :
    ∃ (g : ℕ ↪o ℕ) (i : I) (u : ℕ → F i), ∀ n, R i (u n) (s (g n)) := by
  classical
  choose i u hu using h
  obtain ⟨g, hg⟩ := (Finite.wellQuasiOrdered (@Eq I)).exists_monotone_subseq i
  have rep (n : ℕ) : ∃ v, R (i (g 0)) v (s (g n)) := by
    rw [hg 0 n (Nat.zero_le n)]
    exact ⟨u _, hu _⟩
  choose v hv using rep
  exact ⟨g, i (g 0), v, hv⟩

private def fromBase (V : WSVAS d) (a : NVec d) (P : AddSubmonoid (NVec d)) :
    Set (NVec d) := {y | ∃ q ∈ P, Nonempty (WPath V (a + q) y)}

-- Work with coefficients in the integer linearization. We only need a natural
-- representative for the final pumped period, which already belongs to P.map.
open AddSubmonoid in
private theorem safePaths (V : WSVAS d) (a : NVec d)
    (P : AddSubmonoid (NVec d)) (hP : AsymptoticallyDefinable (P.map natToInt))
    (T : Set (NVec d)) (hT : IsSemilinearSet T) (hs : fromBase V a P ⊆ T) :
    ∃ p ∈ P, fromBase V (a + p) (closedLinNat P) ⊆ T := by
  classical
  let C := closedLin (P.map natToInt)
  have hC : C.FG := closedLin_fg hP
  -- CHECK: fg_iff_exists_fin_addMonoidHom (with AddSubmonoid open)
  obtain ⟨l, f, hf⟩ := fg_iff_exists_fin_addMonoidHom.mp hC
  have inside (u : NVec l) : f u ∈ C := by
    rw [← hf]
    exact ⟨u, rfl⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, center⟩ := exists_center_translate (P.map natToInt)
  let z := natToInt p
  have hz : z ∈ C := closedLin_extensive (P.map natToInt) ⟨p, hp, rfl⟩
  by_contra hnone
  have bad (n : ℕ) : ∃ (u : NVec l) (r : WRun V),
      natToInt r.src = natToInt a + (n • z + f u) ∧ r.tgt ∉ T := by
    by_contra hn
    apply hnone
    refine ⟨n • p, P.nsmul_mem hp n, ?_⟩
    rintro y ⟨q, hq, ⟨path⟩⟩
    have hq' : natToInt q ∈ AddMonoidHom.mrange f := by rw [hf]; exact hq
    obtain ⟨u, hu⟩ := hq'
    by_contra hout
    refine hn ⟨u, ⟨_, _, path⟩, ?_, hout⟩
    change natToInt ((a + n • p) + q) = _
    simp only [map_add, map_nsmul, hu, z, add_assoc]
  choose u r src hout using bad
  obtain ⟨I, hI, b, k, D, desc⟩ := charts hT.compl
  letI : Finite I := hI
  obtain ⟨g, i, w, hw⟩ := oneFiber (s := fun n => (r n).tgt)
    (R := fun i (v : NVec (k i)) t => b i + D i v = t)
    (fun n => (desc _).mp (hout n))
  let seq (j : ℕ) : WRun V × NVec l × NVec (k i) := (r (g j), u (g j), w j)
  obtain ⟨m, n, hmn, emb, hle⟩ :=
    ((wrunEmb_wqo (V := V)).prod wellQuasiOrdered_le) seq
  change WRunEmb (r (g m)) (r (g n)) at emb
  obtain ⟨du, hdu⟩ := le_iff_exists_add.mp (show u (g m) ≤ u (g n) from hle.1)
  obtain ⟨dw, hdw⟩ := le_iff_exists_add.mp (show w m ≤ w n from hle.2)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, g n = (g m + 1) + t :=
    ⟨g n - (g m + 1), by have := g.strictMono hmn; omega⟩
  let y := g m • z + f (u (g m))
  let v := t • z + f du
  have hy : y ∈ C := C.add_mem (C.nsmul_mem hz _) (inside _)
  have hv : v ∈ C := C.add_mem (C.nsmul_mem hz _) (inside _)
  have diff : natToInt (r (g n)).src - natToInt (r (g m)).src = z + v := by
    rw [src (g n), src (g m), hdu, map_add, ht]
    simp only [v, add_nsmul, one_nsmul] <;> abel
  have dt : (r (g n)).tgt = (r (g m)).tgt + D i dw := by
    rw [← hw n, ← hw m, hdw, map_add, add_assoc]
  obtain ⟨j, hj⟩ := center y ((mem_closedLin _ _).mp hy).1 (z + v)
    ⟨z, rfl, v, hv, rfl⟩
  obtain ⟨q, hq, eqn⟩ := hj 1
  obtain ⟨τ, _, pump⟩ := wrun_pump emb (j + 1) (by omega)
  have start : τ.src = a + q := by
    have e := congrArg Prod.fst pump
    change natToInt τ.src = natToInt (r (g m)).src +
      (j + 1) • (natToInt (r (g n)).src - natToInt (r (g m)).src) at e
    apply natToInt_injective
    rw [diff, src] at e
    simpa only [map_add, eqn, y, add_assoc] using e
  have finish : τ.tgt = (r (g m)).tgt + (j + 1) • D i dw := by
    have e := congrArg Prod.snd pump
    change natToInt τ.tgt = natToInt (r (g m)).tgt +
      (j + 1) • (natToInt (r (g n)).tgt - natToInt (r (g m)).tgt) at e
    apply natToInt_injective
    simpa only [dt, map_add, add_sub_cancel_left, map_nsmul] using e
  have badEnd : τ.tgt ∈ Tᶜ := (desc _).2 ⟨i, w m + (j + 1) • dw, by
    rw [map_add, map_nsmul, ← add_assoc, hw m, finish]⟩
  exact badEnd (hs ⟨q, hq, by rw [← start]; exact ⟨τ.path⟩⟩)

-- A finite disjoint union of alphabets, with a constant action offset per fiber.
private inductive FiberLE {I : Type} (F : I → WSVAS d) :
    (Σ i, (F i).Transition) → (Σ i, (F i).Transition) → Prop where
  | lift {i : I} {x y : (F i).Transition} : (F i).le x y → FiberLE F ⟨i,x⟩ ⟨i,y⟩

private def bundle {I : Type} [Finite I] (F : I → WSVAS d) (c : I → ZVec d) :
    WSVAS d where
  Transition := Σ i, (F i).Transition
  le := FiberLE F
  refl := fun ⟨i,x⟩ => .lift ((F i).refl x)
  trans := by
    intro x y z h k
    cases h with | lift h =>
      cases k with | lift k => exact .lift ((F _).trans h k)
  wqo := by
    intro s
    obtain ⟨g, i, t, ht⟩ := oneFiber (s := s)
      (R := fun i u z => (⟨i,u⟩ : Σ j, (F j).Transition) = z)
      (fun n => ⟨(s n).1, (s n).2, rfl⟩)
    obtain ⟨m, n, hmn, h⟩ := (F i).wqo t
    exact ⟨g m, g n, g.strictMono hmn, by rw [← ht m, ← ht n]; exact .lift h⟩
  action s := (F s.1).action s.2 + c s.1
  action_mono := by
    rintro _ _ ⟨h⟩
    exact add_le_add ((F _).action_mono h) le_rfl
  action_diamond := by
    intro x u v h k
    cases h with | @lift i x u h =>
      cases k with | lift k =>
        obtain ⟨w, hu, hv, e⟩ := (F i).action_diamond _ _ _ h k
        refine ⟨⟨i,w⟩, .lift hu, .lift hv, ?_⟩
        dsimp only
        rw [add_add_add_comm _ (c i) _ (c i), e] <;> ac_rfl

private def linearAlphabet {k : ℕ} (a : NVec d) (f : NVec k →+ NVec d) : WSVAS d where
  Transition := NVec k
  le := (· ≤ ·)
  refl := fun _ => le_rfl
  trans := fun _ _ _ h k => le_trans h k
  wqo := wellQuasiOrdered_le
  action u := natToInt (a + f u)
  action_mono := by
    intro x y h
    obtain ⟨v, rfl⟩ := le_iff_exists_add.mp h
    simp only [map_add]
    exact add_le_add le_rfl (le_add_of_nonneg_right (fun i => Int.natCast_nonneg _))
  action_diamond := by
    intro x u v hu hv
    obtain ⟨p, rfl⟩ := le_iff_exists_add.mp hu
    obtain ⟨q, rfl⟩ := le_iff_exists_add.mp hv
    refine ⟨x + p + q, le_self_add, le_iff_exists_add.mpr ⟨p, by ac_rfl⟩, ?_⟩
    simp only [map_add] <;> ac_rfl

private def runAlphabet (b : Bvas d) : WSVAS d where
  Transition := IRun b
  le := IRunEmb
  refl := irunEmb_refl
  trans := fun _ _ _ h k => irunEmb_trans h k
  wqo := irunEmb_wqo
  action r := toZ r.tgt
  action_mono := by
    intro x y h i
    have hi : x.tgt i ≤ y.tgt i := RunEmb.tgt_le (ρ := x.val) (σ := y.val) h i
    change (x.tgt i : ℤ) ≤ (y.tgt i : ℤ)
    exact_mod_cast hi
  action_diamond := by
    intro x u v h k
    obtain ⟨w, hu, hv, e, _⟩ := irun_amalgamation h k
    exact ⟨w, hu, hv, e⟩

private def simAlphabet (b : Bvas d) {I : Type} (a : I → NVec d) (k : I → ℕ)
    (D : ∀ i, NVec (k i) →+ NVec d) : UnaryRule b ⊕ BinaryRule b ⊕ (BinaryRule b × I) → WSVAS d
  | .inl _ => linearAlphabet 0 (0 : NVec 0 →+ NVec d)
  | .inr (.inl _) => runAlphabet b
  | .inr (.inr (_, i)) => linearAlphabet (a i) (D i)

private def simOffset (b : Bvas d) {I : Type} :
    UnaryRule b ⊕ BinaryRule b ⊕ (BinaryRule b × I) → ZVec d
  | .inl r => r.val
  | .inr (.inl r) => r.val
  | .inr (.inr (r, _)) => r.val

private def sideMove (b : Bvas d) (I : Set (NVec d)) (x y : NVec d) : Prop :=
  (∃ r ∈ b.unaryRules, toZ y = toZ x + r) ∨
    ∃ r ∈ b.binaryRules, ∃ z ∈ I, toZ y = toZ x + (toZ z + r)

private def Simulates (V : WSVAS d) (b : Bvas d) (I : Set (NVec d)) : Prop :=
  ∀ x y, sideMove b I x y ↔ ∃ t, toZ y = toZ x + V.action t

private theorem simulation (b : Bvas d) {A : Set (NVec d)} (hA : IsSemilinearSet A) :
    ∃ V, Simulates V b (A ∪ ReachSet b) := by
  obtain ⟨I, hI, a, k, D, desc⟩ := charts hA
  letI : Finite I := hI
  refine ⟨bundle (simAlphabet b a k D) (simOffset b), fun x y => ⟨?_, ?_⟩⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, z, hz, h⟩)
    · refine ⟨⟨.inl ⟨r,hr⟩, (0 : NVec 0)⟩, ?_⟩
      change toZ y = toZ x + (natToInt (0 + 0 : NVec d) + r)
      simpa using h
    · rcases hz with hz | hz
      · obtain ⟨i, u, rfl⟩ := (desc z).1 hz
        exact ⟨⟨.inr (.inr (⟨r,hr⟩, i)), u⟩, h⟩
      · obtain ⟨s, rfl⟩ := mem_reachSet_iff_irun.mp hz
        exact ⟨⟨.inr (.inl ⟨r,hr⟩), s⟩, h⟩
  · rintro ⟨⟨j,s⟩, h⟩
    rcases j with r | (r | ⟨r,i⟩)
    · change toZ y = toZ x + (natToInt (0 + 0 : NVec d) + r.val) at h
      exact Or.inl ⟨_, r.property, by simpa using h⟩
    · exact Or.inr ⟨_, r.property, _, Or.inr (mem_reachSet_iff_irun.mpr ⟨s,rfl⟩), h⟩
    · exact Or.inr ⟨_, r.property, _, Or.inl ((desc _).2 ⟨i,s,rfl⟩), h⟩

variable {b : Bvas d} {I : Set (NVec d)} {V : WSVAS d}

private theorem paths_one (sim : Simulates V b I) (a : NVec d) (P : AddSubmonoid (NVec d)) :
    fromBase V a P ⊆ ReachOne b ({a} + (P : Set (NVec d))) I := by
  let X : Set (NVec d) := {a} + (P : Set (NVec d))
  have follow {x y} (p : WPath V x y) : x ∈ ReachOne b X I → y ∈ ReachOne b X I := by
    induction p with
    | nil => exact id
    | cons t ht tail ih =>
      rintro ⟨ρ, hρ⟩
      apply ih
      rcases (sim _ _).2 ⟨t, ht⟩ with ⟨r, hr, h⟩ | ⟨r, hr, z, hz, h⟩
      · exact ⟨.unary r hr ρ h, hρ⟩
      · have h' : toZ _ = toZ _ + toZ z + r := by simpa only [add_assoc] using h
        exact ⟨.binary r hr ρ (.leaf z) h',
          (oneSource_append X I ρ.src [z]).2
            (Or.inl ⟨hρ, (leavesIn_singleton I z).2 hz⟩)⟩
  rintro y ⟨q, hq, ⟨p⟩⟩
  exact follow p (subset_reachOne b X I ⟨a,rfl,q,hq,rfl⟩)

private theorem many_paths (sim : Simulates V b I) (closed : ReachAll b I ⊆ I)
    (a : NVec d) (Q : AddSubmonoid (NVec d))
    (bound : fromBase V a Q ⊆ I + (Q : Set (NVec d))) :
    ReachMany b ({a} + (Q : Set (NVec d))) I ⊆ fromBase V a Q := by
  let X : Set (NVec d) := {a} + (Q : Set (NVec d))
  let U := fromBase V a Q
  have step {u v} (hu : u ∈ U) (h : sideMove b I u v) : v ∈ U := by
    obtain ⟨q, hq, ⟨p⟩⟩ := hu
    obtain ⟨t, ht⟩ := (sim _ _).1 h
    exact ⟨q, hq, ⟨p.append (.cons t ht (.nil v))⟩⟩
  have combine {u v w} {r : ZVec d} (hr : r ∈ b.binaryRules) (hu : u ∈ U)
      (hv : v ∈ I + (Q : Set (NVec d))) (h : toZ w = toZ u + toZ v + r) : w ∈ U := by
    obtain ⟨i, hi, t, ht, rfl⟩ := hv
    refine step (u := u + t) ?_ (Or.inr ⟨r, hr, i, hi, ?_⟩)
    · obtain ⟨q, hq, ⟨p⟩⟩ := hu
      exact ⟨q + t, Q.add_mem hq ht, by rw [← add_assoc]; exact ⟨p.raise t⟩⟩
    · simpa only [toZ_add, add_assoc, add_comm, add_left_comm] using h
  have side {v} (ρ : Derivation b v) (hall : LeavesIn (X ∪ I) ρ.src)
      (ih : LeavesHit X ρ.src → v ∈ U) : v ∈ I + (Q : Set (NVec d)) := by
    by_cases hit : LeavesHit X ρ.src
    · exact bound (ih hit)
    · exact ⟨v, closed ⟨ρ, hall.resolve_left hit⟩, 0, Q.zero_mem, add_zero _⟩
  have go {v} (ρ : Derivation b v) :
      LeavesIn (X ∪ I) ρ.src → LeavesHit X ρ.src → v ∈ U := by
    induction ρ with
    | leaf c =>
      intro _ hit
      obtain ⟨x, hx, q, hq, he⟩ := (leavesHit_singleton X c).1 hit
      change x = a at hx
      subst x
      have e : a + q = c := he
      exact ⟨q, hq, by rw [← e]; exact ⟨.nil _⟩⟩
    | unary r hr ρ h ih =>
      exact fun hall hit => step (ih hall hit) (Or.inl ⟨r,hr,h⟩)
    | binary r hr p q h ih jh =>
      intro hall hit
      obtain ⟨hp,hq⟩ := (leavesIn_append (X ∪ I) p.src q.src).1 hall
      rcases (leavesHit_append X p.src q.src).1 hit with left | right
      · exact combine hr (ih hp left) (side q hq (jh hq)) h
      · exact combine hr (jh hq right) (side p hp (ih hp)) (by simpa only [add_comm] using h)
  rintro v ⟨ρ, hall, hit⟩
  exact go ρ hall hit

end SafeLinAux

open SafeLinAux

variable {A : Set (NVec d)}

theorem bvas_safe_linearization (b : Bvas d) (hA : IsSemilinearSet A)
    (hI : IsInductive b (A ∪ ReachSet b)) (a : NVec d)
    (P : AddSubmonoid (NVec d)) (hP : AsymptoticallyDefinable (P.map natToInt))
    (T : Set (NVec d)) (hT : IsSemilinearSet T)
    (hs : ReachOne b ({a} + (P : Set (NVec d))) (A ∪ ReachSet b) ⊆ T)
    (hb : T ⊆ (A ∪ ReachSet b) + (closedLinNat P : Set (NVec d))) :
    ∃ p ∈ P, ReachMany b ({a + p} + (closedLinNat P : Set (NVec d)))
      (A ∪ ReachSet b) ⊆ T := by
  obtain ⟨V, sim⟩ := simulation b hA
  obtain ⟨p, hp, safe⟩ := safePaths V a P hP T hT ((paths_one sim a P).trans hs)
  exact ⟨p, hp, (many_paths sim (reachAll_subset_of_inductive hI) (a + p)
    (closedLinNat P) (safe.trans hb)).trans safe⟩

end BvasReach.M4
