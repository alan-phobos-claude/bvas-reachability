import BvasReach.M4.Geometry.Interface
import BvasReach.M4.Amalgamation

namespace BvasReach.M4

open BranchingVAS
open scoped Pointwise

variable {d : ℕ} {b : Bvas d}

private theorem splitPair {m n : ℕ} {α : Type*} (w : Fin (m + n) → α) :
    ∃ x y, w = Fin.append (m := m) (n := n) x y :=
  ⟨_, _, Fin.append_castAdd_natAdd.symm⟩

private theorem pair_eq {α : Type*} {x y u v : Fin d → α} :
    Fin.append x y = Fin.append u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa only [Fin.append_left] using congrFun h (Fin.castAdd d i),
      funext fun i => by simpa only [Fin.append_right] using congrFun h (Fin.natAdd d i)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem pair_add {α : Type*} [Add α] (x y u v : Fin d → α) :
    Fin.append x y + Fin.append u v = Fin.append (x + u) (y + v) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

private theorem pair_cast (x y : NVec d) :
    toZ (Fin.append x y) = Fin.append (toZ x) (toZ y) := by
  funext i
  change ((Fin.append x y i : ℕ) : ℤ) = _
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [Fin.append_left, Fin.append_right] <;> rfl

private abbrev tag {α : Type*} (a t : α) (v : Fin d → α) : Fin (d + 2) → α :=
  Fin.cons a (Fin.cons t v)

private theorem tag_add {α : Type*} [Add α] (a t s k : α) (u v : Fin d → α) :
    tag a t u + tag s k v = tag (a + s) (t + k) (u + v) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

private theorem tag_cast (a t : ℕ) (u : NVec d) :
    toZ (tag a t u) = tag (a : ℤ) (t : ℤ) (toZ u) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

private abbrev mcell {α : Type*} (a t : α) (x y : Fin d → α) :=
  tag a t (Fin.append x y)

private theorem parts (v : NVec (d + d + 2)) :
    ∃ (a t : ℕ) (x y : NVec d), v = mcell a t x y := by
  obtain ⟨x, y, h⟩ := splitPair (m := d) (n := d) (Fin.tail (Fin.tail v))
  exact ⟨v 0, (Fin.tail v) 0, x, y, by simp only [mcell, tag, ← h, Fin.cons_self_tail]⟩

private theorem cell_eq {α : Type*} {a t s k : α} {x y u v : Fin d → α} :
    mcell a t x y = mcell s k u v ↔ a = s ∧ t = k ∧ x = u ∧ y = v := by
  simp only [mcell, tag, Fin.cons_inj, pair_eq]

private theorem cell_cast (a t : ℕ) (x y : NVec d) :
    toZ (mcell a t x y) = mcell (a : ℤ) (t : ℤ) (toZ x) (toZ y) := by
  simp only [mcell, tag_cast, pair_cast]

private theorem cell_add {α : Type*} [Add α] (a t s k : α) (x y u v : Fin d → α) :
    mcell a t x y + mcell s k u v = mcell (a + s) (t + k) (x + u) (y + v) := by
  simp only [mcell, tag_add, pair_add]

private theorem castZero : toZ (0 : NVec d) = 0 := rfl

private def ordinary (r : ZVec d) := mcell 0 0 0 r

-- Spend the first token to grow; spend the second to reset.
private def moves (d : ℕ) : List (ℤ × NVec d) :=
  (1, 0) :: List.ofFn fun i : Fin d => (-1, Pi.single i 1)

private def move (p : ℤ × NVec d) := mcell p.1 (-p.1) (toZ p.2) (toZ p.2)

private def marked (b : Bvas d) : Bvas (d + d + 2) :=
  Bvas.mk (mcell 1 0 (0 : ZVec d) 0 :: b.1.map ordinary)
    (b.unaryRules.map ordinary ++ (moves d).map move) (b.binaryRules.map ordinary)

private abbrev Seen (b : Bvas d) (a t : ℕ) (x y : NVec d) :=
  mcell a t x y ∈ ReachSet (marked b)

private theorem runUnary {v w : NVec d} {r : ZVec d} (hr : r ∈ b.unaryRules)
    (hv : v ∈ ReachSet b) (e : toZ w = toZ v + r) : w ∈ ReachSet b := by
  obtain ⟨p, hp⟩ := hv
  exact ⟨.unary r hr p e, hp⟩

private theorem runBinary {u v w : NVec d} {r : ZVec d} (hr : r ∈ b.binaryRules)
    (hu : u ∈ ReachSet b) (hv : v ∈ ReachSet b)
    (e : toZ w = toZ u + toZ v + r) : w ∈ ReachSet b := by
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  exact ⟨.binary r hr p q e, (leavesIn_append _ _ _).mpr ⟨hp, hq⟩⟩

private theorem liftUnary {a t : ℕ} {x v w : NVec d} {r : ZVec d}
    (hr : r ∈ b.unaryRules) (hv : Seen b a t x v) (e : toZ w = toZ v + r) :
    Seen b a t x w := by
  apply runUnary (r := ordinary r) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))) hv
  simp only [ordinary, cell_cast, cell_add, add_zero, e]

private theorem liftBinary {a t s k : ℕ} {x u y v w : NVec d} {r : ZVec d}
    (hr : r ∈ b.binaryRules) (hu : Seen b a t x u) (hv : Seen b s k y v)
    (e : toZ w = toZ u + toZ v + r) : Seen b (a + s) (t + k) (x + y) w := by
  apply runBinary (r := ordinary r) (List.mem_map.mpr ⟨r, hr, rfl⟩) hu hv
  simp only [ordinary, cell_cast, cell_add, add_zero, Nat.cast_add, toZ_add, e]

private theorem liftPlain {v : NVec d} (p : Derivation b v) :
    LeavesIn (Initial b) p.src → Seen b 0 0 0 v := by
  induction p with
  | leaf c =>
    intro h
    have hc : toZ c ∈ b.1 := (leavesIn_singleton _ c).mp h
    apply initial_subset_reachSet
    apply List.mem_cons.mpr
    exact .inr (List.mem_map.mpr ⟨toZ c, hc, by simp [ordinary, cell_cast, castZero]⟩)
  | unary r hr p e ih => exact fun h => liftUnary hr (ih h) e
  | binary r hr p q e ih jh =>
    intro h
    obtain ⟨hp, hq⟩ := (leavesIn_append _ p.src q.src).mp h
    simpa only [zero_add] using liftBinary hr (ih hp) (jh hq) e

private theorem switchSeen {a t a' t' : ℕ} {s : ℤ} {u x y : NVec d}
    (hm : (s, u) ∈ moves d) (h : Seen b a t x y)
    (ha : (a' : ℤ) = a + s) (ht : (t' : ℤ) = t + -s) :
    Seen b a' t' (x + u) (y + u) := by
  apply runUnary (r := move (s, u)) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, hm, rfl⟩))) h
  simp only [move, cell_cast, cell_add, toZ_add, ha, ht]

private theorem diagonal (b : Bvas d) (x : NVec d) : Seen b 1 0 x x := by
  let P (v : NVec d) := Seen b 1 0 v v
  have seed : P 0 := by
    apply initial_subset_reachSet
    apply List.mem_cons.mpr
    exact .inl (by simp only [cell_cast, Nat.cast_one, Nat.cast_zero, castZero])
  let S : AddSubmonoid (NVec d) :=
    { carrier := {u | ∀ v, P v → P (v + u)}
      zero_mem' := fun v h => by simpa using h
      add_mem' := fun {u w} hu hw v h => by simpa only [add_assoc] using hw _ (hu v h) }
  have step (i : Fin d) : Pi.single i 1 ∈ S := by
    intro v hv
    let u : NVec d := Pi.single i 1
    have h : Seen b 0 1 (v + u) (v + u) :=
      switchSeen (s := -1) (List.mem_cons.mpr (.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
        hv (by decide) (by decide)
    simpa only [add_zero] using switchSeen (a' := 1) (t' := 0) (u := 0) (s := 1)
      (List.mem_cons.mpr (.inl rfl)) h (by decide) (by decide)
  have hx : x ∈ S := by
    -- CHECK: pi_eq_sum_univ'
    rw [pi_eq_sum_univ' x]
    exact S.sum_mem fun i _ => S.nsmul_mem (step i) _
  simpa only [zero_add] using (show P (0 + x) from hx 0 seed)

private theorem liftHole {x y : NVec d} (C : Context b x y) :
    C.SideIn (Initial b) → Seen b 1 0 x y := by
  induction C with
  | hole => exact fun _ => diagonal b _
  | unary r hr C e ih => exact fun h => liftUnary hr (ih h) e
  | left r hr C q e ih =>
    intro h
    simpa only [add_zero] using liftBinary hr (ih h.1) (liftPlain q h.2) e
  | right r hr p C e ih =>
    intro h
    simpa only [zero_add] using liftBinary hr (liftPlain p h.1) (ih h.2) e

private def Reads (b : Bvas d) (mass : ℕ) (x y : NVec d) :=
  (mass = 0 → x = 0 ∧ y ∈ ReachSet b) ∧
  (mass = 1 → ∃ C : Context b x y, C.SideIn (Initial b))

private theorem sum_eq_of_cast {x y z : NVec d} (h : toZ x = toZ y + toZ z) :
    x = y + z := toZ_injective (h.trans (toZ_add _ _).symm)

private theorem decode {w : NVec (d + d + 2)} (p : Derivation (marked b) w) :
    LeavesIn (Initial (marked b)) p.src →
      ∀ a t x y, w = mcell a t x y → Reads b (a + t) x y := by
  induction p with
  | leaf w =>
    intro hp a t x y ew
    have hi : toZ w ∈ (marked b).1 := (leavesIn_singleton _ w).mp hp
    rw [ew, cell_cast] at hi
    rcases List.mem_cons.mp hi with h | h
    · obtain ⟨ha, ht, hx, hy⟩ := cell_eq.mp h
      obtain rfl : x = y := toZ_injective (hx.trans hy.symm)
      exact ⟨fun h => by omega, fun _ => contextReach_iff_context.mp (contextReach_refl _)⟩
    · obtain ⟨r, hr, he⟩ := List.mem_map.mp h
      obtain ⟨ha, ht, hx, hy⟩ := cell_eq.mp he.symm
      have hy' : y ∈ Initial b := by change toZ y ∈ b.1; rwa [hy]
      exact ⟨fun _ => ⟨toZ_injective (hx.trans castZero.symm), initial_subset_reachSet hy'⟩,
        fun h => by omega⟩
  | @unary v w r hr p e ih =>
    intro hp a t x y ew
    obtain ⟨c, k, u, v', ev⟩ := parts v
    have H := ih hp c k u v' ev
    simp only [ew, ev, cell_cast] at e
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      simp only [ordinary, cell_add, add_zero, cell_eq] at e
      obtain ⟨ha, ht, hx, hy⟩ := e
      obtain rfl : x = u := toZ_injective hx
      constructor
      · intro h
        obtain ⟨hz, hv⟩ := H.1 (by omega)
        exact ⟨hz, runUnary hs hv hy⟩
      · intro h
        obtain ⟨C, hC⟩ := H.2 (by omega)
        exact ⟨.unary s hs C hy, hC⟩
    · obtain ⟨⟨s, n⟩, hm, rfl⟩ := List.mem_map.mp hr
      have sign : s = 1 ∨ s = -1 := by
        rcases List.mem_cons.mp hm with he | he
        · exact .inl (congrArg Prod.fst he)
        · obtain ⟨i, he⟩ := List.mem_ofFn.mp he
          exact .inr (congrArg Prod.fst he.symm)
      simp only [move, cell_add, cell_eq] at e
      obtain ⟨ha, ht, hx, hy⟩ := e
      rw [sum_eq_of_cast hx, sum_eq_of_cast hy]
      constructor
      · intro h
        rcases sign with h' | h' <;> omega
      · intro h
        obtain ⟨C, hC⟩ := H.2 (by omega)
        exact ⟨C.raise n, (C.sideIn_raise _ _).mpr hC⟩
  | @binary u v w r hr p q e ih jh =>
    intro hpq a t x y ew
    obtain ⟨hp, hq⟩ := (leavesIn_append _ p.src q.src).mp hpq
    obtain ⟨c, k, x₁, y₁, eu⟩ := parts u
    obtain ⟨s, l, x₂, y₂, ev⟩ := parts v
    have H := ih hp c k x₁ y₁ eu
    have K := jh hq s l x₂ y₂ ev
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    simp only [ew, eu, ev, cell_cast, ordinary, cell_add, add_zero, cell_eq] at e
    obtain ⟨ha, ht, hx, hy⟩ := e
    rw [sum_eq_of_cast hx]
    constructor
    · intro h
      obtain ⟨h₁, hv₁⟩ := H.1 (by omega)
      obtain ⟨h₂, hv₂⟩ := K.1 (by omega)
      exact ⟨by simp [h₁, h₂], runBinary hr₀ hv₁ hv₂ hy⟩
    · intro h
      by_cases hm : c + k = 1
      · obtain ⟨C, hC⟩ := H.2 hm
        obtain ⟨h₂, q', hq'⟩ := K.1 (by omega)
        rw [h₂, add_zero]
        exact ⟨.left r₀ hr₀ C q' hy, hC, hq'⟩
      · obtain ⟨h₁, p', hp'⟩ := H.1 (by omega)
        obtain ⟨C, hC⟩ := K.2 (by omega)
        rw [h₁, zero_add]
        exact ⟨.right r₀ hr₀ p' C hy, hp', hC⟩

private theorem marked_context (b : Bvas d) (x y : NVec d) :
    Seen b 1 0 x y ↔ ContextReach b x y := by
  rw [contextReach_iff_context]
  constructor
  · rintro ⟨p, hp⟩
    exact (decode p hp _ _ _ _ rfl).2 rfl
  · rintro ⟨C, hC⟩
    exact liftHole C hC

private theorem raiseContext {x y : NVec d} (h : ContextReach b x y) (a : NVec d) :
    ContextReach b (x + a) (y + a) := by
  obtain ⟨C, hC⟩ := contextReach_iff_context.mp h
  exact contextReach_iff_context.mpr ⟨C.raise a, (C.sideIn_raise _ _).mpr hC⟩

def Transformer (b : Bvas d) (c : NVec d) : AddSubmonoid (ZVec (d + d)) where
  carrier := {z | ∃ x y : NVec d, z = Fin.append (natToInt x) (natToInt y) ∧
    ContextReach b (c + x) (c + y)}
  zero_mem' := by
    refine ⟨0, 0, ?_, contextReach_refl _⟩
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [natToInt_zero, Fin.append_left, Fin.append_right, Pi.zero_apply]
  add_mem' := by
    rintro _ _ ⟨x, y, rfl, h⟩ ⟨u, v, rfl, k⟩
    refine ⟨x + u, y + v, by rw [pair_add, natToInt_add, natToInt_add], ?_⟩
    apply contextReach_trans (y := c + y + u)
    · simpa only [add_assoc] using raiseContext h u
    · simpa only [add_assoc, add_comm, add_left_comm] using raiseContext k y

theorem transformer_asymptoticallyDefinable (b : Bvas d) (c : NVec d) :
    AsymptoticallyDefinable (Transformer b c) := by
  let k := Fin.append c c
  let f : NVec (d + d) →+ NVec (d + d + 2) :=
    { toFun := tag 0 0
      map_zero' := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        exact Fin.cases rfl (fun _ => rfl) j
      map_add' := fun u v => by simp only [tag_add, zero_add] }
  let S := (fun v : NVec (d + d) => tag 1 0 (k + v)) '' Set.univ
  have hS : IsSemilinearSet S := by
    have hs := IsSemilinearSet.vadd (tag 1 0 k) (IsSemilinearSet.univ.image f)
    change IsSemilinearSet ((fun u => tag 1 0 k + u) '' (f '' Set.univ)) at hs
    have hf (v) : tag 1 0 k + f v = tag 1 0 (k + v) := by
      change tag 1 0 k + tag 0 0 v = _
      rw [tag_add, add_zero, add_zero]
    simpa only [S, Set.image_image, Function.comp_def, hf] using hs
  let proj : ZVec (d + d + 2) →+ ZVec (d + d) :=
    { toFun := fun w i => w i.succ.succ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have out (v : NVec (d + d)) :
      -toZ k + proj (toZ (tag 1 0 (k + v))) = toZ v := by
    change -toZ k + toZ (k + v) = _
    rw [toZ_add]
    abel
  have hs := ((bvas_reach_inter_almostSemilinear (marked b) S hS).image_addMonoidHom proj).translate
    (-toZ k)
  apply almostSemilinear_periodic_asymptoticallyDefinable
  suffices he : (Transformer b c : Set _) = (fun z => -toZ k + z) ''
      (proj '' zImage (ReachSet (marked b) ∩ S)) by rw [he]; exact hs
  ext z
  constructor
  · rintro ⟨x, y, rfl, h⟩
    have hv : tag 1 0 (k + Fin.append x y) ∈ ReachSet (marked b) := by
      rw [show k + Fin.append x y = _ from pair_add c c x y]
      exact (marked_context b _ _).mpr h
    exact ⟨_, ⟨_, ⟨_, ⟨hv, Fin.append x y, trivial, rfl⟩, rfl⟩, rfl⟩,
      (out _).trans (pair_cast x y)⟩
  · rintro ⟨_, ⟨_, ⟨_, ⟨hw, v, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨x, y, rfl⟩ := splitPair (m := d) (n := d) v
    exact ⟨x, y, (out _).trans (pair_cast x y), (marked_context b _ _).mp
      (by simpa only [k, pair_add] using hw)⟩

private theorem balance {a p q s : ZVec d} (h : a + s = p + q) : s - p = q - a := by
  calc
    s - p = (a + s) - p - a := by abel
    _ = _ := by rw [h]; abel

def runPeriods (r : IRun b) : AddSubmonoid (ZVec d) where
  carrier := {z | ∃ s : IRun b, RunEmb r.val s.val ∧ z = toZ s.tgt - toZ r.tgt}
  zero_mem' := ⟨r, irunEmb_refl r, (sub_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    obtain ⟨s, hs, _, h, _⟩ := irun_amalgamation (ρ := r) (α := p) (β := q) hp hq
    refine ⟨s, runEmb_trans hp hs, ?_⟩
    change toZ r.tgt + toZ s.tgt = toZ p.tgt + toZ q.tgt at h
    rw [← balance h]
    abel

private theorem gain_eq {n x y : NVec d} :
    toZ n = toZ y - toZ x ↔ y = x + n := by
  constructor
  · intro h
    apply toZ_injective
    rw [toZ_add, h]
    abel
  · rintro rfl
    rw [toZ_add]
    abel

private theorem realized (r : IRun b) {z : ZVec d} (h : z ∈ runPeriods r) :
    ∃ (n : NVec d) (p : Derivation b (r.tgt + n)), LeavesIn (Initial b) p.src ∧
      RunEmb r.val ⟨_, p⟩ ∧ z = toZ n := by
  obtain ⟨⟨⟨v, p⟩, hp⟩, he, hz⟩ := h
  obtain ⟨n, rfl⟩ := exists_add_of_le (show r.tgt ≤ v from he.tgt_le)
  exact ⟨n, p, hp, he, hz.trans (gain_eq.mpr rfl).symm⟩

-- Factor the outer context off an embedding, independently of the arity.
private theorem viaRoot (ρ : IRun b) {P : AddSubmonoid (ZVec d)}
    (hP : AsymptoticallyDefinable P)
    (root : ∀ a, a ∈ P ↔ ∃ s : IRun b, RootMatch RunEmb ρ.val s.val ∧
      a = toZ s.tgt - toZ ρ.tgt) : AsymptoticallyDefinable (runPeriods ρ) := by
  apply asymptoticallyDefinable_relImage P (Transformer b ρ.tgt) (runPeriods ρ)
    hP (transformer_asymptoticallyDefinable b ρ.tgt)
  intro z
  constructor
  · rintro ⟨s, he, rfl⟩
    obtain ⟨_, k, ⟨C, hC⟩, hm⟩ := (runEmb_iff ρ.val s.val).mp he
    have hp : LeavesIn (Initial b) (C.plug k.2).src := by rw [hC]; exact s.property
    have hk : Initialized k := by
      intro v hv
      apply hp v
      have h : v ∈ C.before ++ k.2.src ++ C.after :=
        List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hv)))
      convert h using 1
      exact Context.src_plug C k.2
    obtain ⟨u, hu⟩ := exists_add_of_le hm.tgt_le
    obtain ⟨v, hv⟩ := exists_add_of_le he.tgt_le
    have eu : k.tgt = ρ.tgt + u := hu
    have ev : s.tgt = ρ.tgt + v := hv
    refine ⟨toZ u, (root _).mpr ⟨⟨k, hk⟩, hm, gain_eq.mpr eu⟩, u, v, ?_, ?_⟩
    · rw [← gain_eq.mpr ev]
      rfl
    · rw [← eu, ← ev]
      exact contextReach_iff_context.mpr ⟨C, C.sideIn_of_leavesIn_plug _ hp⟩
  · rintro ⟨a, ha, u, v, ep, hc⟩
    obtain ⟨eu, ev⟩ := pair_eq.mp ep
    obtain ⟨⟨⟨k, p⟩, hk⟩, hm, h⟩ := (root _).mp ha
    obtain rfl : k = ρ.tgt + u := gain_eq.mp (eu.symm.trans h)
    obtain ⟨C, hC⟩ := contextReach_iff_context.mp hc
    let s : IRun b := ⟨⟨_, C.plug p⟩, C.leavesIn_plug hC p hk⟩
    have sub : Subrun (⟨_, p⟩ : Run b) s.val := ⟨C, rfl⟩
    exact ⟨s, runEmb_of_subrun (runEmb_of_rootMatch hm) sub (le_self_add),
      ev.trans (gain_eq.mpr rfl)⟩

private theorem unaryGain {x y X Y r : ZVec d} (h : y = x + r) (k : Y = X + r) :
    Y - y = X - x := by rw [h, k]; abel

private theorem binaryGain {x y z X Y Z r : ZVec d}
    (h : z = x + y + r) (k : Z = X + Y + r) :
    (X - x) + (Y - y) = Z - z := by rw [h, k]; abel

private theorem periodsDef (r : IRun b) : AsymptoticallyDefinable (runPeriods r) := by
  rcases r with ⟨⟨x, p⟩, hp⟩
  revert hp
  induction p with
  | leaf c =>
    intro hp
    let f : ZVec (d + d) →+ ZVec d := 0
    let P := (Transformer b c).map f
    apply viaRoot _ (P := P) (asymptoticallyDefinable_map (transformer_asymptoticallyDefinable b c) f)
    intro a
    constructor
    · rintro ⟨_, _, rfl⟩
      exact ⟨⟨⟨c, .leaf c⟩, hp⟩, .leaf c, (sub_self _).symm⟩
    · rintro ⟨⟨s, hs⟩, hm, ha⟩
      cases hm
      change a = toZ c - toZ c at ha
      rw [ha, sub_self]
      exact P.zero_mem
  | @unary x y r hr p hy ih =>
    intro hp
    let t : IRun b := ⟨⟨x, p⟩, hp⟩
    apply viaRoot _ (P := runPeriods t) (ih hp)
    intro a
    constructor
    · intro ha
      obtain ⟨u, q, hq, he, rfl⟩ := realized t ha
      exact ⟨⟨⟨y + u, .unary r hr q (unary_raise_eq hy u)⟩, hq⟩,
        .unary (le_self_add) he, gain_eq.mpr rfl⟩
    · rintro ⟨⟨s, hs⟩, hm, ha⟩
      cases hm with
      | unary ht he =>
        refine ⟨⟨⟨_, _⟩, ?_⟩, he, ?_⟩
        · exact hs
        · exact ha.trans (unaryGain hy (by assumption))
  | @binary x y z r hr p q hz ih jh =>
    intro h
    obtain ⟨hp, hq⟩ := (leavesIn_append _ p.src q.src).mp h
    let s : IRun b := ⟨⟨x, p⟩, hp⟩
    let t : IRun b := ⟨⟨y, q⟩, hq⟩
    apply viaRoot _ (P := runPeriods s ⊔ runPeriods t)
      (asymptoticallyDefinable_sup (ih hp) (jh hq))
    intro a
    rw [AddSubmonoid.mem_sup]
    constructor
    · rintro ⟨a₁, h₁, a₂, h₂, rfl⟩
      obtain ⟨u, p', hp', he, rfl⟩ := realized s h₁
      obtain ⟨v, q', hq', hf, rfl⟩ := realized t h₂
      exact ⟨⟨⟨z + (u + v), .binary r hr p' q' (binary_raise_eq hz u v)⟩,
        (leavesIn_append _ _ _).mpr ⟨hp', hq'⟩⟩, .binary (le_self_add) he hf,
        (toZ_add u v).symm.trans (gain_eq.mpr rfl)⟩
    · rintro ⟨⟨w, hw⟩, hm, ha⟩
      cases hm with
      | binary ht he hf =>
        obtain ⟨hp', hq'⟩ := (leavesIn_append _ _ _).mp hw
        exact ⟨_, ⟨⟨⟨_, _⟩, hp'⟩, he, rfl⟩, _, ⟨⟨⟨_, _⟩, hq'⟩, hf, rfl⟩,
          (binaryGain hz (by assumption)).trans ha.symm⟩

structure DirectedIRun (b : Bvas d) where
  base : IRun b
  cone : RatCone d
  cone_fg : cone.FG
  cone_nonneg : ∀ x ∈ cone, 0 ≤ x

def DirectedIRun.concretization (w : DirectedIRun b) : Set (IRun b) :=
  {r | IRunEmb w.base r ∧ zToQ (toZ r.tgt - toZ w.base.tgt) ∈ w.cone}

def DirectedIRun.periods (w : DirectedIRun b) : AddSubmonoid (ZVec d) :=
  runPeriods w.base ⊓ w.cone.toAddSubmonoid.comap zToQ

def DirectedIRun.linearPeriods (w : DirectedIRun b) : AddSubmonoid (ZVec d) :=
  closedLin w.periods

def linearPeriodsNat (w : DirectedIRun b) : AddSubmonoid (NVec d) :=
  w.linearPeriods.comap natToInt

def directedTargets (w : DirectedIRun b) : Set (NVec d) :=
  IRun.tgt '' w.concretization

def linearEnvelope (w : DirectedIRun b) : Set (NVec d) :=
  {w.base.tgt} + (linearPeriodsNat w : Set (NVec d))

def DirectedEdge (u v : DirectedIRun b) : Prop :=
  ∃ α ∈ u.concretization, ∃ β ∈ v.concretization, Subrun α.val β.val

def rebase (w : DirectedIRun b) (r : IRun b) : DirectedIRun b :=
  { w with base := r }

theorem directedTargets_eq (w : DirectedIRun b) :
    directedTargets w = {w.base.tgt} + (w.periods.comap natToInt : Set (NVec d)) := by
  ext y
  constructor
  · rintro ⟨r, ⟨he, hc⟩, rfl⟩
    obtain ⟨n, hn⟩ := exists_add_of_le (show w.base.tgt ≤ r.tgt from he.1)
    refine ⟨_, rfl, n, ?_, hn.symm⟩
    change toZ n ∈ w.periods
    rw [gain_eq.mpr hn]
    exact ⟨⟨r, he, rfl⟩, hc⟩
  · rintro ⟨a, ha, n, ⟨⟨r, he, hd⟩, hc⟩, rfl⟩
    obtain rfl : a = w.base.tgt := ha
    have e : toZ n = toZ r.tgt - toZ w.base.tgt := hd
    exact ⟨r, ⟨he, by rw [← e]; exact hc⟩, gain_eq.mp e⟩

theorem directed_periods_asymptoticallyDefinable (w : DirectedIRun b) :
    AsymptoticallyDefinable w.periods :=
  asymptoticallyDefinable_restrict (periodsDef w.base) w.cone_fg

theorem directed_periods_transport (w : DirectedIRun b) :
    (w.periods.comap natToInt).map natToInt = w.periods ∧
    (linearPeriodsNat w).map natToInt = w.linearPeriods := by
  have transport (P : AddSubmonoid (ZVec d)) (h : ∀ z ∈ P, zToQ z ∈ w.cone) :
      (P.comap natToInt).map natToInt = P := by
    apply le_antisymm
    · rintro _ ⟨n, hn, rfl⟩
      exact hn
    · intro z hz
      have e : natToInt (toN z) = z := toZ_toN (by
        intro i
        have hi : (0 : ℚ) ≤ (z i : ℚ) := w.cone_nonneg _ (h z hz) i
        exact_mod_cast hi)
      exact ⟨toN z, (show natToInt (toN z) ∈ P by rwa [e]), e⟩
  have h : ∀ z ∈ w.periods, zToQ z ∈ w.cone := fun _ hz => hz.2
  have H := closure_minimal (MinkowskiWeylAux.coneOf_le_of_mem w.periods w.cone h)
    (fg_cone_closed w.cone_fg)
  exact ⟨transport _ h, transport w.linearPeriods fun z hz => H (((mem_closedLin w.periods z).1 hz).2)⟩

theorem directed_linearPeriods_fg (w : DirectedIRun b) : w.linearPeriods.FG :=
  closedLin_fg (directed_periods_asymptoticallyDefinable w)

theorem directed_linearPeriods_mono {u v : DirectedIRun b}
    (h : DirectedEdge u v) (hC : u.cone ≤ v.cone) :
    u.linearPeriods ≤ v.linearPeriods := by
  obtain ⟨α, ⟨hu, _⟩, β, ⟨hv, hc⟩, sub⟩ := h
  let z := toZ β.tgt - toZ v.base.tgt
  apply closedLin_le_of_translate (P := u.periods) (Q := v.periods) (a := z)
  rintro _ ⟨s, hs, p, ⟨⟨γ, hg, hp⟩, hpc⟩, rfl⟩
  obtain rfl : s = z := hs
  obtain ⟨δ, hα, _, hb, _⟩ := irun_amalgamation (ρ := u.base) (α := α) (β := γ) hu hg
  obtain ⟨ε, hβ, he⟩ := replace_subrun_embedding (α := α) (β := β) (α' := δ) sub hα
  refine ⟨⟨ε, irunEmb_trans hv hβ, ?_⟩, ?_⟩
  · have e : toZ ε.tgt - toZ β.tgt = p := he.trans ((balance hb).trans hp.symm)
    change (toZ β.tgt - toZ v.base.tgt) + p = toZ ε.tgt - toZ v.base.tgt
    rw [← e]
    abel
  · change zToQ (z + p) ∈ v.cone
    rw [map_add]
    exact v.cone.add_mem hc (hC hpc)

theorem directed_rebase {w : DirectedIRun b} {r : IRun b}
    (hr : r ∈ w.concretization) :
    (rebase w r).concretization ⊆ w.concretization ∧
    (rebase w r).periods ≤ w.linearPeriods := by
  constructor
  · rintro s ⟨hs, hc⟩
    refine ⟨irunEmb_trans hr.1 hs, ?_⟩
    have e : toZ s.tgt - toZ w.base.tgt =
        (toZ r.tgt - toZ w.base.tgt) + (toZ s.tgt - toZ r.tgt) := by abel
    change zToQ (toZ s.tgt - toZ w.base.tgt) ∈ w.cone
    rw [e, map_add]
    exact w.cone.add_mem hr.2 hc
  · have self : r ∈ (rebase w r).concretization := by
      refine ⟨irunEmb_refl r, ?_⟩
      change zToQ (toZ r.tgt - toZ r.tgt) ∈ w.cone
      simp only [sub_self, map_zero, w.cone.zero_mem]
    exact (closedLin_extensive (rebase w r).periods).trans
      (directed_linearPeriods_mono (u := rebase w r) (v := w)
        ⟨r, self, r, hr, subrun_refl r.val⟩ le_rfl)

end BvasReach.M4
