import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-!
# M3.2c.2: the bounded search and its numerical bound, with `Primrec` proofs

This module is the executable half of the `InclShiftDecider` (docs/M3.2c-plan.md §§2.6–2.7). Everything
here is plain list arithmetic, so it is primitive recursive *jointly in all inputs*, including the
dimension `d`. The correctness of the search against the semantic inclusion, which needs the
counterexample bound from the automata argument, comes in later modules.

The module only imports the computability library, so it can be checked on a small machine. It spells
`LinearCode = List ℕ × List (List ℕ)` and `Code = List LinearCode` (from `BvasReach.Checker`) out
explicitly; the abbreviations unify with these.

* `box B n`: every list of length `n` with entries `< B` (`mem_box_iff`).
* `combo`, `evalAt`: a linear set evaluated at a coefficient list, as a length-`d` list.
* `shiftEqB d r l coef w`: `w = c + P·coef + r`, tested in `ℕ` as
  `c + P·coef + max(r,0) = w + max(-r,0)` coordinatewise.
* `memberBelow d B b w`: some linear set of `b` has a witness `μ` with entries `< B`.
* `checkLinear d B r l b`: every bounded `coef`, `w` satisfying the shift equation is a bounded member.
* `stateBound`, `rhsStateBound`, `bound`: the explicit bound `B = 2 ^ (S · 2 ^ T)` of plan §2.6.
* `inclShiftSearch d r a b`: `checkLinear` with that bound, for every linear set of `a`.
-/

namespace BvasReach

namespace Search

/-! ## Generic primitive recursive list combinators -/

section Generic

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem primrec_list_all {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have hstep : Primrec₂ fun (a : α) (x : β × Bool) => p a x.1 && x.2 :=
    Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const true) hstep).of_eq fun a => ?_
  generalize f a = l
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, List.all_cons, ih]

theorem primrec_list_any {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  have hstep : Primrec₂ fun (a : α) (x : β × Bool) => p a x.1 || x.2 :=
    Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const false) hstep).of_eq fun a => ?_
  generalize f a = l
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, List.any_cons, ih]

theorem primrec_list_sum_map {f : α → List β} {g : α → β → ℕ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => ((f a).map (g a)).sum := by
  have hstep : Primrec₂ fun (a : α) (x : β × ℕ) => g a x.1 + x.2 :=
    Primrec.nat_add.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const 0) hstep).of_eq fun a => ?_
  generalize f a = l
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]

theorem primrec_list_prod_map {f : α → List β} {g : α → β → ℕ} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => ((f a).map (g a)).prod := by
  have hstep : Primrec₂ fun (a : α) (x : β × ℕ) => g a x.1 * x.2 :=
    Primrec.nat_mul.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const 1) hstep).of_eq fun a => ?_
  generalize f a = l
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, List.map_cons, List.prod_cons, ih]

end Generic

/-! ## Arithmetic adapters -/

theorem pow_eq_iterate (a b : ℕ) : a ^ b = (fun x => a * x)^[b] 1 := by
  induction b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, Nat.mul_comm]

theorem primrec_nat_pow : Primrec₂ fun a b : ℕ => a ^ b :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
    fun p => (pow_eq_iterate p.1 p.2).symm

private theorem encode_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl

private theorem encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

private theorem primrec_even_encode : PrimrecPred fun z : ℤ => Encodable.encode z % 2 = 0 :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)

/-- `max z 0` as a natural number. -/
theorem primrec_int_toNat : Primrec Int.toNat := by
  refine (Primrec.ite primrec_even_encode (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
    (Primrec.const 0)).of_eq fun z => ?_
  cases z with
  | ofNat n =>
      have hm : 2 * n % 2 = 0 := by omega
      have hd : 2 * n / 2 = n := by omega
      rw [encode_ofNat, if_pos hm, hd]
      rfl
  | negSucc n =>
      have hm : ¬(2 * n + 1) % 2 = 0 := by omega
      rw [encode_negSucc, if_neg hm]
      rfl

/-- `max (-z) 0` as a natural number. -/
theorem primrec_int_negToNat : Primrec fun z : ℤ => (-z).toNat := by
  refine (Primrec.ite primrec_even_encode (Primrec.const 0)
    (Primrec.succ.comp (Primrec.nat_div.comp Primrec.encode (Primrec.const 2)))).of_eq fun z => ?_
  cases z with
  | ofNat n =>
      have hm : 2 * n % 2 = 0 := by omega
      rw [encode_ofNat, if_pos hm]
      symm
      rw [Int.toNat_eq_zero, Int.ofNat_eq_natCast]
      omega
  | negSucc n =>
      have hm : ¬(2 * n + 1) % 2 = 0 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      rw [encode_negSucc, if_neg hm, hd]
      rfl

/-! ## Boxes -/

/-- One more coordinate, in front. -/
def boxStep (B : ℕ) (L : List (List ℕ)) : List (List ℕ) :=
  L.flatMap fun xs => (List.range B).map fun x => x :: xs

/-- Every list of length `n` whose entries are below `B`. -/
def box (B n : ℕ) : List (List ℕ) :=
  (boxStep B)^[n] [[]]

theorem box_zero (B : ℕ) : box B 0 = [[]] := rfl

theorem box_succ (B n : ℕ) : box B (n + 1) = boxStep B (box B n) :=
  Function.iterate_succ_apply' _ _ _

theorem mem_box_iff (B n : ℕ) (xs : List ℕ) :
    xs ∈ box B n ↔ xs.length = n ∧ ∀ x ∈ xs, x < B := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [box_zero]
  | succ n ih =>
      rw [box_succ]
      simp only [boxStep, List.mem_flatMap, List.mem_map, List.mem_range, ih]
      constructor
      · rintro ⟨ys, ⟨hlen, hys⟩, x, hx, rfl⟩
        refine ⟨by simp [hlen], fun y hy => ?_⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hx
        · exact hys y hy
      · rintro ⟨hlen, hxs⟩
        cases xs with
        | nil => simp at hlen
        | cons x ys =>
            exact ⟨ys, ⟨by simpa using hlen, fun y hy => hxs y (List.mem_cons_of_mem _ hy)⟩,
              x, hxs x (by simp), rfl⟩

theorem primrec_boxStep : Primrec₂ boxStep := by
  have hg : Primrec₂ fun (q : ℕ × List (List ℕ)) (xs : List ℕ) =>
      (List.range q.1).map fun x => x :: xs :=
    (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
  exact (Primrec.list_flatMap Primrec.snd hg).of_eq fun _ => rfl

theorem primrec_box : Primrec₂ box :=
  (Primrec.nat_iterate Primrec.snd (Primrec.const [[]])
    (primrec_boxStep.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun _ => rfl

/-! ## Evaluating linear sets on coefficient lists -/

/-- Coordinate `i` of `P · coef`, for the periods `ps`; missing entries count as `0`. -/
def combo (ps : List (List ℕ)) (coef : List ℕ) (i : ℕ) : ℕ :=
  ((List.range ps.length).map fun j => coef.getD j 0 * (ps.getD j []).getD i 0).sum

/-- `c + P · coef` as a list of length `d`. -/
def evalAt (d : ℕ) (l : List ℕ × List (List ℕ)) (coef : List ℕ) : List ℕ :=
  (List.range d).map fun i => l.1.getD i 0 + combo l.2 coef i

/-- `w` truncated or padded to length `d`. -/
def trunc (d : ℕ) (w : List ℕ) : List ℕ :=
  (List.range d).map fun i => w.getD i 0

/-- The left side of the shift equation in `ℕ`: `c + P · coef + max(r, 0)`. -/
def lhsShift (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ)) (coef : List ℕ) : List ℕ :=
  (List.range d).map fun i => l.1.getD i 0 + combo l.2 coef i + (r.getD i 0).toNat

/-- The right side of the shift equation in `ℕ`: `w + max(-r, 0)`. -/
def rhsShift (d : ℕ) (r : List ℤ) (w : List ℕ) : List ℕ :=
  (List.range d).map fun i => w.getD i 0 + (-(r.getD i 0)).toNat

/-- `w = c + P · coef + r`, coordinatewise below `d`. -/
def shiftEqB (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ)) (coef w : List ℕ) : Bool :=
  decide (lhsShift d r l coef = rhsShift d r w)

/-- `w = c + P · μ`, coordinatewise below `d`. -/
def linEqB (d : ℕ) (l : List ℕ × List (List ℕ)) (μ w : List ℕ) : Bool :=
  decide (evalAt d l μ = trunc d w)

/-- Some linear set of `b` contains `w`, with a witness whose coefficients are below `B`. -/
def memberBelow (d B : ℕ) (b : List (List ℕ × List (List ℕ))) (w : List ℕ) : Bool :=
  b.any fun l => (box B l.2.length).any fun μ => linEqB d l μ w

/-- Every `coef`, `w` below `B` satisfying the shift equation for `l` is a bounded member of `b`. -/
def checkLinear (d B : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) : Bool :=
  (box B l.2.length).all fun coef =>
    (box B d).all fun w => !(shiftEqB d r l coef w) || memberBelow d B b w

/-! ## The explicit bound (plan §2.6) -/

/-- `H_i = c_i + |r_i| + 1 + Σ_k P_{k,i}`. -/
def capAt (r : List ℤ) (l : List ℕ × List (List ℕ)) (i : ℕ) : ℕ :=
  l.1.getD i 0 + (r.getD i 0).toNat + (-(r.getD i 0)).toNat + 1 +
    (l.2.map fun p => p.getD i 0).sum

/-- `S = ∏_{i<d} (2 H_i + 2)`: the states of the equation automaton for `l` shifted by `r`. -/
def stateBound (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ)) : ℕ :=
  ((List.range d).map fun i => 2 * capAt r l i + 2).prod

/-- `T = Σ_{l ∈ b} S(d, 0, l)`: the states of the right-hand membership automaton. -/
def rhsStateBound (d : ℕ) (b : List (List ℕ × List (List ℕ))) : ℕ :=
  (b.map fun l => stateBound d [] l).sum

/-- `B = 2 ^ (S · 2 ^ T)`. -/
def bound (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) : ℕ :=
  2 ^ (stateBound d r l * 2 ^ rhsStateBound d b)

/-- The decider: the bounded check for every linear set of `a`. -/
def inclShiftSearch (d : ℕ) (r : List ℤ) (a b : List (List ℕ × List (List ℕ))) : Bool :=
  a.all fun l => checkLinear d (bound d r l b) r l b

/-! ## Primitive recursiveness -/

section Primrec

variable {α : Type*} [Primcodable α]

theorem primrec_combo :
    Primrec fun q : List (List ℕ) × List ℕ × ℕ => combo q.1 q.2.1 q.2.2 := by
  have hg : Primrec₂ fun (q : List (List ℕ) × List ℕ × ℕ) (j : ℕ) =>
      q.2.1.getD j 0 * (q.1.getD j []).getD q.2.2 0 :=
    (Primrec.nat_mul.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      ((Primrec.list_getD 0).comp
        ((Primrec.list_getD ([] : List ℕ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂
  exact (primrec_list_sum_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    hg).of_eq fun _ => rfl

theorem primrec_combo_comp {ps : α → List (List ℕ)} {coef : α → List ℕ} {i : α → ℕ}
    (h₁ : Primrec ps) (h₂ : Primrec coef) (h₃ : Primrec i) :
    Primrec fun a => combo (ps a) (coef a) (i a) :=
  primrec_combo.comp (h₁.pair (h₂.pair h₃))

theorem primrec_evalAt :
    Primrec fun q : ℕ × (List ℕ × List (List ℕ)) × List ℕ => evalAt q.1 q.2.1 q.2.2 := by
  have hg : Primrec₂ fun (q : ℕ × (List ℕ × List (List ℕ)) × List ℕ) (i : ℕ) =>
      q.2.1.1.getD i 0 + combo q.2.1.2 q.2.2 i :=
    (Primrec.nat_add.comp
      ((Primrec.list_getD 0).comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)
      (primrec_combo_comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _ => rfl

theorem primrec_trunc : Primrec₂ trunc :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq
    fun _ => rfl

/-- Domain of the shift test: `(d, r, l, coef, w)`. -/
abbrev ShiftIn := ℕ × List ℤ × (List ℕ × List (List ℕ)) × List ℕ × List ℕ

theorem primrec_lhsShift :
    Primrec fun q : ShiftIn => lhsShift q.1 q.2.1 q.2.2.1 q.2.2.2.1 := by
  -- inner domain `ShiftIn × ℕ`
  have hr : Primrec fun x : ShiftIn × ℕ => x.1.2.1.getD x.2 0 :=
    (Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hl : Primrec fun x : ShiftIn × ℕ => x.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hg : Primrec₂ fun (q : ShiftIn) (i : ℕ) =>
      q.2.2.1.1.getD i 0 + combo q.2.2.1.2 q.2.2.2.1 i + (q.2.1.getD i 0).toNat :=
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        ((Primrec.list_getD 0).comp (Primrec.fst.comp hl) Primrec.snd)
        (primrec_combo_comp (Primrec.snd.comp hl)
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
          Primrec.snd))
      (primrec_int_toNat.comp hr)).to₂
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _ => rfl

theorem primrec_rhsShift :
    Primrec fun q : ℕ × List ℤ × List ℕ => rhsShift q.1 q.2.1 q.2.2 := by
  have hg : Primrec₂ fun (q : ℕ × List ℤ × List ℕ) (i : ℕ) =>
      q.2.2.getD i 0 + (-(q.2.1.getD i 0)).toNat :=
    (Primrec.nat_add.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (primrec_int_negToNat.comp
        ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd))).to₂
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _ => rfl

theorem primrec_shiftEqB :
    Primrec fun q : ShiftIn => shiftEqB q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 :=
  (Primrec.eq.decide.comp primrec_lhsShift
    (primrec_rhsShift.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))).of_eq fun _ => rfl

theorem primrec_shiftEqB_comp {d : α → ℕ} {r : α → List ℤ} {l : α → List ℕ × List (List ℕ)}
    {coef w : α → List ℕ} (hd : Primrec d) (hr : Primrec r) (hl : Primrec l)
    (hc : Primrec coef) (hw : Primrec w) :
    Primrec fun a => shiftEqB (d a) (r a) (l a) (coef a) (w a) :=
  primrec_shiftEqB.comp (hd.pair (hr.pair (hl.pair (hc.pair hw))))

theorem primrec_linEqB :
    Primrec fun q : ℕ × (List ℕ × List (List ℕ)) × List ℕ × List ℕ =>
      linEqB q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  (Primrec.eq.decide.comp
    (primrec_evalAt.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
    (primrec_trunc.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).of_eq
    fun _ => rfl

/-- Domain of the membership test: `(d, B, b, w)`. -/
abbrev MemIn := ℕ × ℕ × List (List ℕ × List (List ℕ)) × List ℕ

theorem primrec_memberBelow :
    Primrec fun q : MemIn => memberBelow q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  -- innermost: `((q, l), μ) ↦ linEqB d l μ w`
  have h₂ : Primrec₂ fun (x : MemIn × (List ℕ × List (List ℕ))) (μ : List ℕ) =>
      linEqB x.1.1 x.2 μ x.1.2.2.2 :=
    (primrec_linEqB.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))).to₂
  have h₁ : Primrec₂ fun (q : MemIn) (l : List ℕ × List (List ℕ)) =>
      (box q.2.1 l.2.length).any fun μ => linEqB q.1 l μ q.2.2.2 :=
    (primrec_list_any
      (primrec_box.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))) h₂).to₂
  exact (primrec_list_any (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) h₁).of_eq fun _ => rfl

/-- Domain of the per-linear-set check: `(d, B, r, l, b)`. -/
abbrev CheckIn := ℕ × ℕ × List ℤ × (List ℕ × List (List ℕ)) × List (List ℕ × List (List ℕ))

theorem primrec_checkLinear :
    Primrec fun q : CheckIn => checkLinear q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  -- projections out of `CheckIn`
  have pd : Primrec fun q : CheckIn => q.1 := Primrec.fst
  have pB : Primrec fun q : CheckIn => q.2.1 := Primrec.fst.comp Primrec.snd
  have pr : Primrec fun q : CheckIn => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have pl : Primrec fun q : CheckIn => q.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have pb : Primrec fun q : CheckIn => q.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  -- innermost: `((q, coef), w)`
  have h₂ : Primrec₂ fun (x : CheckIn × List ℕ) (w : List ℕ) =>
      !(shiftEqB x.1.1 x.1.2.2.1 x.1.2.2.2.1 x.2 w) || memberBelow x.1.1 x.1.2.1 x.1.2.2.2.2 w :=
    (Primrec.or.comp
      (Primrec.not.comp
        (primrec_shiftEqB_comp (pd.comp (Primrec.fst.comp Primrec.fst))
          (pr.comp (Primrec.fst.comp Primrec.fst)) (pl.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (primrec_memberBelow.comp ((pd.comp (Primrec.fst.comp Primrec.fst)).pair
        ((pB.comp (Primrec.fst.comp Primrec.fst)).pair
          ((pb.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))))).to₂
  have h₁ : Primrec₂ fun (q : CheckIn) (coef : List ℕ) =>
      (box q.2.1 q.1).all fun w =>
        !(shiftEqB q.1 q.2.2.1 q.2.2.2.1 coef w) || memberBelow q.1 q.2.1 q.2.2.2.2 w :=
    (primrec_list_all (primrec_box.comp (pB.comp Primrec.fst) (pd.comp Primrec.fst)) h₂).to₂
  exact (primrec_list_all
    (primrec_box.comp pB (Primrec.list_length.comp (Primrec.snd.comp pl))) h₁).of_eq fun _ => rfl

theorem primrec_capAt :
    Primrec fun q : List ℤ × (List ℕ × List (List ℕ)) × ℕ => capAt q.1 q.2.1 q.2.2 := by
  have hri : Primrec fun q : List ℤ × (List ℕ × List (List ℕ)) × ℕ => q.1.getD q.2.2 0 :=
    (Primrec.list_getD 0).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hsum : Primrec fun q : List ℤ × (List ℕ × List (List ℕ)) × ℕ =>
      (q.2.1.2.map fun p => p.getD q.2.2 0).sum :=
    primrec_list_sum_map (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      ((Primrec.list_getD 0).comp Primrec.snd
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
  exact (Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          ((Primrec.list_getD 0).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
            (Primrec.snd.comp Primrec.snd))
          (primrec_int_toNat.comp hri))
        (primrec_int_negToNat.comp hri))
      (Primrec.const 1))
    hsum).of_eq fun _ => rfl

theorem primrec_stateBound :
    Primrec fun q : ℕ × List ℤ × (List ℕ × List (List ℕ)) => stateBound q.1 q.2.1 q.2.2 := by
  have hg : Primrec₂ fun (q : ℕ × List ℤ × (List ℕ × List (List ℕ))) (i : ℕ) =>
      2 * capAt q.2.1 q.2.2 i + 2 :=
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (primrec_capAt.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))))
      (Primrec.const 2)).to₂
  exact (primrec_list_prod_map (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _ => rfl

theorem primrec_rhsStateBound :
    Primrec₂ fun (d : ℕ) (b : List (List ℕ × List (List ℕ))) => rhsStateBound d b :=
  (primrec_list_sum_map Primrec.snd
    (primrec_stateBound.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.const []).pair Primrec.snd))).to₂).of_eq fun _ => rfl

/-- Domain of the decider: `(d, r, a, b)`, as in `InclShiftDecider`. -/
abbrev DeciderIn := ℕ × List ℤ × List (List ℕ × List (List ℕ)) × List (List ℕ × List (List ℕ))

theorem primrec_bound :
    Primrec fun q : ℕ × List ℤ × (List ℕ × List (List ℕ)) × List (List ℕ × List (List ℕ)) =>
      bound q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  (primrec_nat_pow.comp (Primrec.const 2)
    (Primrec.nat_mul.comp
      (primrec_stateBound.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
      (primrec_nat_pow.comp (Primrec.const 2)
        (primrec_rhsStateBound.comp Primrec.fst
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))).of_eq fun _ => rfl

theorem primrec_inclShiftSearch :
    Primrec fun q : DeciderIn => inclShiftSearch q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have pd : Primrec fun x : DeciderIn × (List ℕ × List (List ℕ)) => x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have pr : Primrec fun x : DeciderIn × (List ℕ × List (List ℕ)) => x.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have pb : Primrec fun x : DeciderIn × (List ℕ × List (List ℕ)) => x.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hg : Primrec₂ fun (q : DeciderIn) (l : List ℕ × List (List ℕ)) =>
      checkLinear q.1 (bound q.1 q.2.1 l q.2.2.2) q.2.1 l q.2.2.2 :=
    (primrec_checkLinear.comp (pd.pair
      ((primrec_bound.comp (pd.pair (pr.pair (Primrec.snd.pair pb)))).pair
        (pr.pair (Primrec.snd.pair pb))))).to₂
  exact (primrec_list_all (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hg).of_eq
    fun _ => rfl

theorem computable_inclShiftSearch :
    Computable fun q : DeciderIn => inclShiftSearch q.1 q.2.1 q.2.2.1 q.2.2.2 :=
  primrec_inclShiftSearch.to_comp

end Primrec

/-! ## List-level specifications -/

theorem shift_coord (x w : ℕ) (z : ℤ) : x + z.toNat = w + (-z).toNat ↔ (x : ℤ) + z = w := by
  have h := Int.toNat_sub_toNat_neg z
  omega

theorem shiftEqB_iff (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ)) (coef w : List ℕ) :
    shiftEqB d r l coef w = true ↔
      ∀ i < d, ((l.1.getD i 0 + combo l.2 coef i : ℕ) : ℤ) + r.getD i 0 = w.getD i 0 := by
  simp only [shiftEqB, lhsShift, rhsShift, decide_eq_true_eq, List.map_inj_left, List.mem_range,
    shift_coord]

theorem linEqB_iff (d : ℕ) (l : List ℕ × List (List ℕ)) (μ w : List ℕ) :
    linEqB d l μ w = true ↔ ∀ i < d, l.1.getD i 0 + combo l.2 μ i = w.getD i 0 := by
  simp only [linEqB, evalAt, trunc, decide_eq_true_eq, List.map_inj_left, List.mem_range]

theorem memberBelow_iff (d B : ℕ) (b : List (List ℕ × List (List ℕ))) (w : List ℕ) :
    memberBelow d B b w = true ↔ ∃ l ∈ b, ∃ μ ∈ box B l.2.length, linEqB d l μ w = true := by
  simp only [memberBelow, List.any_eq_true]

theorem checkLinear_iff (d B : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) :
    checkLinear d B r l b = true ↔
      ∀ coef ∈ box B l.2.length, ∀ w ∈ box B d,
        shiftEqB d r l coef w = true → memberBelow d B b w = true := by
  simp only [checkLinear, List.all_eq_true]
  refine forall₂_congr fun coef _ => forall₂_congr fun w _ => ?_
  cases shiftEqB d r l coef w <;> cases memberBelow d B b w <;> simp

theorem inclShiftSearch_iff (d : ℕ) (r : List ℤ) (a b : List (List ℕ × List (List ℕ))) :
    inclShiftSearch d r a b = true ↔ ∀ l ∈ a, checkLinear d (bound d r l b) r l b = true := by
  simp only [inclShiftSearch, List.all_eq_true]

theorem bound_pos (d : ℕ) (r : List ℤ) (l : List ℕ × List (List ℕ))
    (b : List (List ℕ × List (List ℕ))) : 0 < bound d r l b :=
  Nat.two_pow_pos _

end Search

end BvasReach
