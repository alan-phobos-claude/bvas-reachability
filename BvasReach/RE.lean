import BvasReach.Basic

namespace BvasReach

open BranchingVAS

namespace REConstruction

abbrev VecCode := List ℤ
abbrev Rows := List VecCode
abbrev Raw := ℕ × Rows × Rows × Rows × VecCode

def pack (p : Input) : Raw :=
  (p.1, p.2.1.1.map List.ofFn, p.2.1.unaryRules.map List.ofFn,
    p.2.1.binaryRules.map List.ofFn, List.ofFn p.2.2)

def normalize (d : ℕ) (v : VecCode) : VecCode :=
  (List.range d).map fun i => v.getD i 0

def addCode (d : ℕ) (u v : VecCode) : VecCode :=
  (List.range d).map fun i => u.getD i 0 + v.getD i 0

def nonneg (v : VecCode) : Bool :=
  v.all fun z => decide (0 ≤ z)

def seeds (q : Raw) : Rows :=
  (q.2.1.map (normalize q.1)).filter nonneg

def extendRows (d : ℕ) (s rules : Rows) (f : VecCode → VecCode) : Rows :=
  s.flatMap fun v => rules.map (addCode d (f v))

def step (q : Raw) (s : Rows) : Rows :=
  s ++ (extendRows q.1 s q.2.2.1 id ++
    s.flatMap (fun u => extendRows q.1 s q.2.2.2.1 (addCode q.1 u))).filter nonneg

def layer (q : Raw) : ℕ → Rows
  | 0 => seeds q
  | n + 1 => step q (layer q n)

def accepts (q : Raw) (n : ℕ) : Bool :=
  decide (normalize q.1 q.2.2.2.2 ∈ layer q n)

private theorem normalize_code {d : ℕ} (v : Fin d → ℤ) :
    normalize d (List.ofFn v) = List.ofFn v := by
  unfold normalize
  rw [← ofFn_vecOfList, vecOfList_ofFn]

private theorem add_spec (d : ℕ) (a b : VecCode) :
    addCode d a b = List.ofFn (vecOfList d a + vecOfList d b) := by
  unfold addCode
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

private theorem nonneg_code {d : ℕ} (v : Fin d → ℤ) :
    nonneg (List.ofFn v) = true ↔ 0 ≤ v := by
  simp only [nonneg, List.all_eq_true, decide_eq_true_eq, List.mem_ofFn]
  constructor
  · intro h i
    exact h (v i) ⟨i, rfl⟩
  · rintro h _ ⟨i, rfl⟩
    exact h i

/- Only packed inputs need a semantic interpretation. The rules in these
   two membership tests are actual vectors; the premise rows can be arbitrary. -/
private theorem mem_initial {p : Input} {w : VecCode} :
    w ∈ layer (pack p) 0 ↔
      (∃ v ∈ p.2.1.1, List.ofFn v = w) ∧ nonneg w = true := by
  simp only [layer, seeds, pack, List.map_map, Function.comp_def, normalize_code,
    List.mem_filter, List.mem_map]

private theorem mem_next {p : Input} {s : Rows} {w : VecCode} :
    w ∈ step (pack p) s ↔ w ∈ s ∨
      (((∃ a ∈ s, ∃ r ∈ p.2.1.unaryRules, List.ofFn (vecOfList p.1 a + r) = w) ∨
        (∃ a ∈ s, ∃ b ∈ s, ∃ r ∈ p.2.1.binaryRules,
          List.ofFn (vecOfList p.1 a + vecOfList p.1 b + r) = w)) ∧ nonneg w = true) := by
  simp only [step, extendRows, pack, List.map_map, Function.comp_def, id]
  simp only [List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map,
    add_spec, vecOfList_ofFn]

private theorem advance {q : Raw} {m n : ℕ} {w : VecCode}
    (hmn : m ≤ n) (hw : w ∈ layer q m) : w ∈ layer q n := by
  induction hmn with
  | refl => exact hw
  | step _ ih => exact List.mem_append.mpr (Or.inl ih)

private theorem sound (p : Input) {n : ℕ} {w : VecCode}
    (h : w ∈ layer (pack p) n) : p.2.1.Reachable (vecOfList p.1 w) := by
  induction n generalizing w with
  | zero =>
    obtain ⟨⟨v, hv, rfl⟩, hc⟩ := (mem_initial (p := p)).mp h
    rw [vecOfList_ofFn]
    exact .base hv ((nonneg_code _).mp hc)
  | succ n ih =>
    rcases (mem_next (p := p)).mp h with old | ⟨newMem, hc⟩
    · exact ih old
    · rcases newMem with ⟨a, ha, r, hr, rfl⟩ | ⟨a, ha, b, hb, r, hr, rfl⟩
      · rw [vecOfList_ofFn]
        exact .unary (ih ha) hr ((nonneg_code _).mp hc) rfl
      · rw [vecOfList_ofFn]
        exact .binary (ih ha) (ih hb) hr ((nonneg_code _).mp hc) rfl

private theorem complete (p : Input) {v : Fin p.1 → ℤ} (h : p.2.1.Reachable v) :
    ∃ n, List.ofFn v ∈ layer (pack p) n := by
  induction h with
  | @base v hv hc =>
    exact ⟨0, (mem_initial (p := p)).mpr ⟨⟨v, hv, rfl⟩, (nonneg_code v).mpr hc⟩⟩
  | @unary v r w _ hr hc hw ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, (mem_next (p := p)).mpr (.inr
      ⟨.inl ⟨_, hn, r, hr, ?_⟩, (nonneg_code w).mpr hc⟩)⟩
    simp only [vecOfList_ofFn, hw]
  | @binary u v r w _ _ hr hc hw ihu ihv =>
    obtain ⟨m, hm⟩ := ihu
    obtain ⟨n, hn⟩ := ihv
    refine ⟨max m n + 1, (mem_next (p := p)).mpr (.inr
      ⟨.inr ⟨_, advance (le_max_left m n) hm, _, advance (le_max_right m n) hn,
        r, hr, ?_⟩, (nonneg_code w).mpr hc⟩)⟩
    simp only [vecOfList_ofFn, hw]

private theorem accepts_spec (p : Input) :
    (∃ n, accepts (pack p) n = true) ↔ Reach p := by
  have test (n : ℕ) : accepts (pack p) n = true ↔ List.ofFn p.2.2 ∈ layer (pack p) n := by
    change decide (normalize p.1 (List.ofFn p.2.2) ∈ layer (pack p) n) = true ↔ _
    rw [normalize_code, decide_eq_true_eq]
  simp only [test]
  refine ⟨?_, complete p⟩
  rintro ⟨n, hn⟩
  simpa only [Reach, vecOfList_ofFn] using sound p hn

open Primrec

private theorem pr_pack : Primrec pack := by
  apply Primrec.encode_iff.mp
  exact (Primrec.encode : Primrec (Encodable.encode : Input → ℕ))

/- Split an integer code into two natural accounts whose difference is
   twice the integer. Accounts add componentwise without a sign split. -/
private theorem code_nat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := rfl
private theorem code_neg (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl

private theorem pr_sign : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  have he : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 0) :=
    Primrec.eq.comp (nat_mod.comp Primrec.encode (const 2)) (const 0)
  refine he.of_eq fun z => ?_
  cases z <;> simp only [code_nat, code_neg] <;>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega

private def balance (z : ℤ) : ℕ × ℕ :=
  if 0 ≤ z then (Encodable.encode z, 0) else (0, Encodable.encode z + 1)

private theorem pr_balance : Primrec balance :=
  Primrec.ite pr_sign (Primrec.encode.pair (const 0))
    ((const 0).pair (Primrec.succ.comp Primrec.encode))

private theorem balance_spec (z : ℤ) :
    ((balance z).1 : ℤ) - (balance z).2 = 2 * z := by
  cases z <;> simp only [balance, code_nat, code_neg] <;> split_ifs <;>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at * <;> push_cast <;> omega

private theorem encode_difference (z : ℤ) (p n : ℕ) (h : (p : ℤ) - n = 2 * z) :
    p - n + (n - p - 1) = Encodable.encode z := by
  cases z <;> simp only [code_nat, code_neg] <;>
    simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at h <;> omega

private theorem pr_int_add : Primrec₂ (fun a b : ℤ => a + b) := by
  have combine : Primrec₂ (fun p n : ℕ => p - n + (n - p - 1)) :=
    (nat_add.comp (nat_sub.comp fst snd) (nat_sub.comp (nat_sub.comp snd fst) (const 1))).to₂
  have total {f : ℤ → ℕ} (hf : Primrec f) : Primrec₂ (fun a b => f a + f b) :=
    nat_add.comp₂ (hf.comp₂ .left) (hf.comp₂ .right)
  apply Primrec₂.encode_iff.mp
  refine (combine.comp₂ (total (fst.comp pr_balance)) (total (snd.comp pr_balance))).of_eq ?_
  intro a b
  apply encode_difference
  simp only [Nat.cast_add]
  have ha := balance_spec a
  have hb := balance_spec b
  omega

private theorem pr_filter : Primrec (List.filter nonneg) := by
  have h : PrimrecPred (fun v : VecCode => nonneg v = true) :=
    -- CHECK: PrimrecPred.forall_mem_list
    pr_sign.forall_mem_list.of_eq fun v => by simp [nonneg, List.all_eq_true]
  -- CHECK: Primrec.listFilter
  simpa using Primrec.listFilter h

private theorem pr_normalize : Primrec₂ normalize :=
  primrec_ofFn_vecOfList.of_eq fun d v => ofFn_vecOfList d v

private theorem pr_addCode {α : Type*} [Primcodable α] {d : α → ℕ} {u v : α → VecCode}
    (hd : Primrec d) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun a => addCode (d a) (u a) (v a)) :=
  list_map (list_range.comp hd) (pr_int_add.comp₂
    ((list_getD (0 : ℤ)).comp₂ (hu.comp₂ .left) .right)
    ((list_getD (0 : ℤ)).comp₂ (hv.comp₂ .left) .right))

private theorem pr_extend {α : Type*} [Primcodable α] {d : α → ℕ} {s rules : α → Rows}
    {f : α → VecCode → VecCode} (hd : Primrec d) (hs : Primrec s) (hr : Primrec rules)
    (hf : Primrec₂ f) : Primrec (fun a => extendRows (d a) (s a) (rules a) (f a)) := by
  unfold extendRows
  refine list_flatMap hs ?_
  exact (list_map (hr.comp fst) (pr_addCode (hd.comp (fst.comp fst))
    (hf.comp (fst.comp fst) (snd.comp fst)) snd).to₂).to₂

private theorem pr_seeds : Primrec seeds :=
  pr_filter.comp (list_map (fst.comp snd) (pr_normalize.comp₂ (fst.comp₂ .left) .right))

private theorem pr_step : Primrec₂ step := by
  have dim : Primrec (fun x : Raw × Rows => x.1.1) := fst.comp fst
  have ur : Primrec (fun q : Raw => q.2.2.1) := fst.comp (snd.comp snd)
  have br : Primrec (fun q : Raw => q.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  change Primrec (fun x : Raw × Rows => step x.1 x.2)
  unfold step
  refine list_append.comp snd (pr_filter.comp (list_append.comp ?_ ?_))
  · exact pr_extend dim snd (ur.comp fst) Primrec₂.right
  · refine list_flatMap snd ?_
    exact (pr_extend (dim.comp fst) (snd.comp fst) (br.comp (fst.comp fst))
      (pr_addCode (dim.comp (fst.comp fst)) (snd.comp fst) snd).to₂).to₂

private theorem pr_layer : Primrec₂ layer := by
  have hs : Primrec₂ (fun q : Raw => fun x : ℕ × Rows => step q x.2) :=
    pr_step.comp₂ .left (snd.comp₂ .right)
  refine (nat_rec pr_seeds hs).of_eq fun q n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step q) ih

private theorem pr_accepts : Primrec₂ accepts := by
  have target : Primrec (fun q : Raw => normalize q.1 q.2.2.2.2) :=
    pr_normalize.comp fst (snd.comp (snd.comp (snd.comp snd)))
  have mem : PrimrecRel (fun (l : Rows) (v : VecCode) => v ∈ l) :=
    -- CHECK: PrimrecRel.exists_mem_list
    (Primrec.eq (α := VecCode)).exists_mem_list.of_eq fun l v => by simp
  change Primrec (fun x : Raw × ℕ => decide (normalize x.1.1 x.1.2.2.2.2 ∈ layer x.1 x.2))
  exact (mem.comp pr_layer (target.comp fst)).decide

end REConstruction

open REConstruction in
theorem reach_re : REPred Reach := by
  have hf : Computable₂ (fun p n => accepts (pack p) n) :=
    (pr_accepts.comp₂ (pr_pack.comp₂ .left) .right).to_comp
  refine (Partrec.dom_re (Partrec.rfind hf.partrec₂)).of_eq fun p => ?_
  rw [← accepts_spec p, Nat.rfind_dom]
  exact exists_congr fun _ =>
    ⟨fun h => (Part.mem_some_iff.mp h.1).symm,
     fun h => ⟨Part.mem_some_iff.mpr h.symm, fun {_} _ => trivial⟩⟩

end BvasReach
