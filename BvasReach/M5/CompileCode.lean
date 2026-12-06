import BvasReach.M5.Control
import BvasReach.M5.FormulaCode
import Mathlib.Computability.Partrec

namespace BvasReach.M5
open BranchingVAS

/-- M5.6: the raw tuple used by the supplied dependent-instance encoding. -/
abbrev Raw := ℕ × List (List ℤ) × List (List ℤ) × List (List ℤ) × List ℤ

def denseRow {d : ℕ} (x : Row d) : List ℤ :=
  (List.range d).map fun i => if h : i < d then x ⟨i,h⟩ else 0

def rawDim (s : Sequent) := controlDim (banks (logic s))

def rawLeaves (s : Sequent) := emitLeaves (banks (logic s)) denseRow
def rawUnary (s : Sequent) := emitUnary (banks (logic s)) denseRow
def rawBinary (s : Sequent) := emitBinary (banks (logic s)) denseRow
def rawTarget (s : Sequent) :=
  let P := banks (logic s)
  denseRow (packedRow P P.root false P.goal)

def rawReduce (s : Sequent) : Raw :=
  (rawDim s, rawLeaves s, rawUnary s, rawBinary s, rawTarget s)

def readRaw (r : Raw) : Instance :=
  let d := r.1
  ⟨d, Bvas.mk (r.2.1.map (vecOfList d)) (r.2.2.1.map (vecOfList d))
      (r.2.2.2.1.map (vecOfList d)), vecOfList d r.2.2.2.2⟩

theorem denseRow_length {d} (x : Row d) : (denseRow x).length = d := by
  simp [denseRow]

theorem denseRow_read {d} (x : Row d) : vecOfList d (denseRow x) = x := by
  have h : denseRow x = List.ofFn x := by
    rw [denseRow, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    apply congrArg (fun f : Fin d → ℤ => (List.finRange d).map f)
    funext i
    change (if hi : i.val < d then x ⟨i.val, hi⟩ else 0) = x i
    rw [dif_pos i.isLt]
  rw [h, vecOfList_ofFn]

theorem raw_lengths (s : Sequent) :
    ∀ l ∈ rawLeaves s ++ rawUnary s ++ rawBinary s ++ [rawTarget s], l.length = rawDim s := by
  simp only [rawLeaves, rawUnary, rawBinary, rawTarget, rawDim, emitLeaves, emitUnary,
    emitBinary, List.forall_mem_append, List.forall_mem_map] <;> simp [denseRow_length]

theorem raw_leaves_eq (s : Sequent) :
    (rawLeaves s).map (vecOfList (rawDim s)) = (reduce s).2.1.1 := by
  let P := banks (logic s)
  change (emitLeaves P denseRow).map (vecOfList (controlDim P)) = emitLeaves P id
  simp only [emitLeaves, List.map_map, Function.comp_def, denseRow_read, id]

theorem raw_unary_eq (s : Sequent) :
    (rawUnary s).map (vecOfList (rawDim s)) = (reduce s).2.1.unaryRules := by
  let P := banks (logic s)
  change (emitUnary P denseRow).map (vecOfList (controlDim P)) = emitUnary P id
  simp only [emitUnary, List.map_append, List.map_map, Function.comp_def, denseRow_read, id]

theorem raw_binary_eq (s : Sequent) :
    (rawBinary s).map (vecOfList (rawDim s)) = (reduce s).2.1.binaryRules := by
  let P := banks (logic s)
  change (emitBinary P denseRow).map (vecOfList (controlDim P)) = emitBinary P id
  simp only [emitBinary, List.map_map, Function.comp_def, denseRow_read, id]

theorem raw_target_eq (s : Sequent) :
    vecOfList (rawDim s) (rawTarget s) = (reduce s).2.2 := by
  let P := banks (logic s)
  exact denseRow_read (packedRow P P.root false P.goal)

theorem raw_correct (s : Sequent) : readRaw (rawReduce s) = reduce s := by
  change (⟨rawDim s,
    Bvas.mk ((rawLeaves s).map (vecOfList (rawDim s)))
      ((rawUnary s).map (vecOfList (rawDim s)))
      ((rawBinary s).map (vecOfList (rawDim s))),
    vecOfList (rawDim s) (rawTarget s)⟩ : Instance) = reduce s
  rw [raw_leaves_eq s, raw_unary_eq s, raw_binary_eq s, raw_target_eq s]
  rfl

/-- M5.6: course-of-values table on codes; the already filled entries are in increasing
code order. This helper returns codes, so it needs no instance for a dependent row. -/
def subCodeEntry (prev : List (List ℕ)) (n : ℕ) : List ℕ :=
  let k := (n-2)/6
  if n < 2 then [n] else
    match (n-2)%6 with
    | 0 | 1 => [n]
    | 2 | 3 => n :: (prev.getD (Nat.unpair k).1 [] ++ prev.getD (Nat.unpair k).2 [])
    | _ => n :: prev.getD k []

def subCodeTable : ℕ → List (List ℕ)
  | 0 => []
  | n+1 =>
    let prev := subCodeTable n
    prev ++ [subCodeEntry prev n]

private theorem cb_length (n : ℕ) : (subCodeTable n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [subCodeTable, ih]

private theorem cb_slot (i n : ℕ) (h : i < n) :
    (subCodeTable n).getD i [] = subCodeEntry (subCodeTable i) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (subCodeTable n ++ [subCodeEntry (subCodeTable n) n]).getD i [] = _
    by_cases e : i = n
    · subst i
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (cb_length n).le]
      simp [cb_length]
    · have hi : i < n := by omega
      have hl : i < (subCodeTable n).length := by simpa only [cb_length] using hi
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hl] using ih hi

private def cb_cases (p : List (List ℕ)) (n k t : ℕ) : List ℕ :=
  if t < 2 then [n]
  else if t < 4 then n :: (p.getD (Nat.unpair k).1 [] ++ p.getD (Nat.unpair k).2 [])
  else n :: p.getD k []

private theorem cb_entry_view (p : List (List ℕ)) (n : ℕ) :
    subCodeEntry p n =
      if n < 2 then [n] else cb_cases p n ((n-2)/6) ((n-2)%6) := by
  by_cases hn : n < 2
  · simp [subCodeEntry, hn]
  · simp only [subCodeEntry, if_neg hn]
    generalize (n-2)%6 = t
    rcases t with _ | (_ | (_ | (_ | t))) <;> simp (disch := omega) [cb_cases] <;> intro h <;> omega

private theorem cb_tagged (p : List (List ℕ)) (k t : ℕ) (ht : t < 6) :
    subCodeEntry p (2 + 6*k + t) = cb_cases p (2 + 6*k + t) k t := by
  have hn : ¬ 2 + 6*k + t < 2 := by omega
  have hk : (2 + 6*k + t - 2) / 6 = k := by omega
  have hr : (2 + 6*k + t - 2) % 6 = t := by omega
  rw [cb_entry_view, if_neg hn, hk, hr]

private theorem cb_binary (i j t : ℕ) (h₂ : 2 ≤ t) (h₄ : t < 4) :
    let n := 2 + 6 * Nat.pair i j + t
    subCodeEntry (subCodeTable n) n =
      n :: (subCodeEntry (subCodeTable i) i ++ subCodeEntry (subCodeTable j) j) := by
  let n := 2 + 6 * Nat.pair i j + t
  change subCodeEntry (subCodeTable n) n = n :: _
  have hi : i < n := by
    have := Nat.left_le_pair i j
    dsimp only [n]
    omega
  have hj : j < n := by
    have := Nat.right_le_pair i j
    dsimp only [n]
    omega
  calc
    _ = cb_cases (subCodeTable n) n (Nat.pair i j) t :=
      cb_tagged _ _ _ (by omega)
    _ = _ := by
      simp only [cb_cases, if_neg (by omega : ¬ t < 2), if_pos h₄,
        Nat.unpair_pair, cb_slot i n hi, cb_slot j n hj]

private theorem cb_unary (i t : ℕ) (h₄ : 4 ≤ t) (h₆ : t < 6) :
    let n := 2 + 6*i + t
    subCodeEntry (subCodeTable n) n = n :: subCodeEntry (subCodeTable i) i := by
  let n := 2 + 6*i + t
  change subCodeEntry (subCodeTable n) n = n :: _
  have hi : i < n := by dsimp only [n]; omega
  calc
    _ = cb_cases (subCodeTable n) n i t := cb_tagged _ _ _ h₆
    _ = _ := by
      simp only [cb_cases, if_neg (by omega : ¬ t < 2),
        if_neg (by omega : ¬ t < 4), cb_slot i n hi]

theorem subCodeTable_spec (a : Formula) :
    (subCodeTable (a.code+1)).getD a.code [] = a.subs.map Formula.code := by
  rw [cb_slot a.code (a.code+1) (by omega)]
  induction a with
  | one => rfl
  | bot => rfl
  | atom p b =>
    cases b
    · exact (cb_tagged _ p 0 (by decide)).trans (by rfl)
    · exact (cb_tagged _ p 1 (by decide)).trans (by rfl)
  | tens a b ia ib =>
    simpa only [Formula.code, Formula.subs, List.map_cons, List.map_append, ia, ib]
      using cb_binary a.code b.code 2 (by decide) (by decide)
  | parr a b ia ib =>
    simpa only [Formula.code, Formula.subs, List.map_cons, List.map_append, ia, ib]
      using cb_binary a.code b.code 3 (by decide) (by decide)
  | bang a ia =>
    simpa only [Formula.code, Formula.subs, List.map_cons, ia]
      using cb_unary a.code 4 (by decide) (by decide)
  | quest a ia =>
    simpa only [Formula.code, Formula.subs, List.map_cons, ia]
      using cb_unary a.code 5 (by decide) (by decide)

private theorem cb_entry_pr :
    Primrec (fun x : ℕ × List (List ℕ) => subCodeEntry x.2 x.1) := by
  let k (x : ℕ × List (List ℕ)) := (x.1 - 2) / 6
  let t (x : ℕ × List (List ℕ)) := (x.1 - 2) % 6
  have hd : Primrec (fun x : ℕ × List (List ℕ) => x.1 - 2) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)
  have hk : Primrec k := Primrec.nat_div.comp hd (Primrec.const 6)
  have ht : Primrec t := Primrec.nat_mod.comp hd (Primrec.const 6)
  have hp := Primrec.unpair.comp hk
  have get (j : ℕ × List (List ℕ) → ℕ) (hj : Primrec j) :
      Primrec (fun x : ℕ × List (List ℕ) => x.2.getD (j x) []) :=
    (Primrec.list_getD ([] : List ℕ)).comp Primrec.snd hj
  have hs : Primrec (fun x : ℕ × List (List ℕ) => [x.1]) :=
    Primrec.list_cons.comp Primrec.fst (Primrec.const [])
  have hc : Primrec (fun x : ℕ × List (List ℕ) => cb_cases x.2 x.1 (k x) (t x)) :=
    Primrec.ite (Primrec.nat_lt.comp ht (Primrec.const 2)) hs
      (Primrec.ite (Primrec.nat_lt.comp ht (Primrec.const 4))
        (Primrec.list_cons.comp Primrec.fst
          (Primrec.list_append.comp (get _ (Primrec.fst.comp hp)) (get _ (Primrec.snd.comp hp))))
        (Primrec.list_cons.comp Primrec.fst (get k hk)))
  have he : Primrec (fun x : ℕ × List (List ℕ) =>
      if x.1 < 2 then [x.1] else cb_cases x.2 x.1 (k x) (t x)) :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.fst (Primrec.const 2)) hs hc
  exact he.of_eq fun x => (cb_entry_view x.2 x.1).symm

theorem primrec_subCodeTable : Primrec subCodeTable := by
  let step (n : ℕ) (p : List (List ℕ)) := p ++ [subCodeEntry p n]
  have hs : Primrec₂ step :=
    (Primrec.list_concat.comp Primrec.snd cb_entry_pr).to₂
  refine (Primrec.nat_rec₁ ([] : List (List ℕ)) hs).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change step n (Nat.rec (motive := fun _ => List (List ℕ)) [] step n) =
      step n (subCodeTable n)
    rw [ih]
private theorem cb_code_pr : Primrec Formula.code := by
  exact Primrec.of_equiv (e := formulaEquiv)

theorem primrec_subs : Primrec Formula.subs := by
  have hr : Primrec Formula.readCode := Primrec.of_equiv_symm (e := formulaEquiv)
  have h : Primrec (fun a : Formula => (subCodeTable (a.code+1)).getD a.code []) :=
    (Primrec.list_getD ([] : List ℕ)).comp
      (primrec_subCodeTable.comp (Primrec.succ.comp cb_code_pr)) cb_code_pr
  have hm : Primrec (fun a : Formula =>
      ((subCodeTable (a.code+1)).getD a.code []).map Formula.readCode) :=
    Primrec.list_map h (hr.comp₂ Primrec₂.right)
  refine hm.of_eq fun a => ?_
  rw [subCodeTable_spec, List.map_map]
  simp [Function.comp_def, Formula.read_code]
private def cb_mark (seen : Sequent) (a : Formula) : Sequent :=
  bif seen.any (fun b => a == b) then seen else a :: seen

private theorem cb_any_pr :
    Primrec (fun p : Sequent × Formula => p.1.any (fun b => p.2 == b)) := by
  let step (p : Sequent × Formula) (q : Formula × Bool) : Bool := (p.2 == q.1) || q.2
  have hs : Primrec₂ step :=
    (Primrec.or.comp (Primrec.beq.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr (h := step) Primrec.fst (Primrec.const false) hs).of_eq ?_
  intro p
  rcases p with ⟨l, a⟩
  change l.foldr (fun b r => (a == b) || r) false = l.any (fun b => a == b)
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, List.any_cons, ih]

private theorem cb_mark_pr : Primrec (fun p : Sequent × Formula => cb_mark p.1 p.2) :=
  Primrec.cond cb_any_pr Primrec.fst (Primrec.list_cons.comp Primrec.snd Primrec.fst)

-- CHECK: List.eraseDupsBy.loop is the accumulator loop underlying List.eraseDups.
private theorem cb_mark_loop (xs seen : Sequent) :
    (xs.foldl cb_mark seen).reverse =
      List.eraseDupsBy.loop (fun a b : Formula => a == b) xs seen := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons, ih]
    cases h : seen.any (fun b => a == b) <;>
      simp [List.eraseDupsBy.loop, cb_mark, h]

private theorem cb_erase_pr : Primrec (fun xs : Sequent => xs.eraseDups) := by
  have h : Primrec (fun xs : Sequent => xs.foldl cb_mark []) :=
    Primrec.list_foldl Primrec.id (Primrec.const []) (cb_mark_pr.comp₂ Primrec₂.right)
  exact (Primrec.list_reverse.comp h).of_eq fun xs => cb_mark_loop xs []

theorem primrec_table : Primrec table := by
  have h : Primrec (fun s : Sequent => s.flatMap Formula.subs) :=
    Primrec.list_flatMap Primrec.id (primrec_subs.comp₂ Primrec₂.right)
  exact cb_erase_pr.comp h
theorem primrec_questTable : Primrec questTable := by
  have ht : Primrec (fun a : Formula => (a.code - 2) % 6) :=
    Primrec.nat_mod.comp (Primrec.nat_sub.comp cb_code_pr (Primrec.const 2)) (Primrec.const 6)
  have hq : PrimrecPred (fun a : Formula => a.isQuest = true) := by
    refine (Primrec.eq.comp ht (Primrec.const 5)).of_eq ?_
    intro a
    cases a with
    | atom p b => cases b <;> simp [Formula.code, Formula.isQuest] <;> omega
    | _ => simp [Formula.code, Formula.isQuest] <;> omega
  have e : (fun a : Formula => decide (a.isQuest = true)) = Formula.isQuest := by
    funext a
    cases h : a.isQuest <;> simp [h]
  refine ((Primrec.listFilter hq).comp primrec_table).of_eq fun s => ?_
  change (table s).filter (fun a => decide (a.isQuest = true)) = (table s).filter Formula.isQuest
  rw [e]
private theorem cb_interface_rec {f : Sequent → List Sequent}
    {step : Formula × List Sequent → List Sequent} (hs : Primrec step)
    (he : ∀ a l, f (a :: l) = step (a, f l)) : Primrec f := by
  have h : Primrec (fun q : Sequent => q.foldr (fun a r => step (a,r)) (f [])) :=
    Primrec.list_foldr Primrec.id (Primrec.const (f [])) (hs.comp₂ Primrec₂.right)
  refine h.of_eq ?_
  intro q
  induction q with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, ih, he]

theorem primrec_interfaces : Primrec interfaces := by
  have hm : Primrec (fun p : Formula × List Sequent => p.2.map (List.cons p.1)) :=
    Primrec.list_map Primrec.snd
      (Primrec.list_cons.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
  have hb : Primrec (fun p : Formula × List Sequent => p.2 ++ p.2.map (List.cons p.1)) :=
    Primrec.list_append.comp Primrec.snd hm
  apply cb_interface_rec hb
  intro a l
  rfl

-- A small closure calculus. Its indices are ordinary functions on codes.
-- In particular, none of its instances encode Program, or a family of Fin's.
private class cc_P {A B : Type} [Primcodable A] [Primcodable B] (f : A → B) : Prop where
  pf : Primrec f

private theorem cc_cert {A B : Type} [Primcodable A] [Primcodable B]
    (f : A → B) [h : cc_P f] : Primrec f := h.pf

section
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

private instance cc_id : cc_P (fun x : A => x) := ⟨Primrec.id⟩
private instance cc_const (b : B) : cc_P (fun _ : A => b) := ⟨Primrec.const b⟩
private instance cc_fst (f : A → B × C) [h : cc_P f] :
    cc_P (fun x => (f x).1) := ⟨Primrec.fst.comp h.pf⟩
private instance cc_snd (f : A → B × C) [h : cc_P f] :
    cc_P (fun x => (f x).2) := ⟨Primrec.snd.comp h.pf⟩
private instance cc_pair (f : A → B) (g : A → C) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => (f x, g x)) := ⟨h.pf.pair k.pf⟩
private instance cc_cons (f : A → B) (g : A → List B) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => f x :: g x) := ⟨Primrec.list_cons.comp h.pf k.pf⟩

private instance cc_map (l : A → List B) (f : A → B → C)
    [h : cc_P l] [k : cc_P (fun z : A × B => f z.1 z.2)] :
    cc_P (fun x => (l x).map (f x)) := ⟨Primrec.list_map h.pf k.pf.to₂⟩
private instance cc_flat (l : A → List B) (f : A → B → List C)
    [h : cc_P l] [k : cc_P (fun z : A × B => f z.1 z.2)] :
    cc_P (fun x => (l x).flatMap (f x)) := ⟨Primrec.list_flatMap h.pf k.pf.to₂⟩

private instance cc_len (f : A → List B) [h : cc_P f] :
    cc_P (fun x => (f x).length) := ⟨Primrec.list_length.comp h.pf⟩
private instance cc_add (f g : A → ℕ) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => f x + g x) := ⟨Primrec.nat_add.comp h.pf k.pf⟩
private instance cc_mul (f g : A → ℕ) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => f x * g x) := ⟨Primrec.nat_mul.comp h.pf k.pf⟩
private instance cc_sub (f g : A → ℕ) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => f x - g x) := ⟨Primrec.nat_sub.comp h.pf k.pf⟩
private instance cc_div (f g : A → ℕ) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => f x / g x) := ⟨Primrec.nat_div.comp h.pf k.pf⟩
private instance cc_mod (f g : A → ℕ) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => f x % g x) := ⟨Primrec.nat_mod.comp h.pf k.pf⟩
private instance cc_unpair (f : A → ℕ) [h : cc_P f] :
    cc_P (fun x => Nat.unpair (f x)) := ⟨Primrec.unpair.comp h.pf⟩

private instance cc_ifeq [DecidableEq B] (f g : A → B) (u v : A → C)
    [h : cc_P f] [k : cc_P g] [i : cc_P u] [j : cc_P v] :
    cc_P (fun x => if f x = g x then u x else v x) :=
  ⟨Primrec.ite (Primrec.eq.comp h.pf k.pf) i.pf j.pf⟩
private instance cc_iflt (f g : A → ℕ) (u v : A → C)
    [h : cc_P f] [k : cc_P g] [i : cc_P u] [j : cc_P v] :
    cc_P (fun x => if f x < g x then u x else v x) :=
  ⟨Primrec.ite (Primrec.nat_lt.comp h.pf k.pf) i.pf j.pf⟩

-- Fix the BEq used by idxOf at its polymorphic definition, including
-- when B is later instantiated with a product.
private def cc_idx {T : Type} [DecidableEq T] (l : List T) (v : T) := l.idxOf v
private instance cc_pidx [DecidableEq B] (f : A → List B) (g : A → B)
    [h : cc_P f] [k : cc_P g] : cc_P (fun x => cc_idx (f x) (g x)) :=
  ⟨Primrec.list_idxOf.comp k.pf h.pf⟩

private instance cc_code (f : A → Formula) [h : cc_P f] :
    cc_P (fun x => (f x).code) := ⟨(Primrec.of_equiv (e := formulaEquiv)).comp h.pf⟩
private instance cc_read (f : A → ℕ) [h : cc_P f] :
    cc_P (fun x => Formula.readCode (f x)) :=
  ⟨(Primrec.of_equiv_symm (e := formulaEquiv)).comp h.pf⟩
private instance cc_tab (f : A → Sequent) [h : cc_P f] :
    cc_P (fun x => table (f x)) := ⟨primrec_table.comp h.pf⟩
private instance cc_qtab (f : A → Sequent) [h : cc_P f] :
    cc_P (fun x => questTable (f x)) := ⟨primrec_questTable.comp h.pf⟩
private instance cc_us (f : A → Sequent) [h : cc_P f] :
    cc_P (fun x => interfaces (f x)) := ⟨primrec_interfaces.comp h.pf⟩
private instance cc_bfst : cc_P (@Prod.fst B C) := ⟨Primrec.fst⟩
private instance cc_bsnd : cc_P (@Prod.snd B C) := ⟨Primrec.snd⟩
end

private instance cc_btab : cc_P table := ⟨primrec_table⟩
private instance cc_bqtab : cc_P questTable := ⟨primrec_questTable⟩
private instance cc_bus : cc_P interfaces := ⟨primrec_interfaces⟩
private instance cc_bcode : cc_P Formula.code := ⟨Primrec.of_equiv (e := formulaEquiv)⟩
private instance cc_bread : cc_P Formula.readCode := ⟨Primrec.of_equiv_symm (e := formulaEquiv)⟩

-- Payload: principal formula, first and second arguments, list argument.
-- Keeping the principal formula saves a re-encoding in the move emitter.
private abbrev cc_K := ℕ × Formula × Formula × Formula × Sequent

private def cc_enc : LogicBlock → cc_K
  | .start l => (0,.one,.one,.one,l)
  | .repl l c => (1,c,.one,.one,l)
  | .tensor a b => (2,.tens a b,a,b,[])
  | .promo a u => (3,.bang a,a,.one,u)

private def cc_view (n : ℕ) : ℕ × ℕ :=
  if n < 2 then (n,0) else ((n-2)%6+2,(n-2)/6)

private def cc_fb (s : Sequent) (c : Formula) : List cc_K :=
  let v := cc_view c.code
  let a := Formula.readCode (Nat.unpair v.2).1
  let b := Formula.readCode (Nat.unpair v.2).2
  let u := Formula.readCode v.2
  if v.1 = 0 then [(0,.one,.one,.one,[c])]
  else if v.1 = 1 then [(1,c,.one,.one,[])]
  else if v.1 = 2 then []
  else if v.1 = 3 then
    let d := Formula.readCode (2+6*v.2)
    if cc_idx (table s) d < (table s).length then [(0,.one,.one,.one,[c,d])] else []
  else if v.1 = 4 then [(2,c,a,b,[])]
  else if v.1 = 5 then [(1,c,.one,.one,[a,b])]
  else if v.1 = 6 then (interfaces (questTable s)).map fun l => (3,c,u,.one,l)
  else [(1,c,.one,.one,[u]), (1,c,.one,.one,[]), (1,c,.one,.one,[c,c])]

private def cc_blocks (s : Sequent) := (table s).flatMap (cc_fb s)

private theorem cc_vtag (n t : ℕ) (ht : t < 6) :
    cc_view (2+6*n+t) = (t+2,n) := by
  rw [cc_view, if_neg (by omega)]
  apply Prod.ext <;> dsimp <;> omega

private theorem cc_vatom (n : ℕ) : cc_view (2+6*n) = (2,n) :=
  cc_vtag n 0 (by decide)

private theorem cc_readAtom (p : ℕ) : Formula.readCode (2+6*p) = .atom p false :=
  Formula.read_code (.atom p false)

private theorem cc_fb_spec (s : Sequent) (c : Formula) :
    cc_fb s c = (formulaBlocks s c).map cc_enc := by
  cases c with
  | one => rfl
  | bot => rfl
  | atom p b =>
    cases b
    · simp [cc_fb, formulaBlocks, Formula.code, cc_vatom]
    · by_cases h : Formula.atom p false ∈ table s <;>
        simp [cc_fb, formulaBlocks, Formula.code, cc_vtag, cc_readAtom, cc_idx,
          List.idxOf_lt_length_iff, h, cc_enc]
  | tens a b =>
    simp [cc_fb, formulaBlocks, cc_enc, Formula.code, cc_vtag, Formula.read_code]
  | parr a b =>
    simp [cc_fb, formulaBlocks, cc_enc, Formula.code, cc_vtag, Formula.read_code]
  | bang a =>
    simp [cc_fb, formulaBlocks, cc_enc, Formula.code, cc_vtag, Formula.read_code,
      List.map_map, Function.comp_def]
  | quest a =>
    simp [cc_fb, formulaBlocks, cc_enc, Formula.code, cc_vtag, Formula.read_code]

private theorem cc_blocks_spec (s : Sequent) :
    cc_blocks s = (logicBlocks s).map cc_enc := by
  have h : cc_fb s = fun a => (formulaBlocks s a).map cc_enc := funext (cc_fb_spec s)
  simp only [cc_blocks, logicBlocks, List.map_flatMap, h]

set_option synthInstance.maxSize 8192 in
set_option maxHeartbeats 3200000 in
private theorem cc_blocks_pr : Primrec cc_blocks := by
  unfold cc_blocks cc_fb
  dsimp only [cc_view]
  exact cc_cert _

private instance cc_pblocks {A : Type} [Primcodable A] (f : A → Sequent) [h : cc_P f] :
    cc_P (fun x => cc_blocks (f x)) := ⟨cc_blocks_pr.comp h.pf⟩
private instance cc_bblocks : cc_P cc_blocks := ⟨cc_blocks_pr⟩

private def cc_run : cc_K := (0,.one,.one,.one,[])
private def cc_key (n : ℕ) (b : cc_K) : cc_K := (n,b.2)
private def cc_slot : LogicSlot → cc_K
  | .run => cc_run
  | .saved l c => cc_key 1 (cc_enc (.repl l c))
  | .lhs a b => cc_key 2 (cc_enc (.tensor a b))
  | .rhs a b => cc_key 3 (cc_enc (.tensor a b))
  | .both a b => cc_key 4 (cc_enc (.tensor a b))
  | .pre a u => cc_key 5 (cc_enc (.promo a u))
  | .doneP a u => cc_key 6 (cc_enc (.promo a u))

private def cc_slots (b : cc_K) : List cc_K :=
  if b.1 = 0 then [] else if b.1 = 1 then [cc_key 1 b]
  else if b.1 = 2 then [cc_key 2 b, cc_key 3 b, cc_key 4 b]
  else [cc_key 5 b, cc_key 6 b]

private theorem cc_slots_spec (b : LogicBlock) :
    cc_slots (cc_enc b) = b.slots.map cc_slot := by cases b <;> rfl

private def cc_layout (s : Sequent) := cc_run :: (cc_blocks s).flatMap cc_slots

private theorem cc_layout_spec (s : Sequent) :
    cc_layout s = (logicLayout s).map cc_slot := by
  simp only [cc_layout, logicLayout, cc_blocks_spec, List.map_cons, List.flatMap_map,
    List.map_flatMap, cc_slots_spec, cc_slot]

private theorem cc_slots_pr : Primrec cc_slots := by
  unfold cc_slots
  dsimp only [cc_key]
  exact cc_cert _

private theorem cc_layout_pr : Primrec cc_layout :=
  (Primrec.list_cons.comp (Primrec.const cc_run)
    (Primrec.list_flatMap cc_blocks_pr (cc_slots_pr.comp₂ Primrec₂.right))).of_eq
    fun _ => rfl

private instance cc_blayout : cc_P cc_layout := ⟨cc_layout_pr⟩

private def cc_n (s : Sequent) := (logic s).n
private def cc_d (s : Sequent) := (logic s).d
private def cc_bn (s : Sequent) := (banks (logic s)).n
private def cc_bd (s : Sequent) := (banks (logic s)).d

private theorem cc_n_pr : Primrec cc_n := by
  refine (Primrec.list_length.comp cc_layout_pr).of_eq fun s => ?_
  change (cc_layout s).length = (logicLayout s).length
  rw [cc_layout_spec, List.length_map]

section
variable {A : Type} [Primcodable A]
private instance cc_pn (f : A → Sequent) [h : cc_P f] :
    cc_P (fun x => cc_n (f x)) := ⟨cc_n_pr.comp h.pf⟩
private instance cc_pd (f : A → Sequent) [h : cc_P f] : cc_P (fun x => cc_d (f x)) :=
  ⟨Primrec.list_length.comp (primrec_table.comp h.pf)⟩
private instance cc_pbn (f : A → Sequent) [cc_P f] : cc_P (fun x => cc_bn (f x)) := by
  change cc_P (fun x => (cc_n (f x) + 1) * cc_n (f x))
  infer_instance
private instance cc_pbd (f : A → Sequent) [cc_P f] : cc_P (fun x => cc_bd (f x)) := by
  change cc_P (fun x => (cc_n (f x) + 1) * cc_d (f x))
  infer_instance
end

private theorem cc_d_pr : Primrec cc_d :=
  (Primrec.list_length.comp primrec_table).of_eq fun _ => rfl
private theorem cc_bn_pr : Primrec cc_bn :=
  (Primrec.nat_mul.comp (Primrec.nat_add.comp cc_n_pr (Primrec.const 1)) cc_n_pr).of_eq
    fun _ => rfl
private theorem cc_bd_pr : Primrec cc_bd :=
  (Primrec.nat_mul.comp (Primrec.nat_add.comp cc_n_pr (Primrec.const 1)) cc_d_pr).of_eq
    fun _ => rfl
private instance cc_bn' : cc_P cc_n := ⟨cc_n_pr⟩
private instance cc_bd' : cc_P cc_d := ⟨cc_d_pr⟩
private instance cc_bbn : cc_P cc_bn := ⟨cc_bn_pr⟩
private instance cc_bbd : cc_P cc_bd := ⟨cc_bd_pr⟩

theorem primrec_rawDim : Primrec rawDim :=
  (Primrec.nat_add.comp cc_bd_pr (Primrec.nat_mul.comp (Primrec.const 2) cc_bn_pr)).of_eq
    fun _ => rfl

private instance cc_bdim : cc_P rawDim := ⟨primrec_rawDim⟩
private def cc_unslot (k : cc_K) : LogicSlot :=
  let c := k.2.1
  let a := k.2.2.1
  let b := k.2.2.2.1
  let l := k.2.2.2.2
  if k.1 = 0 then .run else if k.1 = 1 then .saved l c
  else if k.1 = 2 then .lhs a b else if k.1 = 3 then .rhs a b
  else if k.1 = 4 then .both a b else if k.1 = 5 then .pre a l else .doneP a l

private theorem cc_slot_inj : Function.Injective cc_slot := by
  have h : Function.LeftInverse cc_unslot cc_slot := by intro v; cases v <;> rfl
  exact h.injective

private theorem cc_index (l : List LogicSlot) (v : LogicSlot) :
    cc_idx (l.map cc_slot) (cc_slot v) = l.idxOf v := by
  unfold cc_idx
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = v
    · subst a
      simp
    · have h' : cc_slot a ≠ cc_slot v := fun e => h (cc_slot_inj e)
      simp [h, h', ih]

private def cc_num (s : Sequent) (k : cc_K) :=
  let i := cc_idx (cc_layout s) k
  if i < (cc_layout s).length then i else 0

private theorem cc_num_spec (s : Sequent) (v : LogicSlot) :
    cc_num s (cc_slot v) = (logicNumber s v).val := by
  simp only [cc_num, logicNumber, cc_layout_spec, List.length_map, cc_index]
  split_ifs <;> rfl

private def cc_state (s : Sequent) (i : ℕ) (v : cc_K) := i * cc_n s + cc_num s v

private theorem cc_state_eq (s : Sequent) {h : ℕ} (i : Fin h) (v : LogicSlot) :
    (blockIndex i (logicNumber s v)).val = cc_state s i.val (cc_slot v) := by
  rw [cc_state, cc_num_spec]
  rfl

section
variable {A : Type} [Primcodable A]
private instance cc_playout (f : A → Sequent) [h : cc_P f] :
    cc_P (fun x => cc_layout (f x)) := ⟨cc_layout_pr.comp h.pf⟩
private instance cc_pstate (s : A → Sequent) (i : A → ℕ) (v : A → cc_K)
    [cc_P s] [cc_P i] [cc_P v] : cc_P (fun x => cc_state (s x) (i x) (v x)) := by
  unfold cc_state cc_num
  infer_instance
private instance cc_range (f : A → ℕ) [h : cc_P f] :
    cc_P (fun x => List.range (f x)) := ⟨Primrec.list_range.comp h.pf⟩
private instance cc_dim (s : A → Sequent) [h : cc_P s] :
    cc_P (fun x => rawDim (s x)) := ⟨primrec_rawDim.comp h.pf⟩
end

private theorem cc_count_pr : Primrec₂ (fun (l : Sequent) (a : Formula) => l.count a) := by
  let step (x : Sequent × Formula) (b : Formula × ℕ) :=
    b.2 + if b.1 = x.2 then 1 else 0
  have hs : Primrec fun z : (Sequent × Formula) × (Formula × ℕ) => step z.1 z.2 := by
    dsimp only [step]
    exact cc_cert _
  have H := Primrec.list_foldr (f := @Prod.fst Sequent Formula)
    (g := fun _ => 0) (h := step) Primrec.fst (Primrec.const 0) hs.to₂
  refine H.to₂.of_eq ?_
  intro l a
  change l.foldr (fun b n => n + if b = a then 1 else 0) 0 = l.count a
  induction l with
  | nil => rfl
  | cons b l ih => by_cases h : b = a <;> simp [List.count_cons, ih, h]

-- Use one signed conversion, at the end of the entry computation.
private def cc_diff (a b : ℕ) : ℤ := (a : ℤ) - (b : ℤ)

private theorem cc_diff_pr : Primrec₂ cc_diff := by
  have hp : Primrec Int.ofNat := by
    apply Primrec.encode_iff.mp
    exact (Primrec.nat_double).of_eq fun _ => rfl
  have hm : Primrec Int.negSucc := by
    apply Primrec.encode_iff.mp
    exact (Primrec.nat_double_succ).of_eq fun _ => rfl
  have H : Primrec fun p : ℕ × ℕ =>
      if p.1 < p.2 then Int.negSucc (p.2 - p.1 - 1) else Int.ofNat (p.1 - p.2) :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
      (hm.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
        (Primrec.const 1))) (hp.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
  refine H.to₂.of_eq ?_
  intro a b
  dsimp only [cc_diff]
  split <;> simp only [Int.negSucc_eq, Int.ofNat_eq_natCast] <;> omega

section
variable {A : Type} [Primcodable A]
private instance cc_pdiff (f g : A → ℕ) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => cc_diff (f x) (g x)) := ⟨cc_diff_pr.comp h.pf k.pf⟩
private instance cc_pcount (l : A → Sequent) (a : A → Formula) [h : cc_P l] [k : cc_P a] :
    cc_P (fun x => (l x).count (a x)) := ⟨cc_count_pr.comp h.pf k.pf⟩
private instance cc_get (l : A → Sequent) (n : A → ℕ) [h : cc_P l] [k : cc_P n] :
    cc_P (fun x => (l x).getD (n x) Formula.one) := ⟨(Primrec.list_getD _).comp h.pf k.pf⟩
end

private def cc_m (s : Sequent) (i : ℕ) (l : Sequent) (j : ℕ) : ℕ :=
  if j < cc_bd s then
    if j / cc_d s = i then
      if j % cc_d s < cc_d s then l.count ((table s).getD (j % cc_d s) .one) else 0
    else 0
  else 0

private def cc_t (s : Sequent) (b : Bool) (q j : ℕ) : ℕ :=
  if j = cc_bd s + (if b then cc_bn s else 0) + q then 1 else 0

private def cc_draw (s : Sequent) (f g : ℕ → ℕ) :=
  (List.range (rawDim s)).map fun j => cc_diff (f j) (g j)

private def cc_pack (s : Sequent) (i q : ℕ) (l : Sequent) :=
  cc_draw s (fun j => cc_m s i l j + cc_t s false q j) (fun _ => 0)

private theorem cc_draw_ok {s : Sequent} {f g : ℕ → ℕ} {x : Row (rawDim s)}
    (h : ∀ j : Fin (rawDim s), cc_diff (f j.val) (g j.val) = x j) :
    cc_draw s f g = denseRow x := by
  apply List.map_congr_left
  intro j hj
  have hj' : j < rawDim s := List.mem_range.mp hj
  change cc_diff (f j) (g j) = (if h : j < rawDim s then x ⟨j,h⟩ else 0)
  rw [dif_pos hj']
  exact h ⟨j,hj'⟩

private theorem cc_cnt_ok (s l : Sequent) (j : Fin (logic s).d) :
    (l.count ((table s).getD j.val .one) : ℤ) = countRow s l j := by
  have h : j.val < (table s).length := j.isLt
  simp [countRow, List.getD_eq_getElem?_getD, h]
  rfl

private theorem cc_m_ok (s l : Sequent) (i : Fin ((logic s).n+1)) (j : Fin (rawDim s)) :
    (cc_m s i.val l j.val : ℤ) =
      dataPart (banks (logic s)) (bankAt (logic s) i (countRow s l)) j := by
  unfold cc_m
  simp only [dataPart, bankAt]
  by_cases h1 : j.val < cc_bd s
  · rw [if_pos h1, dif_pos (show j.val < (banks (logic s)).d from h1)]
    by_cases h2 : j.val / cc_d s = i.val
    · rw [if_pos h2, if_pos (show j.val / (logic s).d = i.val from h2)]
      by_cases h3 : j.val % cc_d s < cc_d s
      · rw [if_pos h3, dif_pos (show j.val % (logic s).d < (logic s).d from h3)]
        all_goals exact cc_cnt_ok s l ⟨j.val % (logic s).d, h3⟩
      · rw [if_neg h3, dif_neg (show ¬ (j.val % (logic s).d < (logic s).d) from h3)]
        all_goals rfl
    · rw [if_neg h2, if_neg (show ¬ (j.val / (logic s).d = i.val) from h2)]
      all_goals rfl
  · rw [if_neg h1, dif_neg (show ¬ (j.val < (banks (logic s)).d) from h1)]
    all_goals rfl

private theorem cc_t_ok (s : Sequent) (b : Bool) (q : Fin (banks (logic s)).n)
    (j : Fin (rawDim s)) :
    (cc_t s b q.val j.val : ℤ) = tokenRow (banks (logic s)) q b j := by
  simp only [cc_t, cc_bd, cc_bn, tokenRow]
  cases b <;> split_ifs <;> rfl

private theorem cc_pack_ok (s l : Sequent) (i : Fin ((logic s).n+1))
    (q : Fin (banks (logic s)).n) :
    cc_pack s i.val q.val l =
      denseRow (packedRow (banks (logic s)) q false (bankAt (logic s) i (countRow s l))) := by
  apply cc_draw_ok
  intro j
  simp only [cc_diff, Nat.cast_add, Nat.cast_zero, sub_zero, cc_m_ok, cc_t_ok,
    packedRow, Pi.add_apply]
  rfl

private theorem cc_pack_ok' (s l : Sequent) (i : Fin ((logic s).n+1)) (v : LogicSlot) :
    cc_pack s i.val (cc_state s i.val (cc_slot v)) l =
      denseRow (packedRow (banks (logic s)) (blockIndex i (logicNumber s v)) false
        (bankAt (logic s) i (countRow s l))) := by
  rw [← cc_state_eq s i v]
  exact cc_pack_ok s l i (blockIndex i (logicNumber s v))

section
variable {A : Type} [Primcodable A]
private instance cc_pm (s : A → Sequent) (i : A → ℕ) (l : A → Sequent) (j : A → ℕ)
    [cc_P s] [cc_P i] [cc_P l] [cc_P j] :
    cc_P (fun x => cc_m (s x) (i x) (l x) (j x)) := by
  unfold cc_m
  infer_instance
private instance cc_pt (s : A → Sequent) (b : Bool) (q j : A → ℕ)
    [cc_P s] [cc_P q] [cc_P j] : cc_P (fun x => cc_t (s x) b (q x) (j x)) := by
  cases b
  · change cc_P (fun x => if j x = cc_bd (s x) + 0 + q x then 1 else 0)
    infer_instance
  · change cc_P (fun x => if j x = cc_bd (s x) + cc_bn (s x) + q x then 1 else 0)
    infer_instance
private instance cc_pdraw (s : A → Sequent) (f g : A → ℕ → ℕ) [cc_P s]
    [cc_P (fun p : A × ℕ => f p.1 p.2)] [cc_P (fun p : A × ℕ => g p.1 p.2)] :
    cc_P (fun x => cc_draw (s x) (f x) (g x)) := by
  constructor
  apply Primrec.list_map (Primrec.list_range.comp (primrec_rawDim.comp (cc_cert s)))
  exact (cc_diff_pr.comp (cc_cert (fun p : A × ℕ => f p.1 p.2))
    (cc_cert (fun p : A × ℕ => g p.1 p.2))).to₂
end

-- Fuse filtering the ops, banking, and mapping the emitter. Both lemmas
-- compare lists, not membership predicates.
private theorem cc_link {X Y : Type} (s : Sequent) (f : cc_K → List Y)
    (g : LogicOp → Option X) (k : X → Y)
    (h : ∀ b : LogicBlock, f (cc_enc b) = (b.ops.filterMap g).map k) :
    (cc_blocks s).flatMap f = ((logicOps s).filterMap g).map k := by
  simp only [cc_blocks_spec, logicOps, List.flatMap_map, List.filterMap_flatMap,
    List.map_flatMap, h]

private theorem cc_levels {X Y : Type} {n : ℕ} (f : ℕ → List Y)
    (g : Fin n → List X) (k : X → Y) (h : ∀ i : Fin n, f i.val = (g i).map k) :
    (List.range n).flatMap f = ((List.finRange n).flatMap g).map k := by
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.flatMap_map, List.map_flatMap, h]

private theorem cc_fuse {X Z Y : Type} (s : Sequent) (n : ℕ) (f : ℕ → cc_K → List Y)
    (g : LogicOp → Option X) (h : Fin n → X → Z) (k : Z → Y)
    (H : ∀ (i : Fin n) (b : LogicBlock),
      f i.val (cc_enc b) = (b.ops.filterMap g).map (fun x => k (h i x))) :
    (List.range n).flatMap (fun i => (cc_blocks s).flatMap (f i)) =
      ((List.finRange n).flatMap fun i => ((logicOps s).filterMap g).map (h i)).map k := by
  apply cc_levels
  intro i
  show (cc_blocks s).flatMap (f i.val) = (((logicOps s).filterMap g).map (h i)).map k
  rw [List.map_map]
  exact cc_link s (f i.val) g (k ∘ h i) (H i)

private theorem cc_ceq {α : Type} {a b : α} {l l' : List α} (h : a = b) (h' : l = l') :
    a :: l = b :: l' := by rw [h, h']

private def cc_leafB (s : Sequent) (i : ℕ) (b : cc_K) : List (List ℤ) :=
  if b.1 = 0 then [cc_pack s i (cc_state s i cc_run) b.2.2.2.2] else []

private def cc_leaves (s : Sequent) :=
  (List.range (cc_n s + 1)).flatMap fun i => (cc_blocks s).flatMap (cc_leafB s i)

set_option synthInstance.maxSize 2048 in
private theorem cc_leaves_pr : Primrec cc_leaves := by
  unfold cc_leaves cc_leafB cc_pack
  exact cc_cert _

theorem primrec_rawLeaves : Primrec rawLeaves := by
  refine cc_leaves_pr.of_eq fun s => ?_
  refine cc_fuse s _ (cc_leafB s) _ _ _ ?_
  intro i b
  cases b with
  | start l => exact cc_ceq (cc_pack_ok' s l i .run) rfl
  | repl l c => rfl
  | tensor a b => rfl
  | promo a u => rfl
private def cc_move (s : Sequent) (i p : ℕ) (l k : Sequent) (q : ℕ) :=
  cc_draw s (fun j => cc_m s i k j + cc_t s true q j)
    (fun j => cc_m s i l j + cc_t s false p j)

private def cc_check (s : Sequent) (p q : ℕ) :=
  cc_draw s (cc_t s true q) (cc_t s false p)

private def cc_commit (s : Sequent) (q : ℕ) :=
  cc_draw s (cc_t s false q) (cc_t s true q)

private theorem cc_md_ok (s k l : Sequent) (i : Fin ((logic s).n+1)) (j : Fin (rawDim s)) :
    (cc_m s i.val k j.val : ℤ) - (cc_m s i.val l j.val : ℤ) =
      dataPart (banks (logic s)) (bankAt (logic s) i (countRow s k - countRow s l)) j := by
  rw [cc_m_ok s k i j, cc_m_ok s l i j]
  simp only [dataPart, bankAt]
  split_ifs <;> first | rfl | simp

private theorem cc_move_ok (s l k : Sequent) (i : Fin ((logic s).n+1))
    (p q : Fin (banks (logic s)).n) :
    cc_move s i.val p.val l k q.val = denseRow (moveRow (banks (logic s)) p
      (bankAt (logic s) i (countRow s k - countRow s l)) q) := by
  apply cc_draw_ok
  intro j
  have e : moveRow (banks (logic s)) p (bankAt (logic s) i (countRow s k - countRow s l)) q j =
      dataPart (banks (logic s)) (bankAt (logic s) i (countRow s k - countRow s l)) j
        + tokenRow (banks (logic s)) q true j - tokenRow (banks (logic s)) p false j := rfl
  rw [e, ← cc_md_ok s k l i j, ← cc_t_ok s true q j, ← cc_t_ok s false p j]
  simp only [cc_diff, Nat.cast_add]
  omega

private theorem cc_move_ok' (s l k : Sequent) (i : Fin ((logic s).n+1)) (p q : LogicSlot) :
    cc_move s i.val (cc_state s i.val (cc_slot p)) l k (cc_state s i.val (cc_slot q)) =
      denseRow (moveRow (banks (logic s)) (blockIndex i (logicNumber s p))
        (bankAt (logic s) i (countRow s k - countRow s l)) (blockIndex i (logicNumber s q))) := by
  rw [← cc_state_eq s i p, ← cc_state_eq s i q]
  exact cc_move_ok s l k i (blockIndex i (logicNumber s p)) (blockIndex i (logicNumber s q))

private theorem cc_check_ok (s : Sequent) (p q : Fin (banks (logic s)).n) :
    cc_check s p.val q.val = denseRow (moveRow (banks (logic s)) p 0 q) := by
  apply cc_draw_ok
  intro j
  have hz : dataPart (banks (logic s)) 0 j = 0 := by
    unfold dataPart
    split <;> rfl
  have e : moveRow (banks (logic s)) p 0 q j =
      dataPart (banks (logic s)) 0 j + tokenRow (banks (logic s)) q true j
        - tokenRow (banks (logic s)) p false j := rfl
  rw [e, hz, Int.zero_add]
  simp only [cc_diff, cc_t_ok]

private theorem cc_check_ok' (s : Sequent) (i : Fin (logic s).n) (p q : LogicSlot) :
    cc_check s (cc_state s (i.val+1) (cc_slot p)) (cc_state s i.val (cc_slot q)) =
      denseRow (moveRow (banks (logic s)) (blockIndex i.succ (logicNumber s p)) 0
        (blockIndex i.castSucc (logicNumber s q))) := by
  have e1 : (blockIndex i.succ (logicNumber s p)).val = cc_state s (i.val+1) (cc_slot p) :=
    cc_state_eq s i.succ p
  have e2 : (blockIndex i.castSucc (logicNumber s q)).val = cc_state s i.val (cc_slot q) :=
    cc_state_eq s i.castSucc q
  rw [← e1, ← e2]
  exact cc_check_ok s (blockIndex i.succ (logicNumber s p)) (blockIndex i.castSucc (logicNumber s q))

private theorem cc_commit_ok (s : Sequent) (q : Fin (banks (logic s)).n) :
    cc_commit s q.val = denseRow (commitRow (banks (logic s)) q) := by
  apply cc_draw_ok
  intro j
  simp only [cc_diff, cc_t_ok, commitRow, Pi.sub_apply]
  rfl

private theorem cc_app3 {α β : Type} (A B C : List β) (k : α → β) (M Ch : List α) (D : List β)
    (hA : A = M.map k) (hB : B = Ch.map k) (hC : C = D) :
    A ++ B ++ C = (M ++ Ch).map k ++ D := by
  rw [hA, hB, hC, List.map_append]

-- (input slot, consumed multiset, produced multiset, output slot)
private def cc_ms (b : cc_K) : List (cc_K × Sequent × Sequent × cc_K) :=
  let c := b.2.1
  let a := b.2.2.1
  let t := b.2.2.2.1
  let l := b.2.2.2.2
  if b.1 = 0 then []
  else if b.1 = 1 then
    [(cc_run,l,[],cc_key 1 b), (cc_key 1 b,[],[c],cc_run)]
  else if b.1 = 2 then
    [(cc_run,[a],[],cc_key 2 b), (cc_run,[t],[],cc_key 3 b),
     (cc_key 4 b,[],[c],cc_run)]
  else [(cc_run,a :: l,[],cc_key 5 b), (cc_key 6 b,[],c :: l,cc_run)]

private def cc_moveB (s : Sequent) (i : ℕ) (b : cc_K) :=
  (cc_ms b).map fun e =>
    cc_move s i (cc_state s i e.1) e.2.1 e.2.2.1 (cc_state s i e.2.2.2)

private def cc_checkB (s : Sequent) (i : ℕ) (b : cc_K) : List (List ℤ) :=
  if b.1 = 3 then
    [cc_check s (cc_state s (i+1) (cc_key 5 b)) (cc_state s i (cc_key 6 b))]
  else []

private def cc_unary (s : Sequent) :=
  ((List.range (cc_n s + 1)).flatMap fun i => (cc_blocks s).flatMap (cc_moveB s i)) ++
  ((List.range (cc_n s)).flatMap fun i => (cc_blocks s).flatMap (cc_checkB s i)) ++
  (List.range (cc_bn s)).map (cc_commit s)

section
variable {A B : Type} [Primcodable A] [Primcodable B]
private instance cc_app (f g : A → List B) [h : cc_P f] [k : cc_P g] :
    cc_P (fun x => f x ++ g x) := ⟨Primrec.list_append.comp h.pf k.pf⟩

set_option synthInstance.maxSize 2048 in
private theorem cc_ms_pr : Primrec cc_ms := by
  unfold cc_ms
  dsimp only [cc_key]
  exact cc_cert _
private instance cc_pms (f : A → cc_K) [h : cc_P f] :
    cc_P (fun x => cc_ms (f x)) := ⟨cc_ms_pr.comp h.pf⟩
end

private theorem cc_lvl_pr {Y : Type} [Primcodable Y] (n : Sequent → ℕ)
    (F : Sequent × ℕ → cc_K → List Y) (hn : Primrec n)
    (hF : Primrec (fun z : (Sequent × ℕ) × cc_K => F z.1 z.2)) :
    Primrec (fun s => (List.range (n s)).flatMap fun i => (cc_blocks s).flatMap (F (s, i))) := by
  have hin : Primrec (fun p : Sequent × ℕ => (cc_blocks p.1).flatMap (F p)) :=
    Primrec.list_flatMap (cc_blocks_pr.comp Primrec.fst) hF.to₂
  exact Primrec.list_flatMap (Primrec.list_range.comp hn) hin.to₂

set_option synthInstance.maxSize 8192 in
private theorem cc_move_pr : Primrec (fun w : Sequent × ℕ × ℕ × Sequent × Sequent × ℕ =>
    cc_move w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2) := by
  unfold cc_move
  exact cc_cert _

private theorem cc_state_pr :
    Primrec (fun w : Sequent × ℕ × cc_K => cc_state w.1 w.2.1 w.2.2) := cc_cert _

private abbrev cc_Q := ((Sequent × ℕ) × cc_K) × (cc_K × Sequent × Sequent × cc_K)

private theorem cc_moveB_pr :
    Primrec (fun z : (Sequent × ℕ) × cc_K => cc_moveB z.1.1 z.1.2 z.2) := by
  have hS : Primrec (fun q : cc_Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hI : Primrec (fun q : cc_Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hE : Primrec (fun q : cc_Q => q.2) := Primrec.snd
  have hP : Primrec (fun q : cc_Q => cc_state q.1.1.1 q.1.1.2 q.2.1) :=
    cc_state_pr.comp (hS.pair (hI.pair (Primrec.fst.comp hE)))
  have hL : Primrec (fun q : cc_Q => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hE)
  have hK : Primrec (fun q : cc_Q => q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hE))
  have hQ : Primrec (fun q : cc_Q => cc_state q.1.1.1 q.1.1.2 q.2.2.2.2) :=
    cc_state_pr.comp (hS.pair (hI.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hE)))))
  have hel : Primrec (fun q : cc_Q => cc_move q.1.1.1 q.1.1.2 (cc_state q.1.1.1 q.1.1.2 q.2.1)
      q.2.2.1 q.2.2.2.1 (cc_state q.1.1.1 q.1.1.2 q.2.2.2.2)) :=
    (cc_move_pr.comp (hS.pair (hI.pair (hP.pair (hL.pair (hK.pair hQ)))))).of_eq fun _ => rfl
  exact (Primrec.list_map (cc_ms_pr.comp Primrec.snd) hel.to₂).of_eq fun _ => rfl

set_option synthInstance.maxSize 8192 in
private theorem cc_checkB_pr :
    Primrec (fun z : (Sequent × ℕ) × cc_K => cc_checkB z.1.1 z.1.2 z.2) := by
  unfold cc_checkB cc_check
  dsimp only [cc_key]
  exact cc_cert _

private theorem cc_commit_pr : Primrec (fun p : Sequent × ℕ => cc_commit p.1 p.2) := by
  unfold cc_commit
  exact cc_cert _

private theorem cc_unary_pr : Primrec cc_unary := by
  have hA := cc_lvl_pr (fun s => cc_n s + 1) (fun p => cc_moveB p.1 p.2)
    (Primrec.nat_add.comp cc_n_pr (Primrec.const 1)) cc_moveB_pr
  have hB := cc_lvl_pr cc_n (fun p => cc_checkB p.1 p.2) cc_n_pr cc_checkB_pr
  have hC : Primrec (fun s => (List.range (cc_bn s)).map (cc_commit s)) :=
    Primrec.list_map (Primrec.list_range.comp cc_bn_pr) cc_commit_pr.to₂
  exact (Primrec.list_append.comp (Primrec.list_append.comp hA hB) hC).of_eq fun _ => rfl

private theorem cc_bank_moves (P : Program) :
    (banks P).sys.moves =
      ((List.finRange (P.n+1)).flatMap fun i =>
        P.sys.moves.map fun e => (blockIndex i e.1, bankAt P i e.2.1, blockIndex i e.2.2)) ++
      ((List.finRange P.n).flatMap fun i =>
        P.sys.checks.map fun e => (blockIndex i.succ e.1, 0, blockIndex i.castSucc e.2)) := rfl

private theorem cc_finmap {X : Type} {n : ℕ} (f : ℕ → X) (g : Fin n → X)
    (h : ∀ i, f i.val = g i) : (List.range n).map f = (List.finRange n).map g := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun i _ => h i

theorem primrec_rawUnary : Primrec rawUnary := by
  refine cc_unary_pr.of_eq fun s => ?_
  refine cc_app3 _ _ _ _ _ _ _ ?_ ?_ ?_
  · refine cc_fuse s _ (cc_moveB s) _ _ _ ?_
    intro i b
    cases b with
    | start l => rfl
    | repl l c =>
      exact cc_ceq (cc_move_ok' s l [] i .run (.saved l c))
        (cc_ceq (cc_move_ok' s [] [c] i (.saved l c) .run) rfl)
    | tensor a b =>
      exact cc_ceq (cc_move_ok' s [a] [] i .run (.lhs a b))
        (cc_ceq (cc_move_ok' s [b] [] i .run (.rhs a b))
          (cc_ceq (cc_move_ok' s [] [.tens a b] i (.both a b) .run) rfl))
    | promo a u =>
      exact cc_ceq (cc_move_ok' s (a :: u) [] i .run (.pre a u))
        (cc_ceq (cc_move_ok' s [] (.bang a :: u) i (.doneP a u) .run) rfl)
  · refine cc_fuse s _ (cc_checkB s) _ _ _ ?_
    intro i b
    cases b with
    | start l => rfl
    | repl l c => rfl
    | tensor a b => rfl
    | promo a u => exact cc_ceq (cc_check_ok' s i (.pre a u) (.doneP a u)) rfl
  · exact cc_finmap (cc_commit s) _ (cc_commit_ok s)
private def cc_join (s : Sequent) (p r q : ℕ) :=
  cc_draw s (cc_t s true q) (fun j => cc_t s false p j + cc_t s false r j)

private theorem cc_join_ok (s : Sequent) (p r q : Fin (banks (logic s)).n) :
    cc_join s p.val r.val q.val = denseRow (joinRow (banks (logic s)) p r q) := by
  apply cc_draw_ok
  intro j
  have e : joinRow (banks (logic s)) p r q j = tokenRow (banks (logic s)) q true j
      - tokenRow (banks (logic s)) p false j - tokenRow (banks (logic s)) r false j := rfl
  rw [e, ← cc_t_ok s true q j, ← cc_t_ok s false p j, ← cc_t_ok s false r j]
  simp only [cc_diff, Nat.cast_add]
  omega

private theorem cc_join_ok' (s : Sequent) (i : Fin ((logic s).n+1)) (p r q : LogicSlot) :
    cc_join s (cc_state s i.val (cc_slot p)) (cc_state s i.val (cc_slot r))
        (cc_state s i.val (cc_slot q)) =
      denseRow (joinRow (banks (logic s)) (blockIndex i (logicNumber s p))
        (blockIndex i (logicNumber s r)) (blockIndex i (logicNumber s q))) := by
  rw [← cc_state_eq s i p, ← cc_state_eq s i r, ← cc_state_eq s i q]
  exact cc_join_ok s (blockIndex i (logicNumber s p)) (blockIndex i (logicNumber s r))
    (blockIndex i (logicNumber s q))

private def cc_joinB (s : Sequent) (i : ℕ) (b : cc_K) : List (List ℤ) :=
  if b.1 = 2 then
    [cc_join s (cc_state s i (cc_key 2 b)) (cc_state s i (cc_key 3 b))
      (cc_state s i (cc_key 4 b))]
  else []

private def cc_binary (s : Sequent) :=
  (List.range (cc_n s + 1)).flatMap fun i => (cc_blocks s).flatMap (cc_joinB s i)

set_option synthInstance.maxSize 2048 in
private theorem cc_binary_pr : Primrec cc_binary := by
  unfold cc_binary cc_joinB cc_join
  dsimp only [cc_key]
  exact cc_cert _

theorem primrec_rawBinary : Primrec rawBinary := by
  refine cc_binary_pr.of_eq fun s => ?_
  refine cc_fuse s _ (cc_joinB s) _ _ _ ?_
  intro i b
  cases b with
  | start l => rfl
  | repl l c => rfl
  | tensor a b => exact cc_ceq (cc_join_ok' s i (.lhs a b) (.rhs a b) (.both a b)) rfl
  | promo a u => rfl
private def cc_target (s : Sequent) :=
  cc_pack s 0 (cc_state s 0 cc_run) s

private theorem cc_target_pr : Primrec cc_target := by
  unfold cc_target cc_pack
  exact cc_cert _

theorem primrec_rawTarget : Primrec rawTarget := by
  refine cc_target_pr.of_eq fun s => ?_
  change cc_pack s (0 : Fin ((logic s).n+1)).val
      (cc_state s (0 : Fin ((logic s).n+1)).val (cc_slot .run)) s =
    denseRow (packedRow (banks (logic s))
      (blockIndex (0 : Fin ((logic s).n+1)) (logicNumber s .run)) false
      (bankAt (logic s) 0 (countRow s s)))
  exact cc_pack_ok' s s 0 .run

theorem primrec_rawReduce : Primrec rawReduce :=
  primrec_rawDim.pair (primrec_rawLeaves.pair (primrec_rawUnary.pair
    (primrec_rawBinary.pair primrec_rawTarget)))

/-- M5.6: the *re-encoded* output on arbitrary (possibly ragged) raw tuples. -/
def normalizeRaw (r : Raw) : Raw :=
  let norm := fun l => List.ofFn (vecOfList r.1 l)
  (r.1, r.2.1.map norm, r.2.2.1.map norm, r.2.2.2.1.map norm, norm r.2.2.2.2)

theorem primrec_normalizeRaw : Primrec normalizeRaw := by
  have hd : Primrec (fun r : Raw => r.1) := Primrec.fst
  have h₁ : Primrec (fun r : Raw => r.2) := Primrec.snd
  have h₂ : Primrec (fun r : Raw => r.2.2) := Primrec.snd.comp h₁
  have h₃ : Primrec (fun r : Raw => r.2.2.2) := Primrec.snd.comp h₂
  have hn : Primrec₂ (fun (r : Raw) (l : List ℤ) => List.ofFn (vecOfList r.1 l)) :=
    primrec_ofFn_vecOfList.comp₂ (hd.comp₂ Primrec₂.left) Primrec₂.right
  exact hd.pair ((Primrec.list_map (Primrec.fst.comp h₁) hn).pair
    ((Primrec.list_map (Primrec.fst.comp h₂) hn).pair
      ((Primrec.list_map (Primrec.fst.comp h₃) hn).pair
        (primrec_ofFn_vecOfList.comp hd (Primrec.snd.comp h₃)))))

theorem encode_readRaw (r : Raw) :
    Encodable.encode (readRaw r) = Encodable.encode (normalizeRaw r) := by
  rcases r with ⟨d, a, u, b, t⟩
  change Encodable.encode
    ((d, (a.map (vecOfList d)).map List.ofFn, (u.map (vecOfList d)).map List.ofFn,
      (b.map (vecOfList d)).map List.ofFn, List.ofFn (vecOfList d t)) : Raw) =
    Encodable.encode (normalizeRaw (d, a, u, b, t))
  simp only [normalizeRaw, List.map_map, Function.comp_def]

theorem primrec_readRaw : Primrec readRaw := by
  apply (Primrec.encode_iff (f := readRaw)).mp
  exact (Primrec.encode_iff.mpr primrec_normalizeRaw).of_eq
    (fun r => (encode_readRaw r).symm)

theorem computable_reduce : Computable reduce := by
  have h : Primrec (fun s => readRaw (rawReduce s)) := primrec_readRaw.comp primrec_rawReduce
  exact (h.of_eq raw_correct).to_comp

end BvasReach.M5
