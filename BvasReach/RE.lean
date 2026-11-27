import BvasReach.Basic

/-!
Reachability is recursively enumerable, uniformly in the dimension.

The computation uses cumulative finite layers of list-encoded vectors.
No result about decidability of BVAS reachability is used.

This file has not been compiled. Version-sensitive points are marked CHECK.
-/

namespace BvasReach

open BranchingVAS

namespace REConstruction

abbrev VecCode := List ℤ
abbrev Rows := List VecCode
abbrev Raw := ℕ × Rows × Rows × Rows × VecCode

def pack (p : Input) : Raw :=
  (p.1,
   p.2.1.axioms.map List.ofFn,
   p.2.1.unaryRules.map List.ofFn,
   p.2.1.binaryRules.map List.ofFn,
   List.ofFn p.2.2)

def unpack (q : Raw) : Input :=
  ⟨q.1,
   ({ axioms := q.2.1.map (vecOfList q.1)
      unaryRules := q.2.2.1.map (vecOfList q.1)
      binaryRules := q.2.2.2.1.map (vecOfList q.1) },
    vecOfList q.1 q.2.2.2.2)⟩

@[simp]
theorem unpack_pack (p : Input) : unpack (pack p) = p := by
  rcases p with ⟨d, b, t⟩
  cases b
  simp [pack, unpack, List.map_map, Function.comp_def, vecOfList_ofFn]

theorem encode_input_eq (p : Input) :
    Encodable.encode p = Encodable.encode (pack p) := by
  -- CHECK: reduction through the supplied Primcodable.ofLeftInverse instance.
  rfl

def recoverRaw (n : ℕ) : Raw :=
  (Encodable.decode (α := Raw) n).getD
    ((0, [], [], [], []) : Raw)

theorem primrec_recoverRaw : Primrec recoverRaw :=
  Primrec.option_getD.comp Primrec.decode
    (Primrec.const ((0, [], [], [], []) : Raw))

theorem recoverRaw_encode (p : Input) :
    recoverRaw (Encodable.encode p) = pack p := by
  unfold recoverRaw
  rw [encode_input_eq, Encodable.encodek]
  rfl

theorem primrec_pack : Primrec pack :=
  (primrec_recoverRaw.comp Primrec.encode).of_eq recoverRaw_encode

private theorem re_exists_bool
    {α : Type*} [Primcodable α]
    (f : α → ℕ → Bool) (hf : Computable₂ f) :
    REPred (fun a => ∃ n, f a n = true) := by
  -- CHECK: Partrec.rfind, Computable.partrec, and Partrec.dom_re
  -- have the interfaces used below in the inspected Mathlib source.
  have hs := Partrec.rfind hf.partrec₂
  refine (Partrec.dom_re hs).of_eq fun a => ?_
  constructor
  · intro hd
    exact ⟨_, (Part.mem_some_iff.1 (Nat.rfind_spec (Part.get_mem hd))).symm⟩
  · rintro ⟨c, hc⟩
    obtain ⟨n, hn, -⟩ := Nat.rfind_min' (p := f a) hc
    exact Part.dom_iff_mem.2 ⟨n, hn⟩

/- Executable definitions. -/

def normalize (d : ℕ) (v : VecCode) : VecCode :=
  (List.range d).map fun i => v.getD i 0

def addCode (d : ℕ) (u v : VecCode) : VecCode :=
  (List.range d).map fun i => u.getD i 0 + v.getD i 0

def nonneg (v : VecCode) : Bool :=
  v.all fun z => decide (0 ≤ z)

def seeds (q : Raw) : Rows :=
  (q.2.1.map (normalize q.1)).filter nonneg

def unaryCandidates (q : Raw) (s : Rows) : Rows :=
  s.flatMap fun v =>
    q.2.2.1.map fun r =>
      addCode q.1 v r

def binaryCandidates (q : Raw) (s : Rows) : Rows :=
  s.flatMap fun v₁ =>
    s.flatMap fun v₂ =>
      q.2.2.2.1.map fun r =>
        addCode q.1 (addCode q.1 v₁ v₂) r

def step (q : Raw) (s : Rows) : Rows :=
  s ++
    (unaryCandidates q s ++ binaryCandidates q s).filter nonneg

def layer (q : Raw) : ℕ → Rows
  | 0 => seeds q
  | n + 1 => step q (layer q n)

def accepts (q : Raw) (n : ℕ) : Bool :=
  decide (normalize q.1 q.2.2.2.2 ∈ layer q n)

def acceptsInput (p : Input) (n : ℕ) : Bool :=
  accepts (pack p) n

/- Correspondence between vectors and their canonical list codes. -/

theorem normalize_eq_ofFn (d : ℕ) (v : VecCode) :
    normalize d v = List.ofFn (vecOfList d v) :=
  (ofFn_vecOfList d v).symm

@[simp]
theorem normalize_ofFn {d : ℕ} (v : Fin d → ℤ) :
    normalize d (List.ofFn v) = List.ofFn v := by
  rw [normalize_eq_ofFn, vecOfList_ofFn]

@[simp]
theorem length_normalize (d : ℕ) (v : VecCode) :
    (normalize d v).length = d := by
  simp only [normalize, List.length_map, List.length_range]

@[simp]
theorem length_addCode (d : ℕ) (u v : VecCode) :
    (addCode d u v).length = d := by
  simp only [addCode, List.length_map, List.length_range]

theorem addCode_eq_ofFn (d : ℕ) (u v : VecCode) :
    addCode d u v =
      List.ofFn (vecOfList d u + vecOfList d v) := by
  unfold addCode
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

@[simp]
theorem vecOfList_normalize (d : ℕ) (v : VecCode) :
    vecOfList d (normalize d v) = vecOfList d v := by
  rw [normalize_eq_ofFn, vecOfList_ofFn]

@[simp]
theorem vecOfList_addCode (d : ℕ) (u v : VecCode) :
    vecOfList d (addCode d u v) =
      vecOfList d u + vecOfList d v := by
  rw [addCode_eq_ofFn, vecOfList_ofFn]

theorem ofFn_vecOfList_of_length {d : ℕ} {v : VecCode}
    (hv : v.length = d) :
    List.ofFn (vecOfList d v) = v := by
  -- CHECK: List.ext_getElem and simplification of getElem on List.ofFn.
  apply List.ext_getElem
  · simp only [List.length_ofFn, hv]
  · intro i hi hj
    have hid : i < d := by
      simpa only [hv] using hj
    simp [vecOfList, List.getD_eq_getElem?_getD, hid, hj]

@[simp]
theorem nonneg_ofFn_iff {d : ℕ} (v : Fin d → ℤ) :
    nonneg (List.ofFn v) = true ↔ 0 ≤ v := by
  -- CHECK: List.all_eq_true and List.mem_ofFn.
  simp only [nonneg, List.all_eq_true, decide_eq_true_eq, List.mem_ofFn]
  constructor
  · intro h i
    exact h (v i) ⟨i, rfl⟩
  · intro h z hz
    rcases hz with ⟨i, rfl⟩
    exact h i

theorem nonneg_iff_of_length {d : ℕ} {v : VecCode}
    (hv : v.length = d) :
    nonneg v = true ↔ 0 ≤ vecOfList d v := by
  have h := nonneg_ofFn_iff (vecOfList d v)
  rw [ofFn_vecOfList_of_length hv] at h
  exact h

/- Membership interfaces for the layer construction. -/

theorem mem_unaryCandidates {q : Raw} {s : Rows} {w : VecCode} :
    w ∈ unaryCandidates q s ↔
      ∃ v ∈ s, ∃ r ∈ q.2.2.1, addCode q.1 v r = w := by
  simp only [unaryCandidates, List.mem_flatMap, List.mem_map]

theorem mem_binaryCandidates {q : Raw} {s : Rows} {w : VecCode} :
    w ∈ binaryCandidates q s ↔
      ∃ v₁ ∈ s, ∃ v₂ ∈ s, ∃ r ∈ q.2.2.2.1,
        addCode q.1 (addCode q.1 v₁ v₂) r = w := by
  simp only [binaryCandidates, List.mem_flatMap, List.mem_map]

theorem mem_step {q : Raw} {s : Rows} {v : VecCode} :
    v ∈ step q s ↔
      v ∈ s ∨
        ((v ∈ unaryCandidates q s ∨ v ∈ binaryCandidates q s) ∧
          nonneg v = true) := by
  simp only [step, List.mem_append, List.mem_filter]

theorem length_eq_of_mem_layer {q : Raw} {n : ℕ} {v : VecCode}
    (hv : v ∈ layer q n) :
    v.length = q.1 := by
  induction n generalizing v with
  | zero =>
      change v ∈ (q.2.1.map (normalize q.1)).filter nonneg at hv
      rcases List.mem_filter.mp hv with ⟨hv, _⟩
      rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
      exact length_normalize q.1 a
  | succ n ih =>
      rcases mem_step.mp hv with hv | ⟨hv, _⟩
      · exact ih hv
      · rcases hv with hv | hv
        · rcases mem_unaryCandidates.mp hv with ⟨u, _, r, _, rfl⟩
          exact length_addCode q.1 u r
        · rcases mem_binaryCandidates.mp hv with ⟨u, _, v, _, r, _, rfl⟩
          exact length_addCode q.1 (addCode q.1 u v) r

theorem mem_layer_succ {q : Raw} {n : ℕ} {v : VecCode}
    (hv : v ∈ layer q n) :
    v ∈ layer q (n + 1) :=
  mem_step.mpr (Or.inl hv)

theorem mem_layer_of_le {q : Raw} {m n : ℕ} {v : VecCode}
    (hmn : m ≤ n) (hv : v ∈ layer q m) :
    v ∈ layer q n := by
  induction hmn with
  | refl => exact hv
  | step _ ih => exact mem_layer_succ ih

theorem mem_layer_unary {q : Raw} {n : ℕ} {v r : VecCode}
    (hv : v ∈ layer q n) (hr : r ∈ q.2.2.1)
    (hcfg : nonneg (addCode q.1 v r) = true) :
    addCode q.1 v r ∈ layer q (n + 1) := by
  apply mem_step.mpr
  exact Or.inr
    ⟨Or.inl (mem_unaryCandidates.mpr ⟨v, hv, r, hr, rfl⟩), hcfg⟩

theorem mem_layer_binary {q : Raw} {n : ℕ} {v₁ v₂ r : VecCode}
    (hv₁ : v₁ ∈ layer q n) (hv₂ : v₂ ∈ layer q n)
    (hr : r ∈ q.2.2.2.1)
    (hcfg : nonneg (addCode q.1 (addCode q.1 v₁ v₂) r) = true) :
    addCode q.1 (addCode q.1 v₁ v₂) r ∈ layer q (n + 1) := by
  apply mem_step.mpr
  exact Or.inr
    ⟨Or.inr
      (mem_binaryCandidates.mpr ⟨v₁, hv₁, v₂, hv₂, r, hr, rfl⟩),
      hcfg⟩

/- Soundness and completeness. -/

theorem layer_sound {q : Raw} {n : ℕ} {v : VecCode}
    (hv : v ∈ layer q n) :
    (unpack q).2.1.Reachable (vecOfList q.1 v) := by
  induction n generalizing v with
  | zero =>
      change v ∈ (q.2.1.map (normalize q.1)).filter nonneg at hv
      rcases List.mem_filter.mp hv with ⟨hv, hcfg⟩
      rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
      have hmem : vecOfList q.1 a ∈ (unpack q).2.1.axioms := by
        change vecOfList q.1 a ∈ q.2.1.map (vecOfList q.1)
        exact List.mem_map.mpr ⟨a, ha, rfl⟩
      have hpos : 0 ≤ vecOfList q.1 a := by
        simpa only [vecOfList_normalize] using
          (nonneg_iff_of_length (length_normalize q.1 a)).mp hcfg
      simpa only [vecOfList_normalize] using
        (Bvas.Reachable.base (b := (unpack q).2.1) hmem hpos)
  | succ n ih =>
      rcases mem_step.mp hv with hv | ⟨hv, hcfg⟩
      · exact ih hv
      · rcases hv with hv | hv
        · rcases mem_unaryCandidates.mp hv with ⟨u, hu, r, hr, rfl⟩
          refine Bvas.Reachable.unary (r := vecOfList q.1 r)
            (ih hu) ?_ ?_ ?_
          · change vecOfList q.1 r ∈ q.2.2.1.map (vecOfList q.1)
            exact List.mem_map.mpr ⟨r, hr, rfl⟩
          · exact
              (nonneg_iff_of_length (length_addCode q.1 u r)).mp hcfg
          · exact vecOfList_addCode q.1 u r
        · rcases mem_binaryCandidates.mp hv with
            ⟨u, hu, w, hw, r, hr, rfl⟩
          refine Bvas.Reachable.binary (r := vecOfList q.1 r)
            (ih hu) (ih hw) ?_ ?_ ?_
          · change vecOfList q.1 r ∈ q.2.2.2.1.map (vecOfList q.1)
            exact List.mem_map.mpr ⟨r, hr, rfl⟩
          · exact
              (nonneg_iff_of_length
                (length_addCode q.1 (addCode q.1 u w) r)).mp hcfg
          · simp only [vecOfList_addCode]

theorem layer_complete {q : Raw} {v : Fin q.1 → ℤ}
    (hv : (unpack q).2.1.Reachable v) :
    ∃ n, List.ofFn v ∈ layer q n := by
  induction hv with
  | @base v hmem hcfg =>
      change v ∈ q.2.1.map (vecOfList q.1) at hmem
      rcases List.mem_map.mp hmem with ⟨a, ha, hav⟩
      refine ⟨0, ?_⟩
      change List.ofFn v ∈ (q.2.1.map (normalize q.1)).filter nonneg
      apply List.mem_filter.mpr
      constructor
      · apply List.mem_map.mpr
        refine ⟨a, ha, ?_⟩
        rw [normalize_eq_ofFn, hav]
      · exact (nonneg_ofFn_iff v).mpr hcfg
  | @unary v r w hv hr hcfg hw ih =>
      rcases ih with ⟨n, hn⟩
      change r ∈ q.2.2.1.map (vecOfList q.1) at hr
      rcases List.mem_map.mp hr with ⟨a, ha, har⟩
      have he :
          addCode q.1 (List.ofFn v) a = List.ofFn w := by
        rw [addCode_eq_ofFn, vecOfList_ofFn, har, ← hw]
      refine ⟨n + 1, ?_⟩
      rw [← he]
      apply mem_layer_unary hn ha
      rw [he]
      exact (nonneg_ofFn_iff w).mpr hcfg
  | @binary v₁ v₂ r w hv₁ hv₂ hr hcfg hw ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, hn₁⟩
      rcases ih₂ with ⟨n₂, hn₂⟩
      change r ∈ q.2.2.2.1.map (vecOfList q.1) at hr
      rcases List.mem_map.mp hr with ⟨a, ha, har⟩
      have h₁ : List.ofFn v₁ ∈ layer q (max n₁ n₂) :=
        mem_layer_of_le (le_max_left n₁ n₂) hn₁
      have h₂ : List.ofFn v₂ ∈ layer q (max n₁ n₂) :=
        mem_layer_of_le (le_max_right n₁ n₂) hn₂
      have he :
          addCode q.1
            (addCode q.1 (List.ofFn v₁) (List.ofFn v₂)) a =
              List.ofFn w := by
        rw [addCode_eq_ofFn, vecOfList_addCode,
          vecOfList_ofFn, vecOfList_ofFn, har, ← hw]
      refine ⟨max n₁ n₂ + 1, ?_⟩
      rw [← he]
      apply mem_layer_binary h₁ h₂ ha
      rw [he]
      exact (nonneg_ofFn_iff w).mpr hcfg

theorem reachable_iff_exists_layer (q : Raw) :
    (unpack q).2.1.Reachable (unpack q).2.2 ↔
      ∃ n, normalize q.1 q.2.2.2.2 ∈ layer q n := by
  change (unpack q).2.1.Reachable (vecOfList q.1 q.2.2.2.2) ↔ _
  constructor
  · intro h
    obtain ⟨n, hn⟩ := layer_complete h
    exact ⟨n, by simpa only [normalize_eq_ofFn] using hn⟩
  · rintro ⟨n, hn⟩
    simpa only [vecOfList_normalize] using layer_sound hn

theorem reachable_iff_accepts (q : Raw) :
    (unpack q).2.1.Reachable (unpack q).2.2 ↔
      ∃ n, accepts q n = true := by
  simpa only [accepts, decide_eq_true_eq] using reachable_iff_exists_layer q

theorem normalize_pack_target (p : Input) :
    normalize (pack p).1 (pack p).2.2.2.2 = List.ofFn p.2.2 :=
  normalize_ofFn p.2.2

theorem input_layer_sound (p : Input) (n : ℕ)
    (h : List.ofFn p.2.2 ∈ layer (pack p) n) :
    Reach p := by
  have hn :
      normalize (pack p).1 (pack p).2.2.2.2 ∈ layer (pack p) n := by
    simpa only [normalize_pack_target] using h
  have hr := (reachable_iff_exists_layer (pack p)).mpr ⟨n, hn⟩
  change Reach (unpack (pack p)) at hr
  simpa only [unpack_pack] using hr

theorem input_layer_complete (p : Input) (h : Reach p) :
    ∃ n, List.ofFn p.2.2 ∈ layer (pack p) n := by
  have hr : Reach (unpack (pack p)) := by
    simpa only [unpack_pack] using h
  obtain ⟨n, hn⟩ := (reachable_iff_exists_layer (pack p)).mp hr
  exact ⟨n, by simpa only [normalize_pack_target] using hn⟩

theorem reach_iff_acceptsInput (p : Input) :
    Reach p ↔ ∃ n, acceptsInput p n = true := by
  have h := reachable_iff_accepts (pack p)
  change Reach (unpack (pack p)) ↔ ∃ n, acceptsInput p n = true at h
  simpa only [unpack_pack] using h

/-!
Primitive recursive integer arithmetic.

These lemmas use the existing integer encoding, without installing another
Primcodable instance.
-/

private theorem encode_int_ofNat (n : ℕ) :
    Encodable.encode (Int.ofNat n) = 2 * n := by
  -- CHECK: the integer encoding reduces to the usual even/odd encoding.
  rfl

private theorem encode_int_negSucc (n : ℕ) :
    Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  -- CHECK: the same encoding reduction as encode_int_ofNat.
  rfl

private theorem primrec_int_ofNat : Primrec Int.ofNat :=
  Primrec.encode_iff.mp ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq
    fun n => (encode_int_ofNat n).symm)

private theorem primrec_int_negSucc : Primrec Int.negSucc :=
  Primrec.encode_iff.mp ((Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)).of_eq
    fun n => (encode_int_negSucc n).symm)

private def posPart (z : ℤ) : ℕ :=
  if Encodable.encode z % 2 = 0 then Encodable.encode z / 2 else 0

private def negPart (z : ℤ) : ℕ :=
  if Encodable.encode z % 2 = 0 then 0 else Encodable.encode z / 2 + 1

private theorem primrec_even_code :
    PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 0) :=
  Primrec.eq.comp
    (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2))
    (Primrec.const 0)

private theorem primrec_posPart : Primrec posPart :=
  Primrec.ite primrec_even_code
    (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
    (Primrec.const 0)

private theorem primrec_negPart : Primrec negPart :=
  Primrec.ite primrec_even_code
    (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.nat_div.comp Primrec.encode (Primrec.const 2))
      (Primrec.const 1))

private theorem parts_spec (z : ℤ) :
    (posPart z : ℤ) - (negPart z : ℤ) = z := by
  cases z with
  | ofNat n =>
      have hm : (2 * n) % 2 = 0 := by omega
      have hd : (2 * n) / 2 = n := by omega
      unfold posPart negPart
      rw [encode_int_ofNat]
      simp only [hm, hd, ↓reduceIte]
      rw [Int.ofNat_eq_coe]
      omega
  | negSucc n =>
      have hm : (2 * n + 1) % 2 ≠ 0 := by omega
      have hd : (2 * n + 1) / 2 = n := by omega
      unfold posPart negPart
      rw [encode_int_negSucc]
      simp only [if_neg hm, hd]
      rw [Int.negSucc_eq]
      omega

private def intDiff (a b : ℕ) : ℤ :=
  if b ≤ a then Int.ofNat (a - b) else Int.negSucc (b - a - 1)

private theorem intDiff_eq (a b : ℕ) :
    intDiff a b = (a : ℤ) - (b : ℤ) := by
  unfold intDiff
  split <;> simp only [Int.ofNat_eq_coe, Int.negSucc_eq] <;> omega

private theorem primrec_intDiff : Primrec₂ intDiff :=
  Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (primrec_int_ofNat.comp
      (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (primrec_int_negSucc.comp
      (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
        (Primrec.const 1)))

private theorem primrec_int_add :
    Primrec₂ (fun a b : ℤ => a + b) := by
  have h :
      Primrec (fun x : ℤ × ℤ =>
        intDiff (posPart x.1 + posPart x.2)
          (negPart x.1 + negPart x.2)) :=
    primrec_intDiff.comp
      (Primrec.nat_add.comp
        (primrec_posPart.comp Primrec.fst)
        (primrec_posPart.comp Primrec.snd))
      (Primrec.nat_add.comp
        (primrec_negPart.comp Primrec.fst)
        (primrec_negPart.comp Primrec.snd))
  refine Primrec.of_eq h ?_
  rintro ⟨a, b⟩
  rw [intDiff_eq]
  simp only [Nat.cast_add]
  have ha := parts_spec a
  have hb := parts_spec b
  omega

private theorem primrec_int_nonneg :
    Primrec (fun z : ℤ => decide (0 ≤ z)) := by
  refine primrec_even_code.decide.of_eq ?_
  intro z
  cases z with
  | ofNat n =>
      have hm : (2 * n) % 2 = 0 := by omega
      have hz : (0 : ℤ) ≤ Int.ofNat n := Int.ofNat_zero_le n
      simp only [encode_int_ofNat, hm, hz, decide_true]
  | negSucc n =>
      have hm : (2 * n + 1) % 2 ≠ 0 := by omega
      have hz : ¬ (0 : ℤ) ≤ Int.negSucc n := by rw [Int.negSucc_eq]; omega
      simp only [encode_int_negSucc, hm, hz, decide_false]

/- Small list combinators, proved from primitive recursive folds. -/

private theorem primrec_filter
    {α : Type*} [Primcodable α]
    (p : α → Bool) (hp : Primrec p) :
    Primrec (fun l : List α => l.filter p) := by
  have hstep :
      Primrec₂ (fun (_ : List α) (x : α × List α) =>
        bif p x.1 then x.1 :: x.2 else x.2) :=
    Primrec.cond
      (hp.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp
        (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr
    (Primrec.id : Primrec (fun l : List α => l))
    (Primrec.const ([] : List α)) hstep
  refine h.of_eq ?_
  intro l
  dsimp only [id]
  induction l with
  | nil => rfl
  | cons a l ih =>
      -- CHECK: List.filter_cons's Boolean conditional simplification.
      cases ha : p a <;> simp [List.foldr_cons, List.filter_cons, ha, ih]

private theorem primrec_all
    {α : Type*} [Primcodable α]
    (p : α → Bool) (hp : Primrec p) :
    Primrec (fun l : List α => l.all p) := by
  have hstep :
      Primrec₂ (fun (_ : List α) (x : α × Bool) => p x.1 && x.2) :=
    Primrec.and.comp
      (hp.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr
    (Primrec.id : Primrec (fun l : List α => l))
    (Primrec.const true) hstep
  refine h.of_eq ?_
  intro l
  dsimp only [id]
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.foldr_cons, List.all_cons, ih]

private theorem primrec_mem
    {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (a : α) (l : List α) => decide (a ∈ l)) := by
  have hstep :
      Primrec₂ (fun (x : α × List α) (y : α × Bool) =>
        decide (x.1 = y.1) || y.2) :=
    Primrec.or.comp
      (Primrec.eq.decide.comp
        (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr
    (Primrec.snd : Primrec (fun x : α × List α => x.2))
    (Primrec.const false) hstep
  refine Primrec.of_eq h ?_
  rintro ⟨a, l⟩
  induction l with
  | nil => rfl
  | cons b l ih =>
      simp [List.foldr_cons, List.mem_cons, ih]

/- Primitive recursiveness of the raw computation. -/

theorem primrec_normalize : Primrec₂ normalize := by
  refine Primrec.of_eq primrec_ofFn_vecOfList ?_
  rintro ⟨d, v⟩
  exact (normalize_eq_ofFn d v).symm

theorem primrec_addCode :
    Primrec (fun x : ℕ × VecCode × VecCode =>
      addCode x.1 x.2.1 x.2.2) := by
  change Primrec (fun x : ℕ × VecCode × VecCode =>
    (List.range x.1).map
      (fun i => x.2.1.getD i 0 + x.2.2.getD i 0))
  refine Primrec.list_map (Primrec.list_range.comp Primrec.fst) ?_
  change Primrec (fun x : (ℕ × VecCode × VecCode) × ℕ =>
    x.1.2.1.getD x.2 0 + x.1.2.2.getD x.2 0)
  exact primrec_int_add.comp
    ((Primrec.list_getD (0 : ℤ)).comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd)
    ((Primrec.list_getD (0 : ℤ)).comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      Primrec.snd)

private theorem primrec_addCode_comp
    {α : Type*} [Primcodable α]
    {d : α → ℕ} {u v : α → VecCode}
    (hd : Primrec d) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun x => addCode (d x) (u x) (v x)) :=
  primrec_addCode.comp (hd.pair (hu.pair hv))

theorem primrec_nonneg : Primrec nonneg :=
  primrec_all (fun z : ℤ => decide (0 ≤ z)) primrec_int_nonneg

private theorem primrec_dim : Primrec (fun q : Raw => q.1) :=
  Primrec.fst

private theorem primrec_axioms : Primrec (fun q : Raw => q.2.1) :=
  Primrec.fst.comp Primrec.snd

private theorem primrec_unaryRules : Primrec (fun q : Raw => q.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)

private theorem primrec_binaryRules : Primrec (fun q : Raw => q.2.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

private theorem primrec_target : Primrec (fun q : Raw => q.2.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

theorem primrec_seeds : Primrec seeds := by
  have hm :
      Primrec (fun q : Raw => q.2.1.map (normalize q.1)) :=
    Primrec.list_map primrec_axioms
      (primrec_normalize.comp
        (primrec_dim.comp Primrec.fst) Primrec.snd)
  exact (primrec_filter nonneg primrec_nonneg).comp hm

theorem primrec_unaryCandidates : Primrec₂ unaryCandidates := by
  change Primrec (fun x : Raw × Rows =>
    x.2.flatMap (fun v => x.1.2.2.1.map (fun r => addCode x.1.1 v r)))
  refine Primrec.list_flatMap Primrec.snd ?_
  change Primrec (fun x : (Raw × Rows) × VecCode =>
    x.1.1.2.2.1.map (fun r => addCode x.1.1.1 x.2 r))
  refine Primrec.list_map
    (primrec_unaryRules.comp (Primrec.fst.comp Primrec.fst)) ?_
  change Primrec (fun x : ((Raw × Rows) × VecCode) × VecCode =>
    addCode x.1.1.1.1 x.1.2 x.2)
  exact primrec_addCode_comp
    (primrec_dim.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.snd.comp Primrec.fst)
    Primrec.snd

theorem primrec_binaryCandidates : Primrec₂ binaryCandidates := by
  change Primrec (fun x : Raw × Rows =>
    x.2.flatMap (fun v₁ =>
      x.2.flatMap (fun v₂ =>
        x.1.2.2.2.1.map
          (fun r => addCode x.1.1 (addCode x.1.1 v₁ v₂) r))))
  refine Primrec.list_flatMap Primrec.snd ?_
  change Primrec (fun x : (Raw × Rows) × VecCode =>
    x.1.2.flatMap (fun v₂ =>
      x.1.1.2.2.2.1.map
        (fun r => addCode x.1.1.1 (addCode x.1.1.1 x.2 v₂) r)))
  refine Primrec.list_flatMap (Primrec.snd.comp Primrec.fst) ?_
  change Primrec (fun x : ((Raw × Rows) × VecCode) × VecCode =>
    x.1.1.1.2.2.2.1.map
      (fun r => addCode x.1.1.1.1 (addCode x.1.1.1.1 x.1.2 x.2) r))
  refine Primrec.list_map
    (primrec_binaryRules.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
  change Primrec
    (fun x : (((Raw × Rows) × VecCode) × VecCode) × VecCode =>
      addCode x.1.1.1.1.1
        (addCode x.1.1.1.1.1 x.1.1.2 x.1.2) x.2)
  have hd :
      Primrec
        (fun x : (((Raw × Rows) × VecCode) × VecCode) × VecCode =>
          x.1.1.1.1.1) :=
    primrec_dim.comp
      (Primrec.fst.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact primrec_addCode_comp hd
    (primrec_addCode_comp hd
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
    Primrec.snd

theorem primrec_step : Primrec₂ step := by
  change Primrec (fun x : Raw × Rows =>
    x.2 ++
      (unaryCandidates x.1 x.2 ++ binaryCandidates x.1 x.2).filter nonneg)
  exact Primrec.list_append.comp Primrec.snd
    ((primrec_filter nonneg primrec_nonneg).comp
      (Primrec.list_append.comp
        primrec_unaryCandidates primrec_binaryCandidates))

theorem primrec_layer : Primrec₂ layer := by
  -- CHECK: Primrec.nat_rec takes a step on Raw × (ℕ × Rows).
  have hs :
      Primrec₂ (fun q : Raw => fun x : ℕ × Rows => step q x.2) :=
    primrec_step.comp₂ Primrec₂.left
      (Primrec.snd.comp₂ Primrec₂.right)
  have h := Primrec.nat_rec primrec_seeds hs
  refine Primrec₂.of_eq h fun q n => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step q) ih

theorem primrec_accepts : Primrec₂ accepts := by
  change Primrec (fun x : Raw × ℕ =>
    decide (normalize x.1.1 x.1.2.2.2.2 ∈ layer x.1 x.2))
  exact (primrec_mem.comp
    (primrec_normalize.comp
      (primrec_dim.comp Primrec.fst)
      (primrec_target.comp Primrec.fst))
    primrec_layer).of_eq fun _ => decide_eq_decide.2 Iff.rfl

theorem primrec_acceptsInput : Primrec₂ acceptsInput := by
  change Primrec (fun x : Input × ℕ => accepts (pack x.1) x.2)
  exact primrec_accepts.comp
    (primrec_pack.comp Primrec.fst) Primrec.snd

theorem re_acceptsInput :
    REPred (fun p : Input => ∃ n, acceptsInput p n = true) :=
  re_exists_bool acceptsInput primrec_acceptsInput.to_comp

end REConstruction

theorem reach_re : REPred Reach := by
  have heq :
      Reach =
        (fun p : Input => ∃ n, REConstruction.acceptsInput p n = true) :=
    funext fun p => propext (REConstruction.reach_iff_acceptsInput p)
  rw [heq]
  exact REConstruction.re_acceptsInput

end BvasReach
