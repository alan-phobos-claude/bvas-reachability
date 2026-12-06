import BvasReach.M5.Machine

namespace BvasReach.M5

variable {n d : ℕ} {T : ZSys n d}

/-- M5.5B, Lazić–Schmitz Lemma 3.3: height counts checks only. -/
def ZTree.maxTests {q x} : ZTree T q x → ℕ
  | .leaf _ _ => 0
  | .move _ t _ => t.maxTests
  | .join _ t u => max t.maxTests u.maxTests
  | .check _ t => t.maxTests + 1

def ZTree.nodes {q x} : ZTree T q x → ℕ
  | .leaf _ _ => 1
  | .move _ t _ => t.nodes + 1
  | .join _ t u => t.nodes + u.nodes + 1
  | .check _ t => t.nodes + 1

/-- M5.5B: the check conclusion states on one heaviest path, in root-first order. -/
def ZTree.heavy {q x} (t : ZTree T q x) : List (Fin n) :=
  match t with
  | .leaf _ _ => []
  | .move _ u _ => u.heavy
  | .join _ u v => if u.maxTests < v.maxTests then v.heavy else u.heavy
  | .check _ u => q :: u.heavy

/-- M5.5B: all siblings of the hole, with exact input and output labels. -/
inductive BankPath {n d} (T : ZSys n d) (a : Fin n) (z : Row d) :
    Fin n → Row d → Type where
  | hole : BankPath T a z a z
  | move {p u q x} : (p,u,q) ∈ T.moves → BankPath T a z p x →
      0 ≤ x + u → BankPath T a z q (x+u)
  | leftJ {p r q x y} : (p,r,q) ∈ T.joins → BankPath T a z p x →
      ZTree T r y → BankPath T a z q (x+y)
  | rightJ {p r q x y} : (p,r,q) ∈ T.joins → ZTree T p x →
      BankPath T a z r y → BankPath T a z q (x+y)
  | check {p q} : (p,q) ∈ T.checks → BankPath T a z p 0 → BankPath T a z q 0

def BankPath.plug {a z q x} (c : BankPath T a z q x) (t : ZTree T a z) : ZTree T q x :=
  match c with
  | .hole => t
  | .move h k hn => .move h (k.plug t) hn
  | .leftJ h k v => .join h (k.plug t) v
  | .rightJ h u k => .join h u (k.plug t)
  | .check h k => .check h (k.plug t)

def BankPath.extra {a z q x} : BankPath T a z q x → ℕ
  | .hole => 0
  | .move _ k _ => k.extra + 1
  | .leftJ _ k v => k.extra + v.nodes + 1
  | .rightJ _ u k => u.nodes + k.extra + 1
  | .check _ k => k.extra + 1

theorem heavy_length {q x} (t : ZTree T q x) : t.heavy.length = t.maxTests := by
  induction t with
  | leaf hl hn => simp [ZTree.heavy, ZTree.maxTests]
  | move hm u hn ih =>
      simpa only [ZTree.heavy, ZTree.maxTests] using ih
  | join hj u v ihu ihv =>
      by_cases hb : u.maxTests < v.maxTests
      · have hle : u.maxTests ≤ v.maxTests := by omega
        simp only [ZTree.heavy, if_pos hb, ihv, ZTree.maxTests, max_eq_right hle]
      · have hle : v.maxTests ≤ u.maxTests := by omega
        simp only [ZTree.heavy, if_neg hb, ihu, ZTree.maxTests, max_eq_left hle]
  | check hc u ih =>
      simp only [ZTree.heavy, List.length_cons, ih, ZTree.maxTests]

theorem heavy_repeats {q x} (t : ZTree T q x) (h : n < t.maxTests) :
    ¬ t.heavy.Nodup := by
  intro hd
  have hs : t.heavy ⊆ List.finRange n := by
    intro i _
    exact List.mem_finRange i
  have hb := List.Nodup.length_le_of_subset hd hs
  rw [heavy_length t, List.length_finRange] at hb
  omega

theorem plug_nodes {a z q x} (c : BankPath T a z q x) (t : ZTree T a z) :
    (c.plug t).nodes = c.extra + t.nodes := by
  induction c <;> simp only [BankPath.plug, ZTree.nodes, BankPath.extra, *] <;> omega

theorem heavy_locate {q x} (t : ZTree T q x) (a : Fin n) (h : a ∈ t.heavy) :
    ∃ (c : BankPath T a 0 q x) (v : ZTree T a 0), t = c.plug v := by
  revert h
  induction t with
  | leaf hl hn =>
      intro h
      simp [ZTree.heavy] at h
  | move hm u hn ih =>
      intro h
      simp only [ZTree.heavy] at h
      obtain ⟨c, w, hu⟩ := ih h
      exact ⟨.move hm c hn, w, by simp only [BankPath.plug, hu]⟩
  | join hj u v ihu ihv =>
      intro h
      by_cases hb : u.maxTests < v.maxTests
      · simp only [ZTree.heavy, if_pos hb] at h
        obtain ⟨c, w, hv⟩ := ihv h
        exact ⟨.rightJ hj u c, w, by simp only [BankPath.plug, hv]⟩
      · simp only [ZTree.heavy, if_neg hb] at h
        obtain ⟨c, w, hu⟩ := ihu h
        exact ⟨.leftJ hj c v, w, by simp only [BankPath.plug, hu]⟩
  | check hc u ih =>
      intro h
      simp only [ZTree.heavy, List.mem_cons] at h
      rcases h with ha | htail
      · subst a
        exact ⟨.hole, .check hc u, by simp only [BankPath.plug]⟩
      · obtain ⟨c, w, hu⟩ := ih htail
        exact ⟨.check hc c, w, by simp only [BankPath.plug, hu]⟩

theorem heavy_loop {q x} (t : ZTree T q x) (h : ¬ t.heavy.Nodup) :
    ∃ (a : Fin n) (c : BankPath T a 0 q x) (k : BankPath T a 0 a 0)
      (v : ZTree T a 0), 0 < k.extra ∧ t = c.plug (k.plug v) := by
  revert h
  induction t with
  | leaf hl hn =>
      intro h
      simp [ZTree.heavy] at h
  | move hm u hn ih =>
      intro h
      simp only [ZTree.heavy] at h
      obtain ⟨a, c, k, w, hk, hu⟩ := ih h
      exact ⟨a, .move hm c hn, k, w, hk, by simp only [BankPath.plug, hu]⟩
  | join hj u v ihu ihv =>
      intro h
      by_cases hb : u.maxTests < v.maxTests
      · simp only [ZTree.heavy, if_pos hb] at h
        obtain ⟨a, c, k, w, hk, hv⟩ := ihv h
        exact ⟨a, .rightJ hj u c, k, w, hk, by simp only [BankPath.plug, hv]⟩
      · simp only [ZTree.heavy, if_neg hb] at h
        obtain ⟨a, c, k, w, hk, hu⟩ := ihu h
        exact ⟨a, .leftJ hj c v, k, w, hk, by simp only [BankPath.plug, hu]⟩
  | @check p q hc u ih =>
      intro h
      by_cases hm : q ∈ u.heavy
      · obtain ⟨k, w, hu⟩ := heavy_locate u q hm
        refine ⟨q, .hole, .check hc k, w, ?_, ?_⟩
        · simp only [BankPath.extra] <;> omega
        · simp only [BankPath.plug, hu]
      · have htail : ¬ u.heavy.Nodup := by
          intro hd
          apply h
          simpa only [ZTree.heavy, List.nodup_cons] using And.intro hm hd
        obtain ⟨a, c, k, w, hk, hu⟩ := ih htail
        exact ⟨a, .check hc c, k, w, hk, by simp only [BankPath.plug, hu]⟩

theorem splice_smaller {q x} (t : ZTree T q x) (h : n < t.maxTests) :
    ∃ t' : ZTree T q x, t'.nodes < t.nodes := by
  obtain ⟨a, c, k, v, hk, ht⟩ := heavy_loop t (heavy_repeats t h)
  refine ⟨c.plug v, ?_⟩
  simp only [ht, plug_nodes]
  omega

theorem short_witness (P : Program) (h : Accept P) :
    ∃ t : ZTree P.sys P.root P.goal, t.maxTests ≤ P.n := by
  have aux (m : ℕ) : ∀ t : ZTree P.sys P.root P.goal, t.nodes = m →
      ∃ v : ZTree P.sys P.root P.goal, v.maxTests ≤ P.n := by
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro t ht
        by_cases hb : t.maxTests ≤ P.n
        · exact ⟨t, hb⟩
        · obtain ⟨v, hv⟩ := splice_smaller t (by omega)
          exact ih v.nodes (by omega) v rfl
  obtain ⟨t⟩ := h
  exact aux t.nodes t rfl

end BvasReach.M5
