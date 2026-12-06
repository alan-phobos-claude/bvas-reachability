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

theorem heavy_length {q x} (t : ZTree T q x) : t.heavy.length = t.maxTests := by sorry

theorem heavy_repeats {q x} (t : ZTree T q x) (h : n < t.maxTests) :
    ¬ t.heavy.Nodup := by sorry

theorem plug_nodes {a z q x} (c : BankPath T a z q x) (t : ZTree T a z) :
    (c.plug t).nodes = c.extra + t.nodes := by sorry

theorem heavy_locate {q x} (t : ZTree T q x) (a : Fin n) (h : a ∈ t.heavy) :
    ∃ (c : BankPath T a 0 q x) (v : ZTree T a 0), t = c.plug v := by sorry

theorem heavy_loop {q x} (t : ZTree T q x) (h : ¬ t.heavy.Nodup) :
    ∃ (a : Fin n) (c : BankPath T a 0 q x) (k : BankPath T a 0 a 0)
      (v : ZTree T a 0), 0 < k.extra ∧ t = c.plug (k.plug v) := by sorry

theorem splice_smaller {q x} (t : ZTree T q x) (h : n < t.maxTests) :
    ∃ t' : ZTree T q x, t'.nodes < t.nodes := by sorry

theorem short_witness (P : Program) (h : Accept P) :
    ∃ t : ZTree P.sys P.root P.goal, t.maxTests ≤ P.n := by sorry

end BvasReach.M5
