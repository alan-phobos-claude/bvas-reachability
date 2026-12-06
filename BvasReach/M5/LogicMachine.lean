import BvasReach.M5.Analytic
import BvasReach.M5.Machine
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Count

namespace BvasReach.M5

/-- M5.4A: multiplicities, not a support vector. -/
def countRow (s Γ : Sequent) : Row (table s).length :=
  fun j => (Γ.count ((table s).get j) : ℤ)

def interfaces : Sequent → List Sequent
  | [] => [[]]
  | a :: l =>
    let us := interfaces l
    us ++ us.map (fun u => a :: u)

inductive LogicBlock where
  | start (l : Sequent)
  | repl (used : Sequent) (out : Formula)
  | tensor (a b : Formula)
  | promo (a : Formula) (u : Sequent)

inductive LogicSlot where
  | run
  | saved (used : Sequent) (out : Formula)
  | lhs (a b : Formula)
  | rhs (a b : Formula)
  | both (a b : Formula)
  | pre (a : Formula) (u : Sequent)
  | doneP (a : Formula) (u : Sequent)
  deriving DecidableEq

def formulaBlocks (s : Sequent) : Formula → List LogicBlock
  | .atom p true =>
    if Formula.atom p false ∈ table s then [.start [.atom p true, .atom p false]] else []
  | .atom _ false => []
  | .one => [.start [.one]]
  | .bot => [.repl [] .bot]
  | .parr a b => [.repl [a,b] (.parr a b)]
  | .tens a b => [.tensor a b]
  | .quest a =>
    [.repl [a] (.quest a), .repl [] (.quest a), .repl [.quest a, .quest a] (.quest a)]
  | .bang a => (interfaces (questTable s)).map (LogicBlock.promo a)

def logicBlocks (s : Sequent) := (table s).flatMap (formulaBlocks s)

def LogicBlock.slots : LogicBlock → List LogicSlot
  | .start _ => []
  | .repl l c => [.saved l c]
  | .tensor a b => [.lhs a b, .rhs a b, .both a b]
  | .promo a u => [.pre a u, .doneP a u]

def logicLayout (s : Sequent) := LogicSlot.run :: (logicBlocks s).flatMap LogicBlock.slots

def logicNumber (s : Sequent) (v : LogicSlot) : Fin (logicLayout s).length :=
  let k := (logicLayout s).idxOf v
  if h : k < (logicLayout s).length then ⟨k,h⟩ else ⟨0,Nat.zero_lt_succ _⟩

/-- M5.4A: moves retain both multiset descriptors until row emission. -/
inductive LogicOp where
  | start (l : Sequent)
  | move (p : LogicSlot) (used made : Sequent) (q : LogicSlot)
  | join (p r q : LogicSlot)
  | check (p q : LogicSlot)

def LogicBlock.ops : LogicBlock → List LogicOp
  | .start l => [.start l]
  | .repl l c => [.move .run l [] (.saved l c), .move (.saved l c) [] [c] .run]
  | .tensor a b =>
    [.move .run [a] [] (.lhs a b), .move .run [b] [] (.rhs a b),
     .join (.lhs a b) (.rhs a b) (.both a b), .move (.both a b) [] [.tens a b] .run]
  | .promo a u =>
    [.move .run (a :: u) [] (.pre a u), .check (.pre a u) (.doneP a u),
     .move (.doneP a u) [] (.bang a :: u) .run]

def logicOps (s : Sequent) := (logicBlocks s).flatMap LogicBlock.ops

def logicIR (s : Sequent) : ZSys (logicLayout s).length (table s).length where
  leaves := (logicOps s).filterMap fun
    | .start l => some (logicNumber s .run, countRow s l)
    | _ => none
  moves := (logicOps s).filterMap fun
    | .move p l k q => some (logicNumber s p, countRow s k - countRow s l, logicNumber s q)
    | _ => none
  joins := (logicOps s).filterMap fun
    | .join p r q => some (logicNumber s p, logicNumber s r, logicNumber s q)
    | _ => none
  checks := (logicOps s).filterMap fun
    | .check p q => some (logicNumber s p, logicNumber s q)
    | _ => none

/-- M5.4A: direct classical adaptation of Lazić–Schmitz Proposition 4.1(2). -/
def logic (s : Sequent) : Program :=
  ⟨(logicLayout s).length, (table s).length, logicIR s, logicNumber s .run, countRow s s⟩

def logicVec (s Γ : Sequent) : Row (logic s).d := countRow s Γ

def expand (s : Sequent) (x : Row (logic s).d) : Sequent :=
  (List.finRange (table s).length).flatMap fun j =>
    List.replicate (x j).toNat ((table s).get j)

theorem mem_interfaces (Q U : Sequent) : U ∈ interfaces Q ↔ U.Sublist Q := by sorry

theorem logicLayout_nodup (s : Sequent) : (logicLayout s).Nodup := by sorry

theorem logicNumber_spec (s : Sequent) (v : LogicSlot) (h : v ∈ logicLayout s) :
    (logicLayout s).get (logicNumber s v) = v := by sorry

theorem logic_move_mem (s : Sequent) (p q : Fin (logic s).n) (v : Row (logic s).d) :
    (p,v,q) ∈ (logic s).sys.moves ↔
      ∃ i l k j, LogicOp.move i l k j ∈ logicOps s ∧
        p = logicNumber s i ∧ v = countRow s k - countRow s l ∧ q = logicNumber s j := by
  sorry

theorem logic_join_mem (s : Sequent) (p r q : Fin (logic s).n) :
    (p,r,q) ∈ (logic s).sys.joins ↔
      ∃ a b, LogicBlock.tensor a b ∈ logicBlocks s ∧
        p = logicNumber s (.lhs a b) ∧ r = logicNumber s (.rhs a b) ∧
        q = logicNumber s (.both a b) := by sorry

theorem logic_check_mem (s : Sequent) (p q : Fin (logic s).n) :
    (p,q) ∈ (logic s).sys.checks ↔
      ∃ a u, LogicBlock.promo a u ∈ logicBlocks s ∧
        p = logicNumber s (.pre a u) ∧ q = logicNumber s (.doneP a u) := by sorry

theorem logic_leaf_mem (s : Sequent) (q : Fin (logic s).n) (v : Row (logic s).d) :
    (q,v) ∈ (logic s).sys.leaves ↔
      ∃ l, LogicBlock.start l ∈ logicBlocks s ∧ q = (logic s).root ∧ v = countRow s l := by
  sorry

end BvasReach.M5
