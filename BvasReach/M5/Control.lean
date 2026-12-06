import BvasReach.M5.LogicMachine
import BvasReach.M5.TestBanks
import BvasReach.Basic

namespace BvasReach.M5
open BranchingVAS

abbrev Instance := Σ d : ℕ, Bvas d × (Fin d → ℤ)
def Hit (I : Instance) : Prop := I.2.1.Reachable I.2.2

def controlDim (P : Program) := P.d + 2*P.n

def dataPart (P : Program) (x : Row P.d) : Row (controlDim P) :=
  fun j => if h : j.val < P.d then x ⟨j.val,h⟩ else 0

/-- M5.4C: disjoint ready/pending coordinates after all data coordinates. -/
def tokenRow (P : Program) (q : Fin P.n) (b : Bool) : Row (controlDim P) :=
  fun j => if j.val = P.d + (if b then P.n else 0) + q.val then 1 else 0

def packedRow (P : Program) (q : Fin P.n) (b : Bool) (x : Row P.d) :=
  dataPart P x + tokenRow P q b

def moveRow (P : Program) (p : Fin P.n) (u : Row P.d) (q : Fin P.n) :=
  dataPart P u + tokenRow P q true - tokenRow P p false

def commitRow (P : Program) (q : Fin P.n) :=
  tokenRow P q false - tokenRow P q true

def joinRow (P : Program) (p r q : Fin P.n) :=
  tokenRow P q true - tokenRow P p false - tokenRow P r false

/-- M5.4C: the same three emitters can materialise rows or leave them as functions. -/
def emitLeaves {α : Type} (P : Program) (emit : Row (controlDim P) → α) :=
  P.sys.leaves.map fun e => emit (packedRow P e.1 false e.2)

def emitUnary {α : Type} (P : Program) (emit : Row (controlDim P) → α) :=
  (P.sys.moves.map fun e => emit (moveRow P e.1 e.2.1 e.2.2)) ++
  (List.finRange P.n).map (fun q => emit (commitRow P q))

def emitBinary {α : Type} (P : Program) (emit : Row (controlDim P) → α) :=
  P.sys.joins.map fun e => emit (joinRow P e.1 e.2.1 e.2.2)

def eraseControl (P : Program) : Instance :=
  ⟨controlDim P, Bvas.mk (emitLeaves P id) (emitUnary P id) (emitBinary P id),
    packedRow P P.root false P.goal⟩

/-- Stated over `controlDim P` (defeq to `(eraseControl P).1`, see `eraseControl_dim`) so that sums with
the emitted rows typecheck. -/
def packState (P : Program) (q : Fin P.n) (pending : Bool) (x : Row P.d) :
    Row (controlDim P) := packedRow P q pending x

theorem eraseControl_dim (P : Program) : (eraseControl P).1 = controlDim P := rfl

def reduce (s : Sequent) : Instance := eraseControl (banks (logic s))

theorem reduce_dimension (s : Sequent) :
    (reduce s).1 = ((logic s).n+1)*(logic s).d + 2*(((logic s).n+1)*(logic s).n) := rfl

end BvasReach.M5
