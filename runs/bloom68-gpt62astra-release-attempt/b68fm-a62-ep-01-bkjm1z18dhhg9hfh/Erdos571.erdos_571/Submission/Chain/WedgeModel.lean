import Submission.Chain.Contract

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The finite universal menu used in the wedge construction. The two zones
are *not* the two sides of the host: all their ports have the rich endpoint
side. Each `gap` has its own key, even for the same ordered pair of ports. -/
namespace SC.Wedge
open Finset
open scoped Classical
noncomputable section

inductive Node (I J K : Type) where
  | top (i : I)
  | hub (ij : I × J)
  | leaf (ijk : I × J × K)
  deriving DecidableEq, Fintype

abbrev Port (I : Type) := I × I × I
abbrev Cell (I : Type) := Node I I I
abbrev Gap (I : Type) := I × Bool × Port I × Port I
abbrev Atom (I : Type) := (Bool × Cell I) ⊕ Gap I

def top {I} (z : Bool) (i : I) : Atom I := .inl (z,.top i)
def hub {I} (z : Bool) (i j : I) : Atom I := .inl (z,.hub (i,j))
def leaf {I} (z : Bool) (p : Port I) : Atom I := .inl (z,.leaf p)
def gap {I} (id : I) (z : Bool) (p q : Port I) : Atom I := .inr (id,z,p,q)

def ident {I} : Atom I → I
  | .inl (_,.top i) => i
  | .inl (_,.hub (_,j)) => j
  | .inl (_,.leaf (_,_,s)) => s
  | .inr (id,_) => id

def shade {I} : Atom I → Bool
  | .inl (_,.top _) | .inl (_,.leaf _) => false
  | .inl (_,.hub _) | .inr _ => true

inductive Touch {I : Type} : Atom I → Atom I → Prop where
  | th z i j : Touch (top z i) (hub z i j)
  | hl z i j s : Touch (hub z i j) (leaf z (i,j,s))
  | left id z p q : Touch (gap id z p q) (leaf z p)
  | right id z p q : Touch (gap id z p q) (leaf (!z) q)

def Near {I} (a b : Atom I) := Touch a b ∨ Touch b a

structure Frame (H : Host) (o : Bool) (I : Type) where
  val : Atom I ↪ ℕ
  typed : ∀ a, val a ∈ H.verts ∧ H.side (val a) = xor (shade a) o
  edge : ∀ {a b}, Touch a b → H.Adj (val a) (val b)

lemma Frame.near {H o I} (f : Frame H o I) {a b : Atom I} (h : Near a b) : H.Adj (f.val a) (f.val b) :=
  h.elim f.edge (fun e ↦ Or.symm (f.edge e))

end
end SC.Wedge
