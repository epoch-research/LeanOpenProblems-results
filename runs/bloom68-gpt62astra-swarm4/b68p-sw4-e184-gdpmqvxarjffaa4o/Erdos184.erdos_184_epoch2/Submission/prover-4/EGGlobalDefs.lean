import Submission.EGBase
open scoped Classical
namespace EG
variable {V : Type*} [DecidableEq V]
/-- Rotate a nontrivial prefix, preserving the far end of a path. -/
inductive Rot (E : Finset (Sym2 V)) : List V → List V → Prop where
  | turn (v : V) (a : List V) (z : V) (b : List V) (ha : a ≠ []) (hz : adj E v z) :
    Rot E ((v :: a) ++ (z :: b)) ((v :: a).reverse ++ (z :: b))

noncomputable def ends (E : Finset (Sym2 V)) (p : List V) : Finset V :=
  p.toFinset.filter (fun x ↦ ∃ t : List V, Relation.ReflTransGen (Rot E) p (x :: t))

/-- Closed neighborhood of a selected vertex set. -/
noncomputable def ball (E : Finset (Sym2 V)) (S : Finset V) : Finset V :=
  S ∪ (verts E).filter (fun z ↦ ∃ x ∈ S, adj E x z)

noncomputable def vwt (E : Finset (Sym2 V)) (v : V) : ℝ :=
  1 / ((deg E v : ℝ) + 1)^2

def Longest (E : Finset (Sym2 V)) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain (adj E) ∧ p.toFinset ⊆ verts E ∧
  ∀ q : List V, q.Nodup → q.IsChain (adj E) → q.toFinset ⊆ verts E → q.length ≤ p.length

def Light (E : Finset (Sym2 V)) : Prop := ∀ l : List V,
  l.Nodup → 3 ≤ l.length → cycEdges l ⊆ E → ∑ v ∈ l.toFinset, vwt E v ≤ 1

def RotationLaw (V : Type*) [DecidableEq V] : Prop := ∀ E : Finset (Sym2 V),
  simple E → E.Nonempty → Light E → ∃ S : Finset V, S.Nonempty ∧ S ⊆ verts E ∧
    (ball E S).card ≤ 4*S.card ∧ ∑ v ∈ S, vwt E v ≤ 2

def OneSided (V : Type*) [DecidableEq V] : Prop := ∃ C : ℕ, ∀ (E : Finset (Sym2 V)) (S : Finset V),
  simple E → cover E S → (∀ s ∈ S, (verts E).card ≤ 64 * (deg E s + 1)^2) →
  cost E ≤ C * (verts E).card

end EG
