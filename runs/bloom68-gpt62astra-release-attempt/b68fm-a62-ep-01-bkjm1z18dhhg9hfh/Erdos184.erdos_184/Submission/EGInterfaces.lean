import Submission.EGBase

/-! Local transition systems for the cycle decomposition argument. -/
namespace EG

/-- The two endpoints, in the order assigned by an orientation. -/
structure Orient (E : Edges) where
  src : E → ℕ
  dst : E → ℕ
  edge_eq (e : E) : s(src e, dst e) = e.val

noncomputable def incPrefix {E : Edges} (o : Orient E) (v u : ℕ) : ℕ :=
  (Finset.univ.filter (fun e : E => o.dst e = v ∧ o.src e < u)).card
noncomputable def outPrefix {E : Edges} (o : Orient E) (v u : ℕ) : ℕ :=
  (Finset.univ.filter (fun e : E => o.src e = v ∧ o.dst e < u)).card

def Balanced {E : Edges} (o : Orient E) : Prop :=
  (∀ v, (Finset.univ.filter (fun e : E => o.dst e = v)).card =
        (Finset.univ.filter (fun e : E => o.src e = v)).card) ∧
  (∀ v u, outPrefix o v u ≤ incPrefix o v u + 1)

noncomputable def descCount {E : Edges} (o : Orient E) (f : Equiv.Perm E) : ℕ :=
  (Finset.univ.filter (fun e : E => o.dst (f e) ≤ o.src e)).card

def EvenDegrees (V : Finset ℕ) (E : Edges) : Prop := ∀ x ∈ V, Even (neigh E x V).card

def Across (A : Set ℕ) (E : Edges) : Prop := ∀ x y, s(x,y) ∈ E → (x ∈ A ↔ y ∉ A)

end EG
