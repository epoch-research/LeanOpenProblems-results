import Submission.PortDef
import Submission.Encoding

/-! Rooted square-book conventions for the spaced-port graph `J`. -/
namespace E713.Ports
open Finset SimpleGraph
open scoped Classical

abbrev BookSlots := Unit ⊕ (Fin 14 ⊕ Fin 14)

def hubIx : BookSlots := Sum.inl ()
def nearIx (i : Fin 14) : BookSlots := Sum.inr (Sum.inl i)
def farIx (i : Fin 14) : BookSlots := Sum.inr (Sum.inr i)

structure RootBook {V : Type*} (G : SimpleGraph V) (r : V) where
  site : BookSlots ↪ V
  root_ne : ∀ j, r ≠ site j
  central : G.Adj r (site hubIx)
  near_adj : ∀ i, G.Adj r (site (nearIx i))
  rung : ∀ i, G.Adj (site (nearIx i)) (site (farIx i))
  far_adj : ∀ i, G.Adj (site (farIx i)) (site hubIx)

noncomputable def RootBook.foot {V : Type*} {G : SimpleGraph V} {r : V} (p : RootBook G r) : Finset V :=
  univ.map p.site

@[simp] theorem RootBook.mem_foot {V : Type*} {G : SimpleGraph V} {r z : V} (p : RootBook G r) :
    z ∈ p.foot ↔ ∃ j, p.site j = z := by simp [RootBook.foot]

def Rich {V : Type*} (G : SimpleGraph V) (r : V) : Prop :=
  ∀ F : Finset V, F.card < 1815 → ∃ p : RootBook G r, Disjoint p.foot F

def richRel {V : Type*} (G : SimpleGraph V) (x l : V) := G.Adj x l ∧ Rich G l

/-- A protected-pair lock: once `r≠s` have large codegree, every book at `r` must use `s`. -/
def Locked {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :=
  ∀ r s, r ≠ s → d ≤ cdeg G.Adj r s → ∀ p : RootBook G r, s ∈ p.foot

end E713.Ports
