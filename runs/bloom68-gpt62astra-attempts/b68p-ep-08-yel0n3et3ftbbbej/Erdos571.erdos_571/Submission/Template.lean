import Mathlib

namespace Erdos571

/-- A finite labelled graph with a distinguished set of roots. Edges have a labelling
and a chosen ordering of their ends; this ordering need not be the bipartite ordering. -/
structure Template where
  R : Type
  U : Type
  E : Type
  [fR : Fintype R]
  [fU : Fintype U]
  [fE : Fintype E]
  src : E → R ⊕ U
  dst : E → R ⊕ U
  col : R ⊕ U → Bool
  proper : ∀ e, col (src e) ≠ col (dst e)
  uniq : Function.Injective fun e => s(src e, dst e)
  independent : ∀ e, (∃ u, src e = Sum.inr u) ∨ (∃ u, dst e = Sum.inr u)

attribute [instance] Template.fR Template.fU Template.fE
namespace Template
abbrev V (P : Template) (t : ℕ) := P.R ⊕ (Fin t × P.U)
def lift (P : Template) {t : ℕ} (i : Fin t) : P.R ⊕ P.U → P.V t :=
  Sum.map id (fun u => (i,u))
def forget (P : Template) {t : ℕ} : P.V t → P.R ⊕ P.U := Sum.map id Prod.snd
@[simp] theorem forget_lift (P : Template) {t} (i : Fin t) (v) : P.forget (P.lift i v) = v := by
  cases v <;> rfl

def graph (P : Template) (t : ℕ) : SimpleGraph (P.V t) where
  Adj x y := ∃ i : Fin t, ∃ e, (P.lift i (P.src e) = x ∧ P.lift i (P.dst e) = y) ∨
                                 (P.lift i (P.src e) = y ∧ P.lift i (P.dst e) = x)
  symm := ⟨by rintro x y ⟨i,e,h | h⟩; exact ⟨i,e,Or.inr h⟩; exact ⟨i,e,Or.inl h⟩⟩
  loopless := ⟨by
    rintro x ⟨i,e,h | h⟩ <;> apply P.proper e <;>
      simpa [Function.comp_def] using congrArg (P.col ∘ P.forget) (h.1.trans h.2.symm)⟩

@[simp] theorem edge (P : Template) {t} (i : Fin t) (e : P.E) :
    (P.graph t).Adj (P.lift i (P.src e)) (P.lift i (P.dst e)) := ⟨i,e,Or.inl ⟨rfl,rfl⟩⟩

end Template
end Erdos571
