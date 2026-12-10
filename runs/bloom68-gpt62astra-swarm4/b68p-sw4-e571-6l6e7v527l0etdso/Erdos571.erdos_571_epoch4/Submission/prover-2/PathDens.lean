import Submission.DensifyLink

/-! # A uniform subdivision with two tags on the old color classes -/

namespace Erdos571
open SimpleGraph
variable {V : Type*}

abbrev PDEdge (F : SimpleGraph V) (χ : V → Bool) :=
  {vw : V × V // F.Adj vw.1 vw.2 ∧ χ vw.1 = false ∧ χ vw.2 = true}

abbrev PDVertex (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) :=
  V ⊕ (Bool ⊕ (PDEdge F χ × Fin (L-1)))

def pdOld (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (v : V) : PDVertex F χ L := .inl v
def pdAnchor (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (b : Bool) : PDVertex F χ L := .inr (.inl b)
def pdSlot (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (e : PDEdge F χ) (i : Fin (L+1)) : PDVertex F χ L :=
  if h₀ : i.val = 0 then pdOld F χ L e.val.1 else if h₁ : i.val = L then pdOld F χ L e.val.2 else
    .inr (.inr (e,⟨i.val-1, by omega⟩))
def pathDens (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) : SimpleGraph (PDVertex F χ L) :=
  .fromRel (fun a b ↦ (∃ (e : PDEdge F χ) (j : Fin L), a = pdSlot F χ L e j.castSucc ∧ b = pdSlot F χ L e j.succ) ∨
    (∃ v : V, a = pdOld F χ L v ∧ b = pdAnchor F χ L (χ v)))

lemma pd_adj_anchor (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (v : V) :
    (pathDens F χ L).Adj (pdOld F χ L v) (pdAnchor F χ L (χ v)) := by
  exact ⟨by simp [pdOld, pdAnchor], Or.inl (Or.inr ⟨v, rfl, rfl⟩)⟩

lemma pd_adj_slot (F : SimpleGraph V) (χ : V → Bool) (L : ℕ) (e : PDEdge F χ) (j : Fin L) :
    (pathDens F χ L).Adj (pdSlot F χ L e j.castSucc) (pdSlot F χ L e j.succ) := by
  refine ⟨?_, Or.inl (Or.inl ⟨e,j,rfl,rfl⟩)⟩
  have hcast : j.castSucc.val = j.val := rfl
  have hsucc : j.succ.val = j.val + 1 := rfl
  unfold pdSlot
  split_ifs <;> simp [pdOld, Fin.ext_iff] <;> first | exact e.property.1.ne | omega

lemma pd_adj_cases {F : SimpleGraph V} {χ : V → Bool} {L : ℕ} {a b : PDVertex F χ L}
    (h : (pathDens F χ L).Adj a b) :
    ((∃ (e : PDEdge F χ) (j : Fin L), a = pdSlot F χ L e j.castSucc ∧ b = pdSlot F χ L e j.succ) ∨
      (∃ v : V, a = pdOld F χ L v ∧ b = pdAnchor F χ L (χ v))) ∨
    ((∃ (e : PDEdge F χ) (j : Fin L), b = pdSlot F χ L e j.castSucc ∧ a = pdSlot F χ L e j.succ) ∨
      (∃ v : V, b = pdOld F χ L v ∧ a = pdAnchor F χ L (χ v))) := h.2

end Erdos571
