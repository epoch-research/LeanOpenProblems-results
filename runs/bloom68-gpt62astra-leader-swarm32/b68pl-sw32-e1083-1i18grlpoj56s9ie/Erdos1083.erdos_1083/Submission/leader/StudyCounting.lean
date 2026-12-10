import Submission.StudyTriggers
import Submission.ClosureCount

/-! # Closure counting for the actual quaternion motion match relation -/

noncomputable section
open scoped Quaternion
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.StudyPackets
open ClosureCount

theorem hasClosure_iff {α β : Type*} (a b : α→ℍ) (f:β→ℍ→ℍ) (U:Finset α) (M:Finset β) (k T:ℕ) :
    HasClosure (fun z g => b z=f g (a z)) U M k T ↔
      Erdos1083.StudyPackets.HasStudyClosure a b f U M k T := by
  classical
  let E := fun z g => b z=f g (a z)
  have hd (S:Finset α) (g:β) : deg E S g = (Erdos1083.StudyPackets.matchSet a b (f g) S).card := by
    apply congrArg Finset.card; ext; simp [E,Erdos1083.StudyPackets.matchSet]
  have ht (S:Finset α) (z:α) : deg (fun g w => T < deg E S g ∧ E w g) M z = (Erdos1083.StudyPackets.triggered a b f S M T z).card := by
    apply congrArg Finset.card
    ext g
    simp only [Erdos1083.StudyPackets.triggered, Finset.mem_filter, hd, E]
  change HasClosure E U M k T ↔ _
  constructor
  · intro h Y hY S hS
    obtain ⟨B,hB,hc,hz⟩ := h Y hY S hS
    exact ⟨B,hB,hc,fun z hZi hZo => (ht S z) ▸ hz z hZi hZo⟩
  · intro h Y hY S hS
    obtain ⟨B,hB,hc,hz⟩ := h Y hY S hS
    exact ⟨B,hB,hc,fun z hZi hZo => (ht S z).symm ▸ hz z hZi hZo⟩

/-- A uniform rich-motion incidence bound from the geometric closure certificates. -/
theorem bound_study_tail {Z G : Type*} (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, 2*k < c ∧ ∀ (a b : Z → ℍ) (f : G → ℍ → ℍ) (U : Finset Z) (M : Finset G)
      (T : ℕ), 0 < T → HasStudyClosure a b f U M k T →
      (tail (fun z g => b z = f g (a z)) U M (2*c*T) : ℝ) ≤
        4*(c:ℝ)*T*(U.card : ℝ)^(1+ε) := by
  obtain ⟨c,hc,h⟩ := bound_tail (α := Z) (β := G) k hε
  exact ⟨c,hc,fun a b f U M T hp hs => h _ U M T hp ((hasClosure_iff a b f U M k T).mpr hs)⟩

end Erdos1083.StudyPackets
