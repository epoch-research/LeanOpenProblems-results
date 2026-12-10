import Submission.Region

namespace EG184
noncomputable section
open scoped Classical

/-- Simultaneous selection of oriented actual links for a finite list of thick-pair requests. -/
def HasLinks (g : Region) : Prop :=
  ∀ (n : ℕ) (label : Fin n → ℕ) (U V : Fin n → Finset ℕ),
    n ≤ 3*g.s*g.us.card →
    (∀ j, (Finset.univ.filter fun i => label i = j).card ≤ g.us.card) →
    (∀ i, U i ∈ g.us ∧ V i ∈ g.us ∧ g.Thick (U i) (V i)) →
    ∃ a b : Fin n → ℕ,
      (∀ i, a i ∈ g.R ∩ U i ∧ b i ∈ g.R ∩ V i ∧ ed (a i) (b i) ∈ g.F) ∧
      Function.Injective (fun i => ed (a i) (b i)) ∧
      (∀ i j, i ≠ j → label i = label j → Disjoint ({a i,b i} : Finset ℕ) {a j,b j}) ∧
      ∀ v, (Finset.univ.filter fun i => a i = v ∨ b i = v).card ≤ g.D

end
end EG184
