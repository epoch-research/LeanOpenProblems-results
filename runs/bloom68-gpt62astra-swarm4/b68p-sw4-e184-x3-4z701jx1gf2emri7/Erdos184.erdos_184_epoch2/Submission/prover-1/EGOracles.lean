import Submission.EGExtractDefs

/-! # Interfaces between the local graph operations and the outer recursion -/
namespace Erdos184.EG
open scoped Classical
variable (V : Type*)

def DenseBound (C T₀ : ℕ) : Prop := ∀ (T : ℕ), T₀ ≤ T → ∀ (S : Finset V) (E : Edges V),
  Loopless E → Supported E S → S.card ≤ 2*T^10020 → Strong E S (T^9595) → cost E ≤ C*S.card

def Extracts (T₀ : ℕ) : Prop := ∀ (T : ℕ), T₀ ≤ T → ∀ (S : Finset V) (E : Edges V),
  Loopless E → Supported E S → E.card ≤ S.card*T^10000 → Nonempty (Round E S T)

/-- Cost and size guarantees for pair contraction and the lifting of its answer. -/
def Compresses (C T₀ : ℕ) : Prop := ∀ (T : ℕ), T₀ ≤ T →
  ∀ (S : Finset V) (B : List (Bank V)) (R : Edges V),
    (∀ b ∈ B, b.verts ⊆ S) → (∀ b ∈ B, Supported b.edges b.verts) →
    (∀ b ∈ B, Strong b.edges b.verts (T^9990)) →
    (∀ b ∈ B, T^9990 ≤ b.verts.card ∧ b.verts.card ≤ T^10020) →
    BanksDisjoint B → Loopless (bankEdges B ∪ R) → Supported R S → Disjoint (bankEdges B) R →
    bankMass B ≤ 8*(bankUnion B).card → R.card ≤ S.card*T^4 → S.card < (bankUnion B).card*T →
    ∃ (S' : Finset V) (E' : Edges V),
      S'.card ≤ S.card ∧ S.card ≤ 2*S'.card ∧ (bankUnion B).card ≤ C*(S.card-S'.card) ∧
      Supported E' S' ∧ Loopless E' ∧ E'.card ≤ R.card ∧
      cost (bankEdges B ∪ R) ≤ cost E' + C*(bankUnion B).card + S.card / T

end Erdos184.EG
