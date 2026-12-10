import Submission.EGCore
namespace Erdos184.EG
open scoped Classical
variable {V : Type*}
def Short (E : Edges V) (k : ℕ) : Prop :=
  ∀ p : List V, p.Nodup → 3 ≤ p.length → cycleEdges p ⊆ E → p.length ≤ k
structure BagData (E : Edges V) (S : Finset V) (M : ℕ) where
  bags : List (Bank V)
  domains : ∀ b ∈ bags, b.verts ⊆ S
  supports : ∀ b ∈ bags, Supported b.edges b.verts
  bounded : ∀ b ∈ bags, b.verts.card ≤ M
  disjoint : BanksDisjoint bags
  edges_eq : bankEdges bags = E
  mass_le : bankMass bags ≤ 3*S.card
structure Cores (E : Edges V) (S : Finset V) (a M : ℕ) where
  banks : List (Bank V)
  domains : ∀ b ∈ banks, b.verts ⊆ S
  supports : ∀ b ∈ banks, Supported b.edges b.verts
  strong : ∀ b ∈ banks, Strong b.edges b.verts a
  sizes : ∀ b ∈ banks, a ≤ b.verts.card ∧ b.verts.card ≤ M
  disjoint : BanksDisjoint banks
  sub : bankEdges banks ⊆ E
structure Round (E : Edges V) (S : Finset V) (T : ℕ) where
  banks : List (Bank V)
  weak : Edges V
  domains : ∀ b ∈ banks, b.verts ⊆ S
  supports : ∀ b ∈ banks, Supported b.edges b.verts
  strong : ∀ b ∈ banks, Strong b.edges b.verts (T^9990)
  sizes : ∀ b ∈ banks, T^9990 ≤ b.verts.card ∧ b.verts.card ≤ T^10020
  disjoint : BanksDisjoint banks
  weakDisj : Disjoint (bankEdges banks) weak
  kept : bankEdges banks ∪ weak ⊆ E
  weakSmall : weak.card ≤ S.card * T^9995
  overlap : bankMass banks ≤ 8*(bankUnion banks).card
  debit : cost (E \ (bankEdges banks ∪ weak)) * T^10 ≤ S.card
end Erdos184.EG
