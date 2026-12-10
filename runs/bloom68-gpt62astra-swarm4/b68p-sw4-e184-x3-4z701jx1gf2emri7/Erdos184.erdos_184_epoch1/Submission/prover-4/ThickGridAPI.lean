import Submission.ThickCross

/-! # The partition of the exterior of a cluster family into thick and thin cells -/
namespace E184.Thick

/-- A reduced graph and all of its thick cells, with a budget for the thin remainder. -/
structure Grid {ι : Type*} [Fintype ι] (v : ι → Nodes) (owner : ℕ → ι) (g I : Edges) (θ : ℕ) where
  size : ℕ
  cell : Fin size → Edges
  K : SimpleGraph ι
  size_le : size ≤ (Fintype.card ι)^2
  sub : ∀ j, cell j ⊆ g \ I
  separate : Pairwise fun i j => Disjoint (cell i) (cell j)
  many : ∀ j, θ < (cell j).card
  adj : ∀ ⦃a b : ℕ⦄, s(a,b) ∈ Finset.univ.biUnion cell → owner a = owner b ∨ K.Adj (owner a) (owner b)
  block : ∀ ⦃i j⦄, K.Adj i j → ∃ k, ∀ q ∈ cell k, ∃ u ∈ v i, ∃ z ∈ v j, q = s(u,z)
  thin : ((g \ I) \ Finset.univ.biUnion cell).card ≤ (Fintype.card ι)^2 * θ

/-- Uniform output of handling the thick portion, strongest where the old cores were dense.
Only a small number of edges still lie between distinct cores. -/
def Flush (W : Nodes) (g I : Edges) (parts loss leftover : ℕ) : Prop :=
  ∃ out ⊆ g, HasParts out parts ∧
    (∀ z ∈ W, (nbrs W (out ∩ I) z).card ≤ loss) ∧ ((g \ I) \ out).card ≤ leftover

end E184.Thick
