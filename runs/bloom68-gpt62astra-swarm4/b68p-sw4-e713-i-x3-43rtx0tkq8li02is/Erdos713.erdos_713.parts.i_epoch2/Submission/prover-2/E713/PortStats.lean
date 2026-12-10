import Submission.E713.PortData

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology

noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
def rowMass (r : Panels G) (a : V) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => (a,b) ∈ r.A), (C G a b : ℝ)

def rowWeighted (r : Panels G) (a : V) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b => (a,b) ∈ r.A),
    (C G a b : ℝ) * ((C G a b - 1 : ℕ) : ℝ) / ((G.degree a - 1 : ℕ) : ℝ)

structure RowFacts (r : Panels G) where
  u : V → ℝ
  one : ∀ a, 1 ≤ u a
  row : ∀ a, G.degree a * (u a - 1) ≤ rowWeighted r a
  jensen : ∑ a, (G.degree a : ℝ)^2 / u a ≤
    (Fintype.card V : ℝ)^2 + r.badW + Darts G

variable {n : ℕ → ℕ} {X : ∀ i, SimpleGraph (Fin (n i))}
structure MomentPeak (r : Reduction X) where
  rows : ∀ i, RowFacts (r.data i)
  degreeL1 : Tendsto (fun i => (∑ a, |((r.graph i).degree a : ℝ) - 2*Real.sqrt (n i)|) /
    (n i * Real.sqrt (n i))) atTop (𝓝 0)
  duL1 : Tendsto (fun i => (∑ a, |(r.graph i).degree a * (rows i).u a - 8*Real.sqrt (n i)|) /
    (n i * Real.sqrt (n i))) atTop (𝓝 0)
  slack : Tendsto (fun i => (∑ a, (rowMass (r.data i) a -
    (r.graph i).degree a * ((rows i).u a - 1))) / (n i * Real.sqrt (n i))) atTop (𝓝 0)
  sparseRich : Tendsto (fun i => ((Darts (r.graph i) : ℝ) - PoorDarts (r.graph i)) /
    (n i * Real.sqrt (n i))) atTop (𝓝 0)

def distN (G : SimpleGraph V) (a b : V) : ℕ :=
  ((G.neighborFinset a \ G.neighborFinset b).card + (G.neighborFinset b \ G.neighborFinset a).card)

structure ClusterPack (X : ∀ i, SimpleGraph (Fin (n i))) where
  sets : ∀ i, Finset (Finset (Fin (n i)))
  card4 : ∀ i, ∀ S ∈ sets i, S.card = 4
  disj : ∀ i, (sets i : Set (Finset (Fin (n i)))).PairwiseDisjoint id
  cover : Tendsto (fun i => (((sets i).biUnion id).card : ℝ) / (n i : ℝ)) atTop (𝓝 1)
  lost : Tendsto (fun i => ((∑ a ∈ Finset.univ \ (sets i).biUnion id, (X i).degree a : ℕ) : ℝ) /
    (n i * Real.sqrt (n i))) atTop (𝓝 0)
  error : Tendsto (fun i => ((∑ S ∈ sets i, ∑ a ∈ S, ∑ b ∈ S, distN (X i) a b : ℕ) : ℝ) /
    (n i * Real.sqrt (n i))) atTop (𝓝 0)

end E713.Port
