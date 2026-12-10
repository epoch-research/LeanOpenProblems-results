import Submission.Base
/-! Intermediate budgets for a local peel. -/
namespace EG
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]

noncomputable def betweenLabels (E : Finset (Sym2 V)) (L : V → Finset V) (q : Sym2 (Finset V)) :=
  E.filter fun e => Sym2.map L e = q

structure Bridges {G : SimpleGraph V} {W S : Finset V} {k : ℕ} (R : Routers G W S k) where
  A : Finset V
  subT : A ⊆ R.T
  sizeA : S.card ≤ 256 * A.card
  removed : Finset (Sym2 V)
  remSub : removed ⊆ inside G A
  remCard : removed.card ≤ S.card
  avail : Finset (Sym2 V)
  availSub : avail ⊆ inside G (R.T \ A)
  load : ∀ v, (avail.filter (fun e => v ∈ e)).card ≤ k^750
  cap : ∀ q : Sym2 (Finset V), ¬q.IsDiag →
    min (16 * S.card) (betweenLabels (inside G A \ removed) R.label q).card ≤
      (betweenLabels avail R.label q).card

structure Linked {G : SimpleGraph V} {W S : Finset V} {k : ℕ} (R : Routers G W S k)
    {I : Type*} (a b : I → V) where
  walk : ∀ i, G.Walk (a i) (b i)
  insideCluster : ∀ i, ∀ v ∈ (walk i).support, v = a i ∨ v = b i ∨ v ∈ R.label (a i)
  notTT : ∀ i, ∀ e ∈ (walk i).edges, ∃ v ∈ e, v ∉ R.T
  disj : ∀ i j, i ≠ j → Disjoint (walk i).edges.toFinset (walk j).edges.toFinset

/-- The base scale is allowed to be a very large fixed constant. -/
def Scale (k s : ℕ) := 2^2000 ≤ k ∧ k^1000 ≤ s ∧ s ≤ k^1001

end EG
