import Submission.Interface

/-! Interfaces for concatenating terminal paths and their complementary routes. -/

namespace EG
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {W S : Finset V} {k : ℕ}

/-- A family of internal paths to be closed, indexed without repetition. -/
structure Requests {R : Routers G W S k} (B : Bridges R) (I : Type*) [Fintype I] where
  a : I → V
  b : I → V
  walk : ∀ i, G.Walk (a i) (b i)
  stays : ∀ i, ∀ v ∈ (walk i).support, v ∈ B.A
  sub : ∀ i, (walk i).edges.toFinset ⊆ inside G B.A \ B.removed
  disj : ∀ i j, i ≠ j → Disjoint (walk i).edges.toFinset (walk j).edges.toFinset
  count : Fintype.card I ≤ 16*S.card
  demand : ∀ v, (Finset.univ.filter fun i => a i = v ∨ b i = v).card ≤ 16

/-- The intercluster crossings on a simple path of labels for each request. -/
structure Blueprint {R : Routers G W S k} (B : Bridges R) {I : Type*} (a b : I → V) where
  steps : I → ℕ
  size : ∀ i, steps i + 1 ≤ R.clusters.card
  lab : ∀ i, Fin (steps i + 1) → Finset V
  start : ∀ i, lab i 0 = R.label (a i)
  stop : ∀ i, lab i (Fin.last _) = R.label (b i)
  x : ∀ i, Fin (steps i) → V
  y : ∀ i, Fin (steps i) → V
  source : ∀ i j, R.label (x i j) = lab i j.castSucc
  target : ∀ i j, R.label (y i j) = lab i j.succ
  bridge : ∀ i j, s(x i j, y i j) ∈ B.avail
  unique : Function.Injective (fun p : Σ i, Fin (steps i) => s(x p.1 p.2, y p.1 p.2))

/-- Complementary routes with interiors outside the chosen terminal set. -/
structure Returns (G : SimpleGraph V) (A : Finset V) {I : Type*} (a b : I → V) where
  walk : ∀ i, G.Walk (a i) (b i)
  outside : ∀ i, ∀ v ∈ (walk i).support, v ∈ A → v = a i ∨ v = b i
  notAA : ∀ i, ∀ e ∈ (walk i).edges, ∃ v ∈ e, v ∉ A
  disj : ∀ i j, i ≠ j → Disjoint (walk i).edges.toFinset (walk j).edges.toFinset

end EG
