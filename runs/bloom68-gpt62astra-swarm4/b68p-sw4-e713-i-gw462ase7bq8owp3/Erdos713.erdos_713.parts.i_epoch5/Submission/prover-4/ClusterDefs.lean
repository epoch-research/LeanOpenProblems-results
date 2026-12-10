import FormalConjecturesUtil

/-! Basic finitary types for the point-cluster extraction. -/
open Finset SimpleGraph
open scoped Classical
namespace E713.Cluster

variable {V : Type*} [Fintype V]

/-- Common neighborhood of a finite family. -/
noncomputable def common (G : SimpleGraph V) (F : Finset V) : Finset V :=
  univ.filter fun x => ∀ u ∈ F, G.Adj u x

@[simp] theorem mem_common (G : SimpleGraph V) (F : Finset V) (x : V) :
    x ∈ common G F ↔ ∀ u ∈ F, G.Adj u x := by classical simp [common]

theorem common_subset (G : SimpleGraph V) {u : V} {F : Finset V} (hu : u ∈ F) :
    common G F ⊆ G.neighborFinset u := by
  intro x hx; exact (G.mem_neighborFinset _ _).mpr ((mem_common _ _ _).mp hx _ hu)

/-- The off-diagonal codeighborhood (empty on the diagonal). -/
noncomputable def pair (G : SimpleGraph V) (x y : V) : Finset V :=
  if x = y then ∅ else G.neighborFinset x ∩ G.neighborFinset y

abbrev nV (V : Type*) [Fintype V] : ℝ := (Fintype.card V : ℝ)
noncomputable abbrev volume (G : SimpleGraph V) : ℝ := ∑ x, (G.degree x : ℝ)

/-- Total wedge mass of bad center pairs. Uses the diagonal convention of `pair`. -/
noncomputable def failMass (G : SimpleGraph V) (bad : Finset V → Prop) : ℝ :=
  ∑ x : V, ∑ y : V, if bad (pair G x y) then ((pair G x y).card : ℝ) else 0

/-- The graph on bags, retaining only complete cells off the diagonal. -/
noncomputable def quotient (G : SimpleGraph V) (B : Finset (Finset V)) : SimpleGraph ↥B where
  Adj a b := a ≠ b ∧ ∀ x ∈ a.1, ∀ y ∈ b.1, G.Adj x y
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, fun _ hy _ hx => (h.2 _ hx _ hy).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure Bags (G : SimpleGraph V) (t : ℕ) (rel : V → V → Prop) where
  blocks : Finset (Finset V)
  size : ∀ F ∈ blocks, F.card = t
  disj : (blocks : Set (Finset V)).PairwiseDisjoint id
  safe : ∀ F ∈ blocks, (F : Set V).Pairwise rel

/-- Distance of the local degrees from the upper-bound scale. -/
noncomputable def dev (G : SimpleGraph V) (d : ℝ) : ℝ := ∑ u, ((G.degree u : ℝ) - d)^2

end E713.Cluster
