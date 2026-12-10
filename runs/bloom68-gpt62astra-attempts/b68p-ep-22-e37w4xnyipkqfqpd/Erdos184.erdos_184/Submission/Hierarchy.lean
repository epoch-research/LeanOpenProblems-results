import Submission.HierarchyCore
import Submission.HierarchyNumerics

/-! # Dense hierarchy with controlled exterior

`EG.Hierarchy.exists_cluster` is the large-order form of §2. All cuts are
`EG.Cut`s on finite subsets of the **original** vertex type. The absolute
threshold depends neither on that type nor on the graph. The concrete output
fields and constants are defined in `Submission.HierarchyParams`.
-/
namespace EG.Hierarchy
noncomputable section
open Finset Filter
open scoped BigOperators
universe u
variable {V : Type*} [DecidableEq V]

/-- The size of the compressed union is the sum used in the mass guarantee. -/
theorem Cluster.union_mass {E : Edges V} {S : Finset V} {L : ℝ} (w : Cluster E S L) :
    eta * sz w.C ≤ sz (w.kids.biUnion id) := by
  calc eta * sz w.C ≤ ∑ K ∈ w.kids, sz K := w.mass
       _ = sz (w.kids.biUnion id) := by
         unfold sz ElementaryBucketSampling.sz; rw [card_biUnion w.disj, Nat.cast_sum]; rfl

theorem Cluster.union_sub {E : Edges V} {S : Finset V} {L : ℝ} (w : Cluster E S L) :
    w.kids.biUnion id ⊆ w.C := biUnion_subset.mpr w.child_sub

/-- A uniform absolute lower threshold for the graph order. -/
def threshold : ℕ := (eventually_atTop.mp eventually_bounds).choose

theorem cluster_at_threshold (E : Edges V) (S : Finset V) (hn : threshold ≤ S.card) (hon : On E S)
    (hdense : (S.card:ℝ)^2/(logOrder S.card)^6 < (E.card:ℝ)) : Nonempty (Cluster E S (logOrder S.card)) :=
  exists_cluster_of_bounds E S hon ((eventually_atTop.mp eventually_bounds).choose_spec S.card hn) hdense

/-- **Large-order dense hierarchy.** The only graph hypotheses are `On E S`
and strict density. `Cluster` includes the two cuts, the capacitated neighbor
lists, the mass of disjoint children, and both residual degree bounds. -/
theorem exists_cluster : ∃ N : ℕ, ∀ {V : Type u} [DecidableEq V] (E : Edges V) (S : Finset V),
    N ≤ S.card → On E S →
    (S.card:ℝ)^2 / (Real.log (2*(S.card:ℝ)))^6 < (E.card:ℝ) →
    Nonempty (Cluster E S (Real.log (2*(S.card:ℝ)))) :=
  ⟨threshold, fun E S hn hon hden => cluster_at_threshold E S hn hon hden⟩

end
end EG.Hierarchy
