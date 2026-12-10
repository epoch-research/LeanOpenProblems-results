import FormalConjecturesUtil

/-!
# Transporting finite families of routing requests
The dense-core argument has two different finite index sets (request indices and tags for
simultaneous-avoidance constraints) and a separate set of dangling portal requests.  This module
contains the cardinality, transport, and null-request lemmas for a single simultaneous call to
the edge-disjoint path router.
-/
namespace Erdos184.Dispatch
open SimpleGraph
open scoped Classical
variable {I J K V B : Type*}

/-- Number of indices satisfying a predicate, using classical decidability. -/
noncomputable def count [Fintype I] (p : I → Prop) : ℕ := (Finset.univ.filter p).card

@[simp] lemma count_false [Fintype I] : count (fun _ : I => False) = 0 := by simp [count]

lemma count_sum [Fintype I] [Fintype J] (p : I ⊕ J → Prop) :
    count p = count (p ∘ Sum.inl) + count (p ∘ Sum.inr) := by
  classical
  unfold count
  rw [← Finset.card_disjSum]
  congr 1
  ext (i | j) <;> simp

end Erdos184.Dispatch
