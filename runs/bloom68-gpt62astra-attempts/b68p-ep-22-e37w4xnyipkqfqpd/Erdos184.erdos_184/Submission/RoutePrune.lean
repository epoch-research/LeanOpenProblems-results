import Submission.RouteBall
import Submission.RandomEdgeCount

/-! # A large short-path core after deleting an edge finset

The budget used by the witness lemmas really is the number of *unordered* deleted
edges. On opposite sides of a cut every escaping edge is counted just once.
-/

namespace EG.Routing
noncomputable section
open Finset
open ElementaryBucketSampling (ext countTo expansion_after_budget pruneAbove)
variable {V : Type*} [DecidableEq V]

/-- No surviving edge escapes `X` and its residual external neighborhood. -/
theorem residual_boundary_le (E F : Edges V) (Q X : Finset V) :
    countTo (nb E Q) X (Q \ (X ∪ ext (nb (E \ F) Q) Q X)) ≤ sz F := by
  let Y := Q \ (X ∪ ext (nb (E \ F) Q) Q X)
  have hdis : Disjoint X Y := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hy).2 (mem_union_left _ hx)
  change countTo (nb E Q) X Y ≤ _
  rw [Random.countTo_eq_crossing _ (show Y ⊆ Q from sdiff_subset) hdis]
  apply Nat.cast_le.mpr; apply card_le_card
  intro e he
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp he
  obtain ⟨hmem,hE⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hmem
  obtain ⟨hyQ,hyout⟩ := mem_sdiff.mp hy
  by_contra hnF
  have hny : y ∈ nb (E \ F) Q x := mem_filter.mpr ⟨hyQ,mem_sdiff.mpr ⟨hE,hnF⟩⟩
  exact hyout (mem_union_right _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hny⟩,
    mem_sdiff.mpr ⟨hyQ,fun hh => hyout (mem_union_left _ hh)⟩⟩))

/-- Pruning plus the diameter bound, with the actual list-valued residual paths. -/
theorem shortPaths_after_deletion (E F : Edges V) (Q : Finset V) {α u : ℝ} {n : ℕ}
    (hQn : Q.card ≤ n) (hα : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u) (hcut : Cut E Q α u)
    (hbudget : sz F / u ≤ α * sz Q / 20) :
    ∃ P ⊆ Q, sz P ≤ sz F/u ∧ ∀ x ∈ Q \ P, ∀ y ∈ Q \ P,
      ∃ l, ShortPath (E \ F) (Q \ P) (lengthBound n α) x y l := by
  have h := expansion_after_budget (nb E Q) (nb (E \ F) Q) Q (E := sz F) hcut
    (fun X _ => residual_boundary_le E F Q X)
  obtain ⟨P,hPQ,hP,hG⟩ := pruneAbove (nb (E \ F) Q) Q (z := sz F/u) hα hα1
    (div_nonneg (Nat.cast_nonneg _) hu.le) hbudget fun X hX hne hhalf hlarge =>
      h X hX hne hhalf (by rw [mul_comm]; exact (div_le_iff₀ hu).mp hlarge)
  exact ⟨P,hPQ,hP,fun _ hx _ hy => shortPath_of_expansion
    ((card_le_card (sdiff_subset : Q \ P ⊆ Q)).trans hQn) hα hα1 hG hx hy⟩

end
end EG.Routing
