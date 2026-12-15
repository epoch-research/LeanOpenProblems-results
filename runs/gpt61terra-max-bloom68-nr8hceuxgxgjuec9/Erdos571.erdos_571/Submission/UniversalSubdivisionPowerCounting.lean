import Submission.UniversalSubdivisionPower

/-!
# Exact counts of the disjoint rooted powers

When the old roots are independent, an edge in a powered graph comes from a
unique petal.  This gives exact edge counts, including at power zero, rather
than only a cardinality bound.
-/

open Finset SimpleGraph
open scoped Classical
open E571RootedPower

namespace E571UniversalSubdivision

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Every oriented edge of the powered graph comes from a petal, with the
same orientation as the original edge. -/
theorem edgeLift_surjective (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (p : ℕ) : Function.Surjective (fun z : Fin p × Edge F c => edgeLift F c U p z.1 z.2) := by
  intro e
  have ha := edge_adj e
  rcases ha with ⟨i,x,y,hxy,hx,hy⟩
  have hcx : c x = false := by
    have h := edge_left_color e
    rw [← hx, powerSide_copy] at h
    exact h
  have hcy : c y = true := by
    have h := edge_right_color e
    rw [← hy, powerSide_copy] at h
    exact h
  let f : Edge F c := ⟨(x,y),hxy,hcx,hcy⟩
  refine ⟨(i,f), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hx
  · exact hy

/-- Under root-independence the powered graph has exactly `p` times as many
edges as the pattern. -/
theorem power_edge_card (F : SimpleGraph W) (c : W → Bool) (U : Finset W)
    (p : ℕ) (hcover : RootCover F U)
    (hc : ∀ ⦃x y⦄, F.Adj x y → c x ≠ c y) :
    (E571RootedPower.graph F U p).edgeFinset.card = p * F.edgeFinset.card := by
  have hequiv : (Fin p × Edge F c) ≃
      Edge (E571RootedPower.graph F U p) (powerSide c U p) :=
    Equiv.ofBijective (fun z => edgeLift F c U p z.1 z.2)
      ⟨edgeLift_injective F c U p hcover, edgeLift_surjective F c U p⟩
  have hcard := Fintype.card_congr hequiv
  rw [Fintype.card_prod, Fintype.card_fin, card_edge F c hc,
    card_edge (E571RootedPower.graph F U p) (powerSide c U p)
      (powerSide_proper F c U p hc)] at hcard
  exact hcard.symm

end E571UniversalSubdivision
