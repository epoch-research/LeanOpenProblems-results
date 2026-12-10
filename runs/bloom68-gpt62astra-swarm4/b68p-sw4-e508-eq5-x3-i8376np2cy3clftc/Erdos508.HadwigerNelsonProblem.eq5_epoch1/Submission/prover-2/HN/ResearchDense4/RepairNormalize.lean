import Submission.HN.ResearchDense4.Base

/-! Regularizing open cores commutes with disjointness and translated disjointness. -/
namespace HN4.Chart
open Set

private theorem paint_disjoint_regular {s t : Set Plane} (h : Disjoint s t) (ht : IsOpen t) :
    Disjoint (interior (closure s)) (interior (closure t)) :=
  ((((h.closure_left ht).mono_left interior_subset).closure_right isOpen_interior).mono_right interior_subset)

private theorem paint_closure_regular {s : Set Plane} (hs : IsOpen s) :
    closure (interior (closure s)) = closure s :=
  (closure_minimal interior_subset isClosed_closure).antisymm (closure_mono (interior_maximal subset_closure hs))

/-- Form the regular chart of a dense proper open painting. -/
def normalizePaint (U : Label → Set Plane) (ho : ∀ i, IsOpen (U i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hden : Dense (⋃ i, U i))
    (hp : ∀ {i x y}, x ∈ U i → y ∈ U i → dist x y ≠ 1) : Chart where
  U i := interior (closure (U i))
  opened _ := isOpen_interior
  regular i := congrArg interior (paint_closure_regular (ho i))
  disj _ j h := paint_disjoint_regular (hd h) (ho j)
  dense := hden.mono (iUnion_mono (fun i => interior_maximal subset_closure (ho i)))
  proper {i x y} hx hy he := by
    let e := Homeomorph.addRight (y-x)
    have hd' : Disjoint (U i) (e ⁻¹' U i) := by
      apply disjoint_left.mpr
      intro z hz hz'
      apply hp hz (show e z ∈ U i from hz')
      change dist z (z+(y-x)) = 1
      simpa only [Complex.dist_eq,show z-(z+(y-x))=x-y by abel] using he
    have h := disjoint_left.mp (paint_disjoint_regular hd' ((ho _).preimage e.continuous)) hx
    rw [← e.preimage_closure, ← e.preimage_interior] at h
    exact h (show e x ∈ interior (closure (U i)) from (show e x = y from by change x+(y-x)=y; abel) ▸ hy)

@[simp] theorem F_normalizePaint (U : Label → Set Plane) (ho hd hden hp) (i : Label) :
    (normalizePaint U ho hd hden hp).F i = closure (U i) := paint_closure_regular (ho i)

end HN4.Chart
