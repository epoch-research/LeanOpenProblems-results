import Submission.HNSix.Finish
import Submission.HNSix.CoverDegree

namespace HNSix.Degree
open Set

/-- With the indicated local strong-palette and regular closed-carrier properties,
these five planar sets cannot cover the plane. -/
theorem impossible_of_local {F : H → Set ℂ} {W : ℂ → H → H → Prop}
    (closed : ∀ i, IsClosed (F i)) (cover : ∀ x, ∃ i, x ∈ F i)
    (weakLocal : Blocks.WeakLocal F (fun x => {e | W x e.1 e.2}))
    (symm : ∀ x a b, W x a b → W x b a)
    (component : ∀ i, ∀ x ∈ F i, ∀ y ∈ connectedComponentIn (F i) x, dist x y ≤ 1)
    (localFill : ∀ x, Fills (fun a b => x ∈ F a ∧ x ∈ F b ∧ a ≠ b ∧ ¬W x a b))
    (sep : FaceSep F W) : False :=
  no_cover_of_finish (fun m D => finish_impossible m D) closed cover weakLocal symm component localFill sep

end HNSix.Degree
