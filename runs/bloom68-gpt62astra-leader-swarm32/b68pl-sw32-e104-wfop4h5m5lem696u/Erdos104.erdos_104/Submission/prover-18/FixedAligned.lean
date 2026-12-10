import Submission.FixedQuota
import Submission.AlikeQuota

/-! # Family-level identical-profile extraction in the chosen normalized frame -/

namespace Erdos104.FixedQuota

open Finset PolarScores FixedScores
attribute [local instance] Classical.decEq Classical.propDecidable
universe u g i a b c t
variable {ι : Type t} (r : ι → Fiber.{u,g,i,a,b,c})

/-- The fixed-quota family split for pointwise identical majority profiles.
Only caps and the two active site injections are needed: no center injection,
field-algebraic-closure property, or cross-roster disjointness is assumed. -/
theorem aligned_split {k : ℕ} (caps : ∀ t, let P := (r t).P
      Cap P.E P.b P.c k ∧ Cap P.E P.c P.a k ∧ Cap P.E P.b P.a k)
    (iy : ∀t, Set.InjOn (r t).P.y ((r t).P.E.image (r t).P.b))
    (iz : ∀t, Set.InjOn (r t).P.z ((r t).P.E.image (r t).P.c)) :
    Split r (fun t ↦ (r t).P.Aligned (r t).v) (fun t ↦ (r t).P.Same (r t).v)
      (fun T t ↦ (r t).P.Scalar (r t).v T) := by
  intro j _
  refine ⟨AlikeQuota.highCost j k, fun h _ ↦
    ⟨AlikeQuota.lowCost j k, AlikeQuota.scalarCap j k h, AlikeQuota.nextSize j k h, ?_⟩⟩
  intro t S hS n hn wn rich halign
  let P := (r t).P
  obtain ⟨s,o,w,hs,hnorm,halike⟩ := halign
  let Q := P.coords s o w
  obtain ⟨bc,ca,ba⟩ := caps t
  have fy : Set.InjOn Q.y (S.image P.b) :=
    (AlikeQuota.frame_injective hs).comp_injOn ((iy t).mono (by exact image_subset_image hS))
  have fz : Set.InjOn Q.z (S.image P.c) :=
    (AlikeQuota.frame_injective hs).comp_injOn ((iz t).mono (by exact image_subset_image hS))
  obtain ⟨N,hN,high | low⟩ := AlikeQuota.extract (r t).v S P.a P.b P.c Q.x Q.y Q.z Q.q h hn wn rich
    (cap_restrict bc hS) (cap_restrict ca hS) (cap_restrict ba hS) fy fz hnorm halike
  · exact ⟨N,hN,Or.inl ⟨high.1,high.2.1,s,o,w,hs,fun e he ↦ hnorm e (hN he),
      fun e he ↦ halike e (hN he),high.2.2⟩⟩
  · exact ⟨N,hN,Or.inr low⟩

end Erdos104.FixedQuota
