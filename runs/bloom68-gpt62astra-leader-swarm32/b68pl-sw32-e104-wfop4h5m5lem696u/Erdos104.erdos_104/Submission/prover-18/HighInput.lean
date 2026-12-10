import Submission.GaugeSnapshot
import Submission.RawQuota

/-! The sparse-curve input at the top of the function-field gauge reduction. -/
namespace Erdos104.GaugeLayer.Diagram
open TauCeti Finset Erdos104.FunctionHeight
universe u v w

/-- All high-configuration data share the same site and original mark labels and one
ordinary real chart. `H` is an integer site-height cap, `R` a fixed high multiplier. -/
structure HighInput {F I E : Type*} [Field F] [Algebra ℂ F] [Fintype I] [Fintype E]
    (hF : IsFunctionField ℂ F) (D : Diagram F I E) (K L R H : ℕ) where
  marks : Finset E
  cap : D.PairCap K
  snap : D.Snapshot
  pos : 0 < H
  raw_z : ∀ i, height hF (D.z i) ≤ H
  raw_w : ∀ i, height hF (D.w i) ≤ H
  dense : (Fintype.card I)^2 ≤ L*marks.card
  high : ∀ e ∈ marks, ∃ a b : Fin 3, a ≠ b ∧ (H:ℤ) < (R:ℤ)*height hF (D.chord (D.site e a) (D.site e b))

/-- Given the finite `q,c,N`, the only supplementary requirement beyond high input
and size is a regular scalar contact quota on the same site type. -/
def ContactCut (K L R q c N : ℕ) : Prop :=
  ∀ {F : Type u} {I : Type v} {E : Type w} [Field F] [Algebra ℂ F] [Fintype I] [Fintype E]
    {hF : IsFunctionField ℂ F} {D : Diagram F I E} {H : ℕ}, HighInput hF D K L R H →
    N ≤ Fintype.card I → Erdos104.ScalarContact.Quota hF I q H c → False

end Erdos104.GaugeLayer.Diagram
