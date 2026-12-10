import Submission.HN.HNTemp.Virtual15
import Submission.HN.HNTemp.PacketDefs7

/-! Strict endpoint contacts and approximating paths as a virtual ribbon packet. -/
namespace Erdos508.Contact.StrictPacket
open HNRibbon

variable {D : Set ℂ} {L : ℝ} {s cut : ℕ → ℝ} (T : StrictPacket D L s cut)
    (outer : ∀ n k, ArcsNear (TriLocus D) (-L) (cut n) (rotO s n k))
    (inner : ∀ n k, ArcsNear (TriLocus D) (-L) (cut n) (rotI s n k))
include T outer inner

/-- Add the two approximating path families, keeping all strict contacts and tips unchanged. -/
def toRibbonPacket : HN15.RibbonPacket D (-L) cut (rotO s) (rotI s) where
  outer := outer
  inner := inner
  oo := T.oo
  oi := T.oi
  center := T.center
  tips := T.tips
  tips_mem := T.tips_mem
  tips_unit := T.tips_unit
  tip_cross := T.tip_cross

/-- A hue cover of the triangle locus contradicts properness on the open packet domain. -/
theorem false_of_cover {c : ℂ → Fin 3} (hE : IsOpen D) (hc : HN15.UnitProperOn c D)
    (hcov : TriLocus D ⊆ ⋃ i, HN15.hueOpen c D i) : False :=
  (T.toRibbonPacket outer inner).false_of_cover hE hc hcov

end Erdos508.Contact.StrictPacket
