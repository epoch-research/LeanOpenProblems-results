import Submission.RawGuide
import Submission.RawJet

/-! # Packaging the raw scalar record count at uniform precision -/
namespace Erdos104.JetInterpolation.TC

open TauCeti

/-- For any actual algebraically closed constant field, a bound on separated
implicit-sheet witnesses, supplied at just one outer degree, controls all
finite contact lists on the curve. -/
theorem rawQuota {k F I : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [Infinite k]
    [CharZero F] [Fintype I] (hF : IsFunctionField k F) {q H K X S₀ : ℕ} (hH : 0 < H)
    (hK : 0 < K) (hq : 0 < q)
    (field : ∀ tests : Finset (Place k F), Nonempty (JetField hF tests X H))
    (test : PacketTest k F (highB (2*K) (8*(3*q))) S₀)
    (room : contactThreshold q (2*K) (4*(2*K)^3*S₀) 1 * (X+1)^2 ≤ Fintype.card I) :
    ScalarContact.Quota hF I q H K := by
  classical
  intro N T
  let D := (field (T.marks.image T.place)).some
  exact raw_count T D hH hK hq test room

/-- The coefficient in the global guide does not depend on the choice of
function field. -/
def guideSize (q K : ℕ) : ℕ :=
  let b := highB (2*K) (8*(3*q))
  contactThreshold q (2*K) (4*(2*K)^3*((b+1)*(4*b+2))) 1

theorem rawGuide_of_packets (q K : ℕ) (hq : 0 < q) (hK : 0 < K)
    (packets : ∀ {F : Type} [Field F] [Algebra ℂ F] (_hF : IsFunctionField ℂ F) (b : ℕ),
      PacketTest ℂ F b ((b+1)*(4*b+2))) : CurveDiagram.RawGuide q K (guideSize q K) := by
  intro F I _ _ _ hF X H hH fields room
  -- The raw count needs characteristic zero on the function field itself.
  let := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  exact rawQuota hF hH hK hq fields (packets hF _) room

end Erdos104.JetInterpolation.TC
