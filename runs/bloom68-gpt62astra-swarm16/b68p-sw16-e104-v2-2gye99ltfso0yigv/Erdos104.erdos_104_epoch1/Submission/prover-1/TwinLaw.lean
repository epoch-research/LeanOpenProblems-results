import Submission.TwinPower
import Submission.TwinLayoutPort
/-! Paired circumcircles. -/
namespace Erdos104.TwinPower
open Finset
attribute [local instance low] Classical.propDecidable
theorem names_of_port {J : ℕ} (port : TwinNames.Port J) : Names J := by
  classical
  intro n K L hK hKn Q a b c r x ha hb hc marks hd
  obtain ⟨l,s,wa,wb,na,nb,vis⟩ := port Q a b c r x univ n K hK hKn ha hb marks
  refine ⟨l,s,hc,TwinPhysical.ab_two marks.ordinary univ,fun u _ => ?_,fun v _ => ?_,?_,?_,fun v _ => ?_,?_⟩
  · convert wa u using 1
    congr 1
    ext z; simp [TwinBoxes.Layout.aPart]
  · convert wb v using 1
    congr 1
    ext z; simp [TwinBoxes.Layout.bPart]
  · convert na using 1
    congr 1
    congr 1
    ext z; simp [TwinBoxes.Layout.aNames]
  · convert nb using 1
    congr 1
    congr 1
    ext z; simp [TwinBoxes.Layout.bNames]
  · convert vis v using 1
    congr 1
    congr 1
    ext z; simp [TwinBoxes.Layout.visits,TwinBoxes.Layout.key]
  · simpa using hd
theorem centerLaw_of_port {J : ℕ} (port : TwinNames.Port J) (one : ∀m,∃C d,F96SupportLift.OnePower m C d) :
    ∃ C d, F96OrdinaryWall.CenterLaw C d := centerLaw (names_of_port port) one
end Erdos104.TwinPower
