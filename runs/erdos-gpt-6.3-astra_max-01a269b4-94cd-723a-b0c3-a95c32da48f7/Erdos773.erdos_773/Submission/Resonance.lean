import Submission.RSShift
import Submission.RSWeyl
import Submission.RSEdge
import Submission.RSIso
import Submission.RSDense
import Submission.RSLattice

/-! # Resonances of packet products -/
noncomputable section
namespace E773.GM

variable [Scale]

theorem resonance {W : Weights} (hw : BddW W) : Resonance W := by
  intro X Y hx hy h
  obtain ⟨S,hS,hp⟩ := denseForm hw X Y hx hy h
  exact isolate shortEdge X Y ⟨S,hS,fun p hq => weyl2 shiftTest 600 (by decide) (by decide) _ (hp p hq)⟩

theorem mean_resonance : MeanRes := meanRes (weyl2 shiftTest)

theorem radial_mean : RadMean := radMean (weyl2 shiftTest)

theorem radial_resonance : RadRes := radRes (weyl2 shiftTest)

end E773.GM
