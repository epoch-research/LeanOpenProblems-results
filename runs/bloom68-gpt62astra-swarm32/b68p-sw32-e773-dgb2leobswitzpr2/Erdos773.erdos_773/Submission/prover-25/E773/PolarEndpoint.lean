import Submission.E773.PolarZoom
import Submission.E773.StructuralLaw14

/-! The prescribed ray construction discharges the purely structural input law. -/

namespace E773.Polar7

theorem structuralLaw : StructuralLaw := by
  obtain ⟨C,h⟩ := full_cloud_of_syncData
  exact ⟨C, fun X Y Z hK hl hP _ hs => h X Y Z hK hl hP hs⟩

end E773.Polar7
