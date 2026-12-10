import Submission.ThreeSupportModel104
import Submission.CollisionForm104
import Submission.NoSeparated8

/-! # Both true-circle tests on the samplers of the two-pass model -/

namespace Erdos104.ESCapture.ThreeSupport
open CircleThird SupportedSampling Erdos104.Section

/-- The full collision subtype, with its null class label, on any given first-pass sample. -/
theorem initial8 : InitialLaw := by
  intro N M F D R S
  exact commonThird_support M (pairs M) S (projection M) NullLab
    R.grow R.subset R.size R.separates R.cert

/-- The class equations and support circuits refer to the same four inputs and third
primary. Apply the signed differential relation to record zero of that very sample. -/
theorem terminal8_of_samples (hN : ∀ (M : ℕ → Mark) (N : ℕ → ℕ) (G : ClassSample N M),
    letI := G.sam.baseTop ℂ
    NoAbelLaw (FieldAt U ℂ) (FieldAt G.sam.V ℂ)) : Terminal := by
  intro N M F D G R
  let B := array M G.kept (projection M) G.lab
  let := G.sam.baseTop ℂ
  let := B.baseClass G.sam
  let := B.classTop G.sam
  have : IsScalarTower (FieldAt U ℂ) (FieldAt (B.classU G.sam) ℂ) (FieldAt G.sam.V ℂ) :=
    B.tower G.sam
  let := charZero_germs U ℂ
  let := charZero_germs G.sam.V ℂ
  let := algClosed_germs G.sam.V ℂ
  have h := G.generic
  have hc := commonThird_support M G.kept G.sam (projection M) G.lab
    R.grow R.subset R.size R.separates R.cert
  have hNo := hN M N G
  exact noSeparated M G.kept G.sam (projection M) G.lab R 0 hNo (h.separated_form hc)

/-- Field-only entry: `@Erdos104.Section.noAbelLaw` from `NoAbel15` has precisely
this interface. The stage field instances and the stage-to-record algebra are supplied here. -/
theorem terminal8_of_noAbelLaw (law : ∀ {k L : Type} [Field k] [Field L] [Algebra k L]
    [IsAlgClosed k] [CharZero k], NoAbelLaw k L) : Terminal := by
  apply terminal8_of_samples
  intro M N G
  let := G.sam.baseTop ℂ
  let := algClosed_germs U ℂ
  let := charZero_germs U ℂ
  exact law

end Erdos104.ESCapture.ThreeSupport
