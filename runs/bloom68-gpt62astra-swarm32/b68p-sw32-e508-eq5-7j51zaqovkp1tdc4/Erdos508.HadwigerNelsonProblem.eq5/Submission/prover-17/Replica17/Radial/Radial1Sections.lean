import Submission.Replica17.Radial.Radial6
import Submission.Replica17.Radial.Projection8

/-! # Using a `Radial1.Mean` on bounded, compactly supported sections -/

namespace Radial1.Mean

/-- Use the same functional on sections: `Nice.bounds` supplies the `Small` hypotheses. -/
def toSections (L : Radial1.Mean) : Radial6.Mean where
  app := L.app
  add hf hg := L.add hf.bounds hg.bounds
  smul c {_} hf := L.smul c hf.bounds
  pos hf h₀ := L.pos hf.bounds h₀
  translate s {_} hf := L.trans hf.bounds s

@[simp] theorem toSections_app (L : Radial1.Mean) : L.toSections.app = L.app := rfl

end Radial1.Mean
