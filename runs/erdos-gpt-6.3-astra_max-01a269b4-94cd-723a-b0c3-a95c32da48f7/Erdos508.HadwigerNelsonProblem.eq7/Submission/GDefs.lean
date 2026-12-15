import Submission.GCore

/-! # Angular traces -/
namespace Erdos508.Geom
open Real Set Metric Topology Filter
noncomputable section

def u (t : ℝ) : ℂ := ⟨Real.cos (t*(π/3)), Real.sin (t*(π/3))⟩

def sn (s t : ℝ) : ℝ := Real.sin ((s-t)*(π/3))

namespace Cover
variable (C : Cover)

def P (p : ℂ) (t : ℝ) := C.L (p + u t)

def Good (p : ℂ) (t : ℝ) := ∀ᶠ s in 𝓝 t, C.P p s = C.P p t

def Live (p : ℂ) (t : ℝ) (i : Hue) := ∀ᶠ s in 𝓝 t, i ∈ C.P p s

def Meets (p : ℂ) (t : ℝ) (A : Set Hue) := ∃ i ∈ A, i ∈ C.P p t

end Cover
end
end Erdos508.Geom
