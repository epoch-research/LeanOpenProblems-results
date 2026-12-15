import Submission.LawBase

/-! Independent resampling on a finite set of coordinates. -/
namespace Erdos66
namespace Law
open Finset

def Resample : Prop := ∀ {V W : Type} (s : Finset V) (L : V → Law W),
  ∃ ν : (V → W) → Law (V → W),
    (∀ ω, (ν ω).Indep s L) ∧
    (∀ ω (f g : (V → W) → ℝ), (∀ x, (∀ i ∉ s, x i = ω i) → f x = g x) →
      (ν ω).avg f = (ν ω).avg g) ∧
    (∀ μ : Law (V → W), μ.Indep s L → ∀ f, μ.avg (fun ω ↦ (ν ω).avg f) = μ.avg f)

lemma Indep.mono {V W : Type} {s t : Finset V} {L : V → Law W} {μ : Law (V → W)}
    (h : μ.Indep s L) (ht : t ⊆ s) : μ.Indep t L := fun i hi ↦ h i (ht hi)

end Law
end Erdos66
