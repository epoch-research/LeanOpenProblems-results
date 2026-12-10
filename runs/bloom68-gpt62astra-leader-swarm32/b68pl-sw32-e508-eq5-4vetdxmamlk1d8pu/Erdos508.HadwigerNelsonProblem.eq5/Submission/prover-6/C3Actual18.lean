import Submission.C3Arms18
import Submission.Honest6

/-! # The impossibility of a three-arm continuum junction in five colors -/

open Set Filter Topology Metric

namespace HN

/-- Three distinct colors with a nondegenerate common interface arm for each pair
cannot meet at a single point of the dense-open five-color model.  Arm `T j` belongs to
the two colors `colors i` with `j ≠ i`. -/
theorem noC3Actual18 (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i))
    (c : ℂ → Fin 5) (hc : ∀ z w : ℂ, ‖z-w‖ = 1 → c z ≠ c w)
    (hcU : ∀ i z, z ∈ U i → c z = i) (hcl : ∀ z, z ∈ closure (U (c z)))
    {x : ℂ} (colors : Fin 3 → Fin 5) (hcolors : Function.Injective colors)
    (T : Fin 3 → Set ℂ) (hx : ∀ j, x ∈ T j) (hpre : ∀ j, IsPreconnected (T j))
    (hnon : ∀ j, (T j).Nontrivial) (hpair : ∀ j i, j ≠ i → T j ⊆ closure (U (colors i))) : False := by
  apply DenseC3.no_three_arms U hO c hc hcU hcl colors hcolors T hx hpre hnon hpair
  intro a b p y hy hp hq
  apply HN.binary_locally_constant (fun q ↦ c (x + q)) _ hy hp hq
  intro z w h
  apply hc
  simpa [dist_eq_norm] using h

end HN
