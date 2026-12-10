import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The metric promotion step in pivot coordinates: even at a singular-looking
physical configuration, *every* sufficiently close realization is a model value
if independent equations and the model supply the two indicated rank tests. -/

open Filter Set Topology
namespace E101.Terminal

variable {E U V P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- `f` is the independent block of constraints; `coord` selects complementary
coordinates on the realization, `model` parametrizes exact solutions. In finite
dimensions one selects these rows/coordinates by ordinary Gaussian elimination. -/
theorem local_model_of_pivots (model : P → E) (coord : E → U) (f : E → V) (p : P)
    (D : E ≃L[ℝ] U × V) (hD : HasStrictFDerivAt (fun x => (coord x, f x))
      (D : E →L[ℝ] U × V) (model p))
    (Dmodel : P →L[ℝ] U) (hM : HasStrictFDerivAt (coord ∘ model) Dmodel p)
    (surj : Dmodel.range = ⊤) (hc : ContinuousAt coord (model p))
    (hm : ContinuousAt model p) (v : V) (sol : ∀ᶠ a in 𝓝 p, f (model a) = v) :
    ∀ᶠ x in 𝓝 (model p), f x = v → x ∈ range model := by
  let J := hD.toOpenPartialHomeomorph (fun x => (coord x, f x))
  have hS : J.source ∈ 𝓝 (model p) := J.open_source.mem_nhds hD.mem_toOpenPartialHomeomorph_source
  let A := {a | model a ∈ J.source ∧ f (model a) = v}
  have ha : A ∈ 𝓝 p := inter_mem (hm hS) sol
  have hi : (coord ∘ model) '' A ∈ 𝓝 (coord (model p)) := by
    rw [show 𝓝 (coord (model p)) = map (coord ∘ model) (𝓝 p) from (hM.map_nhds_eq_of_surj surj).symm]
    exact image_mem_map ha
  filter_upwards [hS, hc hi] with x hx hy
  intro hfx
  obtain ⟨a, ha, he⟩ := hy
  refine ⟨a, J.injOn ha.1 hx ?_⟩
  exact Prod.ext he (ha.2.trans hfx.symm)

end E101.Terminal
