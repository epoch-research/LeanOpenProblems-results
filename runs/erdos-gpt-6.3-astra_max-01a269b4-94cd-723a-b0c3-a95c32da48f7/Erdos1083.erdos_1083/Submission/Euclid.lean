import Submission.Bright

/-! # Square roots and real approximation in the ultrapower -/

namespace Erdos1083
open Filter

private lemma star_sq_sqrt {I : Type} (V : Ultrafilter I) (f : I → ℝ)
    (h : 0 ≤ star V f) : (star V (fun i => Real.sqrt (f i))) ^ 2 = star V f := by
  have hf : ∀ᶠ i in (V : Filter I), 0 ≤ f i := Germ.coe_le.mp h
  exact Germ.coe_eq.mpr (hf.mono fun _ hi => Real.sq_sqrt hi)

lemma euclid_star {E : Type} (V : Ultrafilter (ℕ × E)) : Euclid (base V) := by
  constructor
  · intro x
    refine Germ.inductionOn x ?_
    intro f h
    exact ⟨_, star_sq_sqrt V f h⟩
  · rintro _ ⟨f, rfl⟩ h
    exact ⟨_, ⟨fun n => Real.sqrt (f n), rfl⟩, star_sq_sqrt V (fun i => f i.1) h⟩
  · intro x
    refine Germ.inductionOn x ?_
    rintro f ⟨N, hN⟩ n
    -- The image ultrafilter concentrates on a compact interval, so its limit
    -- gives a single real constant that works at every standard precision.
    have hb : ∀ᶠ i in (V : Filter (ℕ × E)), |f i| ≤ (N : ℝ) := Germ.coe_le.mp hN
    have hmem : Set.Icc (-(N : ℝ)) N ∈ Ultrafilter.map f V :=
      Ultrafilter.mem_map.mpr (hb.mono fun _ hi => abs_le.mp hi)
    obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
    rw [Ultrafilter.coe_map] at hr
    have ht : Tendsto f (V : Filter (ℕ × E)) (nhds r) := hr
    have he := Metric.tendsto_nhds.mp ht (1 / ((n : ℝ) + 1)) (by positivity)
    simp only [Real.dist_eq] at he
    exact ⟨star V (fun _ => r), ⟨fun _ => r, rfl⟩, Germ.coe_lt.mpr he⟩

end Erdos1083
