import Submission.FrameLower713

/-!
# The loss term is negligible at the square-root degree scale

For growing orders with `d/√n → a` (in particular `a=1`) and `M/n² → 0`,
`frameError/n⁴ → 0`. Consequently the actual fraction of good ordered frames
tends to one. The formulations allow varying finite vertex types on any filter.
-/

noncomputable section
namespace FrameLower713
open Filter Finset DesignTrim713 QuadrangleLatin713
open scoped Classical Topology

/-- Loss as a polynomial in `a=d/√n`, `b=M/n²`, `t=1/√n`. -/
def scaledError (a b t : ℝ) : ℝ :=
  6*b + 4*a^3*t + 5*b*a^4 + 12*t^2 + 20*a^4*t^2 + 2*a^5*t

@[simp] theorem scaledError_zero (a : ℝ) : scaledError a 0 0 = 0 := by simp [scaledError]

theorem frameError_div (V : Type*) [Fintype V] (d m : ℕ) :
    (frameError (Fintype.card V) d m : ℝ) / orderR V^4 =
      scaledError ((d : ℝ) / scale V) ((m : ℝ) / orderR V^2) (scale V)⁻¹ := by
  unfold frameError scaledError
  push_cast
  change (6*(m : ℝ)*orderR V^2 + 4*orderR V^2*(d : ℝ)^3 + 5*m*d^4 + 12*orderR V^3 +
    20*orderR V*d^4 + 2*orderR V*d^5) / orderR V^4 = _
  rw [← scale_sq V]
  by_cases h : scale V = 0
  · simp [h]
  · field_simp

variable {ι : Type*} {l : Filter ι} {W : ι → Type*} [∀ i, Fintype (W i)]

/-- All six error terms together are `o(n⁴)` at the asserted scales. -/
theorem tendsto_frameErrorFraction {d m : ι → ℕ} {a : ℝ}
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (hd : Tendsto (fun i => (d i : ℝ) / scale (W i)) l (𝓝 a))
    (hm : Tendsto (fun i => (m i : ℝ) / orderR (W i)^2) l (𝓝 0)) :
    Tendsto (fun i => (frameError (Fintype.card (W i)) (d i) (m i) : ℝ) / orderR (W i)^4) l (𝓝 0) := by
  have ht := (tendsto_scale hn).inv_tendsto_atTop
  simp_rw [frameError_div]
  rw [← scaledError_zero a]
  unfold scaledError
  exact (((((hm.const_mul 6).add (((hd.pow 3).const_mul 4).mul ht)).add
    ((hm.const_mul 5).mul (hd.pow 4))).add ((ht.pow 2).const_mul 12)).add
    (((hd.pow 4).const_mul 20).mul (ht.pow 2))).add (((hd.pow 5).const_mul 2).mul ht)

/-- Fraction of all ordered four-tuples with a good collinear-diagonal witness. -/
def goodFraction {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := (goodCount G : ℝ) / orderR V^4

theorem goodCount_le_all {V : Type*} [Fintype V] (G : SimpleGraph V) :
    goodCount G ≤ Fintype.card V ^ 4 := by
  simpa only [goodCount,card_univ,Fintype.card_fun,Fintype.card_fin] using
    (card_filter_le (univ : Finset (Fin 4 → V)) (GoodFrame G))

theorem goodFraction_le_one {V : Type*} [Fintype V] (G : SimpleGraph V) : goodFraction G ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast goodCount_le_all G

/-- Asymptotic §2.1 in the same normalizations as `DesignTrim713.highDensity_trim`. -/
theorem tendsto_goodFraction (G : (i : ι) → SimpleGraph (W i)) {d : ι → ℕ} {a : ℝ}
    (hl : ∀ i, Linear (G i)) (hj : ∀ i, Fano713.J.Free (G i))
    (hdeg : ∀ i, (G i).maxDegree ≤ d i)
    (hn : Tendsto (fun i => Fintype.card (W i)) l atTop)
    (hd : Tendsto (fun i => (d i : ℝ) / scale (W i)) l (𝓝 a))
    (hm : Tendsto (fun i => (missingCount (G i) : ℝ) / orderR (W i)^2) l (𝓝 0)) :
    Tendsto (fun i => goodFraction (G i)) l (𝓝 1) := by
  have he := tendsto_frameErrorFraction hn hd hm
  have ho : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hlo := ho.sub he
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo ho _ (.of_forall fun i => goodFraction_le_one (G i))
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  change 1 - _ ≤ goodFraction (G i)
  rw [sub_le_iff_le_add, goodFraction, ← add_div, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast goodCount_lower_of_maxDegree (hl i) (hj i) (hdeg i)

end FrameLower713
