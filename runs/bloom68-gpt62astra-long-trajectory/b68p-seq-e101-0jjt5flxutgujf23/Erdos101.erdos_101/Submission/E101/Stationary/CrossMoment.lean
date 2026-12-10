import Submission.E101.Stationary.BoxMean

/-! # Recover a first moment from a finite pathwise box density

The macroscopic limit is not assumed to be an L¹ limit. Apply BoxMean first
to bounded truncations, compare on a common subsubsequence, then use monotone
convergence. Only now is it legitimate to apply BoxMean to the full count.
-/

namespace E101.Stationary
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] in
private theorem mono_square_mean {f g : Ω → ℝ} (hle : ∀ x, f x ≤ g x) (n : ℕ) (x : Ω) :
    latticeBoxMean f 0 n n x ≤ latticeBoxMean g 0 n n x := by
  simp only [latticeBoxMean_eq_sum]; gcongr with i _ j _; exact hle _

/-- No second moment, no integrability hypothesis on `C`. A finite a.e.
count and a deterministic macroscopic box density suffice. -/
theorem PairErgodic.lintegral_eq_of_crossBoxLimit
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
    {C : Ω → ℝ≥0∞} (hm : AEMeasurable C μ) (hf : ∀ᵐ x ∂μ, C x < ∞) {d : ℝ≥0∞} (hd : d < ∞)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hbox : ∀ᵐ x ∂μ, Tendsto
      (fun i => latticeBoxMean (fun z => (C z).toReal) 0 (k i) (k i) x) atTop (𝓝 d.toReal)) :
    (∫⁻ x, C x ∂μ) = d := by
  have sub (f : Ω → ℝ) (hI : Integrable f μ) : ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ x ∂μ,
      Tendsto (fun i => latticeBoxMean f 0 (k (l i)) (k (l i)) x) atTop (𝓝 (∫ z, f z ∂μ)) := by
    obtain ⟨l,hl,he⟩ := erg.exists_latticeBoxMean_subseq (fun _ : Unit => hI) (fun _ _ => 0) (fun _ => hk) (fun _ => hk)
    exact ⟨l,hl,he.mono fun x hx => hx ()⟩
  let f (n : ℕ) (x : Ω) := min (C x).toReal (n:ℝ)
  have hnn n x : 0 ≤ f n x := le_min ENNReal.toReal_nonneg n.cast_nonneg
  have hme n : AEMeasurable (f n) μ := hm.ennreal_toReal.min aemeasurable_const
  have hI n : Integrable (f n) μ := (integrable_const (n:ℝ)).mono' (hme n).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn _ _)]; exact min_le_right ..)
  have bound (n : ℕ) : (∫ z, f n z ∂μ) ≤ d.toReal := by
    obtain ⟨l,hl,he⟩ := sub _ (hI n)
    obtain ⟨x,hx,hfull⟩ := (he.and hbox).exists
    exact le_of_tendsto_of_tendsto' hx (hfull.comp hl.tendsto_atTop)
      fun _ => mono_square_mean (fun z => min_le_left ..) _ x
  have hbound : (∫⁻ x, C x ∂μ) ≤ d := calc
    _ = ∫⁻ x, ⨆ n, ENNReal.ofReal (f n x) ∂μ := by
      apply lintegral_congr_ae; filter_upwards [hf] with x hx
      apply le_antisymm
      · obtain ⟨n,hn⟩ := exists_nat_ge (C x).toReal
        exact le_iSup_of_le n (by simp [f, min_eq_left hn, ENNReal.ofReal_toReal hx.ne])
      · exact iSup_le fun n => (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ENNReal.ofReal_toReal_le
    _ = ⨆ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂μ := lintegral_iSup' (fun n => (hme n).ennreal_ofReal)
      (ae_of_all _ fun x _ _ h => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr h)))
    _ ≤ d := iSup_le fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (ae_of_all _ (hnn n)), ← ENNReal.ofReal_toReal hd.ne]
      exact ENNReal.ofReal_le_ofReal (bound n)
  have hfinite := hbound.trans_lt hd
  obtain ⟨l,hl,he⟩ := sub _ (integrable_toReal_of_lintegral_ne_top hm hfinite.ne)
  obtain ⟨x,hx,hfull⟩ := (he.and hbox).exists
  apply (ENNReal.toReal_eq_toReal_iff' hfinite.ne hd.ne).mp
  rw [← integral_toReal hm hf]
  exact tendsto_nhds_unique hx (hfull.comp hl.tendsto_atTop)

end
end E101.Stationary
