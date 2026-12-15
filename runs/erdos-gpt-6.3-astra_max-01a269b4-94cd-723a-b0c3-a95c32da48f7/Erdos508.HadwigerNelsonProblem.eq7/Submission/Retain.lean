import FormalConjecturesUtil

/-! # Retaining membership in Borel sets along small translations -/

namespace Erdos508.Average
open MeasureTheory Filter Set Topology Metric
open scoped ENNReal
noncomputable section

lemma loss {B : Set ℂ} (h : MeasurableSet B) (n : ℕ) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∀ᶠ d in 𝓝 (0:ℂ), volume {z ∈ closedBall (0:ℂ) n | z ∈ B ∧ z+d ∉ B} ≤ ε := by
  let A := closedBall (0:ℂ) n ∩ B
  have ma : MeasurableSet A := measurableSet_closedBall.inter h
  have fa : volume A ≠ ⊤ := (measure_mono inter_subset_left |>.trans_lt measure_closedBall_lt_top).ne
  have ep : ε/2 ≠ 0 := by rw [div_eq_mul_inv];exact mul_ne_zero he (ENNReal.inv_ne_zero.mpr (by simp))
  obtain ⟨K,hk,hc,hb⟩ := ma.exists_isCompact_sdiff_lt fa ep
  obtain ⟨O,ho,op,_,hl⟩ := hc.measurableSet.exists_isOpen_sdiff_lt
    (μ := volume) hc.measure_lt_top.ne ep
  obtain ⟨U,V,_,ov,hu,hv,sub⟩ := generalized_tube_lemma hc (isCompact_singleton (x := (0:ℂ)))
    (op.preimage (show Continuous (fun p : ℂ × ℂ => p.1+p.2) by fun_prop)) (by
      rintro ⟨x,d⟩ ⟨hx,hd⟩
      change d = 0 at hd
      change x + d ∈ O
      simpa only [hd,add_zero] using ho hx)
  filter_upwards [ov.mem_nhds (hv rfl)] with d hd
  calc
    _ ≤ volume ((A \ K) ∪ (fun z => z+d) ⁻¹' (O \ K)) := by
      apply measure_mono
      rintro z ⟨hz,hz',hz''⟩
      by_cases m : z ∈ K
      · right;exact ⟨sub (a := (z,d)) ⟨hu m,hd⟩,fun e => hz'' (hk e).2⟩
      · left;exact ⟨⟨hz,hz'⟩,m⟩
    _ ≤ volume (A \ K) + volume ((fun z => z+d) ⁻¹' (O \ K)) := measure_union_le ..
    _ ≤ ε := by rw [measure_preimage_add_right];exact (add_le_add hb.le hl.le).trans (ENNReal.add_halves ε).le

lemma retain {I : Type} [Finite I] (B : I → Set ℂ) (m : ∀ i, MeasurableSet (B i))
    {d : ℕ → ℂ} (hd : Tendsto d atTop (𝓝 0)) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      ∀ᵐ z : ℂ, ∀ i, z ∈ B i → ∀ᶠ n in atTop, z+d (r n) ∈ B i := by
  have ex (n : ℕ) : ∃ k : ℕ, n ≤ k ∧ ∀ i,
      volume {z ∈ closedBall (0:ℂ) n | z ∈ B i ∧ z+d k ∉ B i} ≤ (2⁻¹:ℝ≥0∞)^n := by
    apply ((eventually_ge_atTop n).and (hd.eventually (eventually_all.mpr
      (fun i => loss (m i) n (ε := (2⁻¹:ℝ≥0∞)^n) (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))))))).exists
  choose r hr h using ex
  refine ⟨r,tendsto_atTop_mono hr tendsto_id,ae_all_iff.mpr fun i => ?_⟩
  let S (n : ℕ) := {z ∈ closedBall (0:ℂ) n | z ∈ B i ∧ z+d (r n) ∉ B i}
  have e : ∑' n, volume (S n) ≠ ⊤ := ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two];simp)
    (ENNReal.tsum_le_tsum (fun n => h n i))
  filter_upwards [ae_eventually_notMem e] with z hz u
  filter_upwards [hz, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖z‖)] with n hn hw
  exact by_contra fun ne => hn ⟨mem_closedBall_zero_iff.mpr hw,u,ne⟩

end
end Erdos508.Average
