import Mathlib

/-! # Measurable independent sets avoid limiting shifts -/

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace HN

private theorem unit_shift_finite_closed {A : Set ℂ} (hA : MeasurableSet A)
    (hμA : volume A ≠ ∞) : IsClosed {d : ℂ | ∀ᵐ z ∂volume, ¬(z ∈ A ∧ z + d ∈ A)} := by
  classical
  let f : Lp ℝ 2 (volume : Measure ℂ) := indicatorConstLp 2 hA hμA 1
  let tr (d : ℂ) : C(ℂ,ℂ) := ⟨fun z => z+d, continuous_id.add continuous_const⟩
  have htr : Continuous tr := ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous (fun p : ℂ × ℂ => p.2+p.1) from continuous_snd.add continuous_fst)
  have hmp (d : ℂ) : MeasurePreserving (tr d) volume volume := measurePreserving_add_right volume d
  let g (d : ℂ) := Lp.compMeasurePreserving (tr d) (hmp d) f
  have hg : Continuous g := continuous_const.compMeasurePreservingLp htr hmp (by norm_num)
  have split (d : ℂ) : (∀ᵐ z ∂volume, ¬(z ∈ A ∧ z+d ∈ A)) ↔ inner ℝ f (g d) = 0 := by
    have hf0 : ⇑f =ᵐ[volume] A.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
    have hg0 : ⇑(g d) =ᵐ[volume] fun z => A.indicator (fun _ => (1:ℝ)) (z+d) :=
      (Lp.coeFn_compMeasurePreserving f (hmp d)).trans ((hmp d).quasiMeasurePreserving.tendsto_ae.eventually hf0)
    have hi := L2.integrable_inner (𝕜 := ℝ) f (g d)
    have hp : ∀ᵐ z ∂volume, 0 ≤ f z * g d z := by
      filter_upwards [hf0,hg0] with z hz hz'
      rw [hz,hz']; simp only [indicator_apply]; split_ifs <;> norm_num
    rw [L2.inner_def]; simp only [Real.inner_apply] at hi ⊢
    rw [integral_eq_zero_iff_of_nonneg_ae hp hi]
    apply Filter.eventually_congr
    filter_upwards [hf0,hg0] with z hz hz'
    change (¬(z ∈ A ∧ z+d ∈ A)) ↔ f z * g d z = 0
    rw [hz,hz']; simp only [indicator_apply]; split_ifs <;> simp_all
  have E : {d : ℂ | ∀ᵐ z ∂volume, ¬(z ∈ A ∧ z+d ∈ A)} = {d | inner ℝ f (g d) = 0} := by
    ext d; exact split d
  rw [E]; exact isClosed_eq (continuous_const.inner hg) continuous_const

/-- Almost-everywhere avoiding a measurable set and a translate is a closed
condition on the displacement; there is no finite measure assumption. -/
theorem isClosed_ae_avoids {A : Set ℂ} (hA : MeasurableSet A) :
    IsClosed {d : ℂ | ∀ᵐ z ∂volume, ¬(z ∈ A ∧ z+d ∈ A)} := by
  let S (n : ℕ) := A ∩ ball (0:ℂ) n
  have hs (n : ℕ) : MeasurableSet (S n) := hA.inter measurableSet_ball
  have hm (n : ℕ) : volume (S n) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have e : {d : ℂ | ∀ᵐ z ∂volume, ¬(z ∈ A ∧ z+d ∈ A)} = ⋂ n : ℕ, {d : ℂ | ∀ᵐ z ∂volume, ¬(z ∈ S n ∧ z+d ∈ S n)} := by
    ext d; simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h n; filter_upwards [h] with z hz using fun ⟨hz1,hz2⟩ => hz ⟨hz1.1,hz2.1⟩
    · intro h; filter_upwards [ae_all_iff.2 h] with z hz
      obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ ‖z+d‖)
      intro hA'
      apply hz n
      exact ⟨⟨hA'.1, by simpa [mem_ball] using (lt_of_le_of_lt (le_max_left _ _) hn)⟩,
        ⟨hA'.2, by simpa [mem_ball] using (lt_of_le_of_lt (le_max_right _ _) hn)⟩⟩
  rw [e]; exact isClosed_iInter fun n => unit_shift_finite_closed (hs n) (hm n)

/-- A measurable labeling proper (a.e.) at a dense subset of unit displacements
is proper (a.e.) at each unit displacement, with null set allowed to depend on it. -/
theorem ae_proper_of_dense_shifts {D : Type*} (u : D → ℂ)
    (hd : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closure (range u))
    {c : ℂ → Fin 5} (hc : Measurable c) (hp : ∀ d, ∀ᵐ z ∂volume, c z ≠ c (z+u d)) :
    ∀ v : ℂ, ‖v‖=1 → ∀ᵐ z ∂volume, c z ≠ c (z+v) := by
  intro v hv
  have H (i : Fin 5) : ∀ᵐ z ∂volume, ¬(c z=i ∧ c (z+v)=i) := by
    let A := c ⁻¹' {i}
    have cA := isClosed_ae_avoids (A:=A) (hc (measurableSet_singleton _))
    apply closure_minimal (s:=range u) ?_ cA (hd v hv)
    rintro _ ⟨d,rfl⟩; filter_upwards [hp d] with z hz
    exact fun ⟨h1,h2⟩ => hz (h1.trans h2.symm)
  filter_upwards [ae_all_iff.2 H] with z hz
  exact fun h => hz (c z) ⟨rfl,h.symm⟩

end HN
