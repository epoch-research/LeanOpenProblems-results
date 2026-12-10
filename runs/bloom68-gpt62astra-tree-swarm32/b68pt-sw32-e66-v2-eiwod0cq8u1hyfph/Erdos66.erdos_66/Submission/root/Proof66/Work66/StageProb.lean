import Submission.Proof66.Work66.Stats
/-! Uniform concentration by summing the number of distinct tests (rather than the
number of target integers) over stages. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Filter MeasureTheory
open scoped Topology ENNReal
namespace E66
/-- Count distinct events via a finite encoding, valid only on a given finite domain. -/
theorem card_image_le_of_code {α β γ : Type*} [DecidableEq β] [Fintype γ] (T : Finset α) (E : α → β)
    (code : T → γ) (he : ∀ a b:T, code a = code b → E a = E b) : (T.image E).card ≤ Fintype.card γ := by
  classical
  choose inv hmem hval using (fun q : T.image E => mem_image.mp q.property)
  calc (T.image E).card = Fintype.card (T.image E) := (Fintype.card_coe _).symm
       _ ≤ Fintype.card γ := Fintype.card_le_of_injective (fun q => code ⟨inv q,hmem q⟩) (by
         intro a b hab; apply Subtype.ext
         exact (hval a).symm.trans ((he _ _ hab).trans (hval b)))

private theorem prob_exists_le_events {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Finset α) (E : α → Set Ω) [DecidableEq (Set Ω)] {p : ℝ}
    (hp : ∀ a∈T, μ.real (E a) ≤ p) : μ.real {ω | ∃ a ∈ T, ω ∈ E a} ≤ (T.image E).card * p := by
  let U := T.image E
  apply (measureReal_mono (μ:=μ) (s₂:=⋃ q∈U, q) ?_ (measure_ne_top _ _)).trans
  · apply (measureReal_biUnion_finset_le U id).trans
    calc ∑ q∈U, μ.real (id q) ≤ ∑ _q∈U, p := by
           apply sum_le_sum; intro q hq; obtain ⟨a,ha,rfl⟩ := mem_image.mp hq; exact hp a ha
         _ = _ := by simp [U]
  · rintro ω ⟨a,ha,hω⟩; exact Set.mem_iUnion.2 ⟨E a,Set.mem_iUnion.2 ⟨mem_image_of_mem _ ha,hω⟩⟩

namespace Layout
variable (L : Layout)
theorem summable_stage_cost {a : ℝ} (ha : 0<a) :
    Summable fun j:ℕ => ((j:ℝ)+6)*Real.exp (-a*L.t j) := by
  let d := a*Real.log 2
  have hd : 0<d := mul_pos ha (Real.log_pos (by norm_num))
  have h₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 hd
  have h₂ := (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd)).mul_left (6:ℝ)
  apply (h₁.add h₂).of_nonneg_of_le (fun _=>by positivity)
  intro j
  have hv : Real.exp (-a*L.t j) ≤ Real.exp (-d*j) := Real.exp_monotone (by
    dsimp [d]; nlinarith only [mul_le_mul_of_nonneg_left (L.t_ge j) ha.le])
  calc ((j:ℝ)+6)*Real.exp (-a*L.t j) ≤ ((j:ℝ)+6)*Real.exp (-d*j) := mul_le_mul_of_nonneg_left hv (by positivity)
       _ = _ := by simp only [Pi.add_apply,pow_one]; rw [mul_comm (j:ℝ) (-d)]; ring

open scoped Classical in
/-- A family of stage tests, with the number of different probability events allowed
to be much smaller than the number of integers at which the tests are made. -/
theorem ae_stage_pass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (I : ℕ → Finset ℕ) (hI : ∀ j,(I j).card ≤ j+6) (E : ℕ → ℕ → ℕ → Set Ω)
    {d:ℝ} (hd : 0<d) (h : ∀ᶠ j in atTop, ∀ i∈I j,
      (((L.targets j).image (E i j)).card:ℝ) ≤ Real.exp (d/2*L.t j) ∧
      ∀ n∈L.targets j, μ.real (E i j n) ≤ Real.exp (-d*L.t j)) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ∀ n∈L.targets j, ∀ i∈I j, ω ∉ E i j n := by
  classical
  let B (j : ℕ) : Set Ω := ⋃ i∈I j, {ω | ∃ n∈L.targets j, ω ∈ E i j n}
  have hb : Summable (fun j => μ.real (B j)) := by
    apply (L.summable_stage_cost (half_pos hd)).of_norm_bounded_eventually_nat
    filter_upwards [h] with j hj
    rw [Real.norm_of_nonneg measureReal_nonneg]
    apply (measureReal_biUnion_finset_le (I j) (fun i=>{ω | ∃ n∈L.targets j, ω ∈ E i j n})).trans
    calc ∑ i∈I j, μ.real {ω | ∃ n∈L.targets j, ω ∈ E i j n} ≤ ∑ _i∈I j, Real.exp (-(d/2)*L.t j) := by
            apply sum_le_sum; intro i hi
            apply (prob_exists_le_events μ _ _ (hj i hi).2).trans
            calc _ ≤ Real.exp (d/2*L.t j)*Real.exp (-d*L.t j) := mul_le_mul_of_nonneg_right (hj i hi).1 (Real.exp_nonneg _)
                 _ = _ := by rw [←Real.exp_add]; congr 1; ring
         _ = ((I j).card:ℝ)*Real.exp (-(d/2)*L.t j) := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hI j : ((I j).card:ℝ) ≤ j+6) (Real.exp_nonneg _)
  have hf : ∀ᵐ ω ∂μ, ∀ᶠ j in atTop, ω ∉ B j := by
    apply ae_eventually_notMem
    have he (j : ℕ) : μ (B j)=ENNReal.ofReal (μ.real (B j)) := (ofReal_measureReal (measure_ne_top _ _)).symm
    simp_rw [he]; rw [← ENNReal.ofReal_tsum_of_nonneg (fun _=>measureReal_nonneg) hb]; exact ENNReal.ofReal_ne_top
  filter_upwards [hf] with ω ha
  filter_upwards [ha] with j hj n hn i hi hv
  apply hj
  exact Set.mem_iUnion.2 ⟨i,Set.mem_iUnion.2 ⟨hi,n,hn,hv⟩⟩
end Layout
end E66
