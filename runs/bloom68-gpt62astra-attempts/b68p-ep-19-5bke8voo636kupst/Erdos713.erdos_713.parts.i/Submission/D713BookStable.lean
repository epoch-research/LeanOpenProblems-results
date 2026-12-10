import Submission.D713Interfaces
import Submission.D713BookRecovery

/-! Stability at the sharp odd-book coefficient in the original, uncleaned hosts. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
open SimpleGraph Finset Filter
open scoped Classical Topology
namespace D713.BookBounds

theorem score_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) : score G ≤ score H := by
  unfold score; apply div_le_div_of_nonneg_right _ (by positivity); exact_mod_cast card_le_card (edgeFinset_mono h)

/-- Convert the edge count measured on the host scale back to the score on the base scale. -/
theorem base_score {n m k : ℕ} (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (Q : SimpleGraph (Fin m)) :
    let f := (m:ℝ)*k/n
    score Q = (((k:ℝ)^2*Q.edgeFinset.card)/(n*radius n)) / (Real.sqrt k * f * Real.sqrt f) := by
  dsimp only
  rw [score_fin,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity)]
  have hr := radius_pos hn
  have hrm := radius_pos hm
  have hsr := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
  dsimp only [radius] at *
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg k)]

/-- Every saturating sequence has vanishing clean energy. -/
theorem clean_saturates {k : ℕ} (hk : 0 < k) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (G : (i : ℕ) → SimpleGraph (Fin (n i))) (hf : ∀ i, (bookCount k).Free (G i))
    (hs : Tendsto (fun i ↦ score (G i)) atTop (𝓝 (bkCoeff k))) :
    let H i := clean (G i) (cutoff k (n i))
    Tendsto (fun i ↦ score (H i)) atTop (𝓝 (bkCoeff k)) ∧
    Tendsto (fun i ↦ energy (H i) k (cutoff k (n i))) atTop (𝓝 0) := by
  dsimp only
  let M i := cutoff k (n i)
  let H i := clean (G i) (M i)
  have hp : ∀ᶠ i in atTop, 0 < n i := hn.eventually (eventually_gt_atTop 0)
  have hF (i) : (bookCount k).Free (H i) := fun h ↦ hf i (h.trans (IsContained.of_le clean_le))
  have hT : Tendsto (fun i ↦ (M i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ((cutoff_top k).comp hn)
  have hfr : Tendsto (fun i ↦ 1 - ((2*k-1-1:ℕ):ℝ)/M i) atTop (𝓝 1) := by simpa using (tendsto_const_nhds.div_atTop (a := ((2*k-1-1:ℕ):ℝ)) hT).const_sub 1
  have hH : Tendsto (fun i ↦ score (H i)) atTop (𝓝 (bkCoeff k)) := by
    have low := hfr.mul hs
    rw [one_mul] at low
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hs _ (Eventually.of_forall fun i ↦ score_mono (clean_le (G := G i) (M := M i)))
    filter_upwards [hp] with i hi using clean_score_lower hi (G i) (le_cutoff ..) (hf i)
  refine ⟨hH,?_⟩
  have he := ((err_ratio k).comp hn).const_mul 2
  have hg := ((he.const_sub (beta k)).mul hH).const_sub (16*(k:ℝ)^4)
  simp only [mul_zero,sub_zero,beta_mul_coeff,sub_self] at hg
  apply squeeze_zero' (Eventually.of_forall fun i ↦ energy_nonneg (H i) k (M i)) _ hg
  filter_upwards [hp] with i hi
  have hb := energy_bound hi hk (H i) (le_cutoff k (n i)) (hF i) cleanAt_clean
  dsimp only [Function.comp_apply,M] at *
  rw [← mul_div_assoc]; linarith only [hb]

end D713.BookBounds

namespace D713
open BookBounds

/-- Near extremizers contain actual full clone blocks over a square-free base,
with both limiting parameters as specified in `StableBook`. -/
theorem stableBook {k : ℕ} (hk : 0 < k) : StableBook k := by
  classical
  intro n hn G hf hs
  let M i := cutoff k (n i)
  let H i := clean (G i) (M i)
  let P i := (modal_exists (H i) k (M i)).some
  obtain ⟨hH,hE⟩ := clean_saturates hk hn G hf hs
  have hF (i) : (bookCount k).Free (H i) := fun h ↦ hf i (h.trans (IsContained.of_le clean_le))
  have hp : ∀ᶠ i in atTop, 0 < n i := hn.eventually (eventually_gt_atTop 0)
  let J i := (P i).total / ((n i:ℝ)*radius (n i))
  have hJ : Tendsto J atTop (𝓝 0) := by
    have lim := (hE.const_mul 2).sqrt
    simp only [mul_zero,Real.sqrt_zero] at lim
    apply squeeze_zero' (Eventually.of_forall fun i ↦ div_nonneg (P i).total_nn (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))) _ lim
    filter_upwards [hp] with i hi using (P i).noise_bound hi hk
  let Ready i := 0 < n i ∧ (M i:ℝ) ≤ radius (n i)/4
  have ready : ∀ᶠ i in atTop, Ready i := by
    filter_upwards [hp,((cutoff_ratio k).comp hn).eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with i hi hm
    exact ⟨hi,by simpa [div_eq_mul_inv,mul_comm] using (div_lt_iff₀ (radius_pos hi)).mp hm |>.le⟩
  have choice (i) : ∃ (m : ℕ) (Q : SimpleGraph (Fin m)), SquareFree Q ∧ blow Q k ⊑ G i ∧
      (Ready i → m*k ≤ n i ∧ k^2*Q.edgeFinset.card ≤ (H i).edgeFinset.card ∧
        (n i-m*k:ℕ)*radius (n i) ≤ vertexConst k * (P i).total ∧
        ((H i).edgeFinset.card:ℝ) ≤ (k^2*Q.edgeFinset.card:ℕ) + edgeConst k * (P i).total) := by
    by_cases h : Ready i
    · obtain ⟨m,Q,sq,embed,rest⟩ := (P i).recover h.1 hk (le_cutoff ..) h.2 (hF i) cleanAt_clean
      exact ⟨m,Q,sq,embed.trans (IsContained.of_le clean_le),fun _ ↦ rest⟩
    · refine ⟨0,⊥, (fun {x} ↦ Fin.elim0 x), ⟨⟨⟨(fun z ↦ Fin.elim0 z.1), fun {z} ↦ Fin.elim0 z.1⟩, fun z ↦ Fin.elim0 z.1⟩⟩,fun hr ↦ (h hr).elim⟩
  choose m Q hsq hemb hspec using choice
  let f i := (m i:ℝ)*k/n i
  let e i := (k:ℝ)^2*(Q i).edgeFinset.card / ((n i:ℝ)*radius (n i))
  have sizeLim : Tendsto f atTop (𝓝 1) := by
    have lim := (hJ.const_mul (vertexConst k)).const_sub 1
    simp only [mul_zero,sub_zero] at lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    · filter_upwards [ready] with i hi
      obtain ⟨hnk,_,out,_⟩ := hspec i hi
      have hr := radius_pos hi.1
      have hn' : 0 < (n i:ℝ) := Nat.cast_pos.mpr hi.1
      rw [Nat.cast_sub hnk,Nat.cast_mul] at out
      dsimp only [f,J]; field_simp; nlinarith only [out]
    · filter_upwards [ready] with i hi
      exact (div_le_one (Nat.cast_pos.mpr hi.1)).mpr (by exact_mod_cast (hspec i hi).1)
  have edgeLim : Tendsto e atTop (𝓝 (bkCoeff k)) := by
    have lim := hH.sub (hJ.const_mul (edgeConst k))
    simp only [mul_zero,sub_zero] at lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim hH
    · filter_upwards [ready] with i hi
      obtain ⟨_,_,_,ed⟩ := hspec i hi
      have hr := radius_pos hi.1
      have hn' : 0 < (n i:ℝ) := Nat.cast_pos.mpr hi.1
      rw [Nat.cast_mul,Nat.cast_pow] at ed
      change score (H i) - edgeConst k * J i ≤ e i
      rw [score_fin]; dsimp [J,e]; field_simp; linarith only [ed]
    · filter_upwards [ready] with i hi
      change _ ≤ score (H i); rw [score_fin]
      apply div_le_div_of_nonneg_right _ (by have := radius_pos hi.1; positivity)
      exact_mod_cast (hspec i hi).2.1
  refine ⟨m,Q,hsq,hemb,sizeLim,?_⟩
  have hsqrt := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk : 0 < (k:ℝ))
  have den := ((sizeLim.const_mul (Real.sqrt k)).mul sizeLim.sqrt)
  simp only [mul_one,Real.sqrt_one] at den
  have lim := edgeLim.div den hsqrt.ne'
  rw [show bkCoeff k / Real.sqrt k = 1/2 by unfold bkCoeff; field_simp] at lim
  apply lim.congr'
  filter_upwards [sizeLim.eventually_const_lt (by norm_num : (0:ℝ)<1),hp] with i hi hn'
  have hm : 0 < m i := by
    by_contra! h
    have hz : m i = 0 := by omega
    simp [f,hz] at hi
  exact (base_score hn' hm hk (Q i)).symm

end D713
