import Submission.E773.Defs
import Submission.E773.WignerLipschitz
import Submission.E773.CloudLine

/-! # From a line of ambiguity values to an ordinary chirp correlation

All time sums are on the integers, with the zero extension from `box N` and no
change of modulus. We use the trigonometric polynomials of two quadratic twists.
Their product has the desired ambiguity values as its Fourier coefficients,
up to a scalar of unit modulus and normalization. -/

namespace E773
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

private def trigSum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (d : ι → ℤ) (x : T) : ℂ :=
  ∑ i ∈ S, a i * fourier (d i) x

private lemma trigSum_continuous {ι : Type*} (S : Finset ι) (a : ι → ℂ) (d : ι → ℤ) :
    Continuous (trigSum S a d) := by
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (fourier (d i)).continuous)

private lemma trigSum_coeff {ι : Type*} (S : Finset ι) (a : ι → ℂ) (d : ι → ℤ) (h : ℤ) :
    fourierCoeff (trigSum S a d) h = ∑ i ∈ S, if d i = h then a i else 0 := by
  classical
  let g (i : ι) (x : T) : ℂ := a i * fourier (d i) x
  have hcont (i : ι) : Continuous (g i) := continuous_const.mul (fourier (d i)).continuous
  have hg : trigSum S a d = ∑ i ∈ S, g i := by ext x; simp [trigSum, g]
  rw [hg, fourierCoeff.sum S _ fun i _ => (hcont i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [g]
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  split_ifs <;> simp_all

private lemma sumSq_continuous {F : T → ℂ} (hc : Continuous F) :
    HasSum (fun h : ℤ => ‖fourierCoeff F h‖ ^ 2) (∫ x, ‖F x‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  have hm : MemLp F 2 AddCircle.haarAddCircle :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := hasSum_sq_fourierCoeff (MemLp.toLp F hm)
  rw [fourierCoeff_congr_ae hm.coeFn_toLp] at hp
  have he : (∫ x, ‖(MemLp.toLp F hm) x‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ x, ‖F x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
  exact he ▸ hp

private lemma trigSum_sq (S : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x, ‖trigSum S a id x‖ ^ 2 ∂AddCircle.haarAddCircle) = ∑ i ∈ S, ‖a i‖ ^ 2 := by
  classical
  have hp := sumSq_continuous (trigSum_continuous S a id)
  have h0 (h : ℤ) : fourierCoeff (trigSum S a id) h = if h ∈ S then a h else 0 := by
    simpa using trigSum_coeff S a id h
  rw [← hp.tsum_eq, tsum_eq_sum (s := S) (fun h hh => by simp [h0,hh])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h0, if_pos hi]

private lemma trigSum_product (S : Finset ℤ) (a b : ℤ → ℂ) :
    (fun x => trigSum S a id x * conj (trigSum S b id x)) =
      trigSum (S ×ˢ S) (fun p => a p.1 * conj (b p.2)) (fun p => p.1 - p.2) := by
  classical
  funext x
  rw [trigSum, trigSum, trigSum, map_sum, Finset.sum_mul, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, sub_eq_add_neg, fourier_add, fourier_neg]
  simp only [id_eq]
  ring

private lemma prod_coeff (S : Finset ℤ) (a b : ℤ → ℂ) (ha : ∀ m ∉ S, a m = 0) (h : ℤ) :
    fourierCoeff (fun x => trigSum S a id x * conj (trigSum S b id x)) h =
    ∑ n ∈ S, a (n+h) * conj (b n) := by
  rw [trigSum_product, trigSum_coeff, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp_rw [show ∀ i : ℤ, i - n = h ↔ i = n + h by omega]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · simp [ha _ hn]

/-- Integer correlation inequality using normalized Haar measure on the Fourier circle. -/
private lemma corr_energy_of_fourier_bound (S H : Finset ℤ) (a b : ℤ → ℂ)
    (ha : ∀ m ∉ S, a m = 0) {A : ℝ} (hA : ∀ x, ‖trigSum S a id x‖ ≤ A) :
    (∑ h ∈ H, ‖∑ n ∈ S, a (n+h) * conj (b n)‖ ^ 2) ≤ A^2 * ∑ n ∈ S, ‖b n‖ ^2 := by
  let F (x : T) := trigSum S a id x * conj (trigSum S b id x)
  have hF : Continuous F := (trigSum_continuous ..).mul (Complex.continuous_conj.comp
    (trigSum_continuous ..))
  have hs := sumSq_continuous hF
  calc
    _ = ∑ h ∈ H, ‖fourierCoeff F h‖ ^2 := by simp only [F, prod_coeff S a b ha]
    _ ≤ ∫ x, ‖F x‖ ^2 ∂AddCircle.haarAddCircle := by
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun i _ => sq_nonneg _)
    _ ≤ ∫ x, A^2 * ‖trigSum S b id x‖ ^2 ∂AddCircle.haarAddCircle := by
      apply integral_mono
      · exact (hF.norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact (continuous_const.mul ((trigSum_continuous ..).norm.pow _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · intro x
        simp only [F, norm_mul, Complex.norm_conj, mul_pow]
        gcongr
        exact hA x
    _ = _ := by rw [integral_const_mul, trigSum_sq]

private lemma addPhase (x y : T) : e (x+y) = e x * e y := by
  change (AddCircle.toCircle (x+y) : ℂ) = _
  rw [AddCircle.toCircle_add, Circle.coe_mul]
  rfl

private lemma conjPhase (x : T) : conj (e x) = e (-x) := by
  change conj (AddCircle.toCircle x : ℂ) = (AddCircle.toCircle (-x) : ℂ)
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

private lemma Wfactor (h n : ℤ) (α β γ : T) (hγ : (-2:ℤ) • γ = α) :
    e (((n+h)^2) • γ) * conj (e ((n^2) • γ + n • β)) =
    e ((-n) • (h • α + β)) * e ((h^2) • γ) := by
  rw [conjPhase, ← addPhase, ← addPhase, ← hγ]
  congr 1
  module

/-- **Wigner line inequality.** The squared ambiguity mass on every finite part of a
line is bounded by the squared ordinary-chirp bias times the `L²` mass, with both
`W` and `biasLE` using the `1/N` normalization. -/
theorem W_line_sq_le {N : ℕ} {f : RF} {b : ℝ} (hN : 0 < N) (hs : supp (box N) f)
    (hb : biasLE N f b) (H : Finset ℤ) (α β : T) :
    (∑ h ∈ H, ‖W N f h (h • α + β)‖ ^ 2) ≤ (N:ℝ) * b^2 * l2sq N f := by
  obtain ⟨γ, hγ⟩ := DivisibleBy.surjective_smul T ℤ (n := -2) (by decide) α
  let a (n : ℤ) : ℂ := (f n : ℂ) * e ((n^2) • γ)
  let g (n : ℤ) : ℂ := (f n : ℂ) * chirp γ β n
  have ha (m : ℤ) (hm : m ∉ box N) : a m = 0 := by simp [a, hs m hm]
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hbnd (x : T) : ‖trigSum (box N) a id x‖ ≤ b*N := by
    have ht : trigSum (box N) a id x = ∑ n ∈ box N, (f n : ℂ) * chirp γ x n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [chirp, addPhase, ← mul_assoc]
      rfl
    have hv := hb γ x
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNR] at hv
    rwa [ht]
  have hcorr (h : ℤ) :
      (∑ n ∈ box N, a (n+h) * conj (g n)) =
      (∑ n ∈ box N, (f (n+h)*f n:ℝ) * e ((-n) • (h • α + β))) * e ((h^2) • γ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp only [a, g, chirp, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    calc
      _ = ((f (n+h) : ℂ) * f n) * (e ((n+h)^2 • γ) * conj (e (n^2 • γ + n • β))) := by ring
      _ = _ := by rw [Wfactor _ _ _ _ _ hγ]; ring
  have hgn (n : ℤ) : ‖g n‖^2 = (f n)^2 := by
    have hu : ‖chirp γ β n‖ = 1 := Circle.norm_coe _
    simp [g, hu, Real.norm_eq_abs]
  have hmain := corr_energy_of_fourier_bound (box N) H a g ha hbnd
  simp_rw [hcorr, norm_mul, show ∀ t : T, ‖e t‖ = 1 from fun t => Circle.norm_coe _,
    mul_one, hgn] at hmain
  simp_rw [W, norm_div, Complex.norm_natCast, div_pow]
  unfold l2sq mean
  rw [← Finset.sum_div]
  apply (div_le_iff₀ (by positivity)).mpr
  refine hmain.trans_eq ?_
  field_simp

/-- Reflecting the frequency coordinate does not affect ambiguity magnitudes of a real input. -/
theorem norm_W_neg_freq (N : ℕ) (f : RF) (h : ℤ) (x : T) :
    ‖W N f h (-x)‖ = ‖W N f h x‖ := by
  have hc : W N f h (-x) = conj (W N f h x) := by
    simp only [W, map_div₀, map_sum, map_mul, Complex.conj_ofReal, map_natCast,
      conjPhase, smul_neg]
  rw [hc, Complex.norm_conj]

/-- A quantitatively dense cloud of ambiguity hits on a line up to bounded torsion
and `K/P` error forces ordinary quadratic bias. The cloud must consist of hits of
`W` on the input itself, not merely of differences of hits. -/
theorem not_biasLE_of_line_cloud {N P K Q : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    (hQ : 1 ≤ Q) (hQK : Q ≤ K) (hNP : N ≤ P)
    {f : RF} (hs : supp (box N) f) (hf : l2sq N f ≤ 1)
    {S : Finset Plane} (hS : N ≤ K * timeCard S) {α β : T}
    (hline : ∀ z ∈ S, ‖(Q:ℤ) • z.2 - z.1 • α - β‖ ≤ (K:ℝ)/P)
    (hw : ∀ z ∈ S, 1/(K:ℝ) ≤ ‖W N f z.1 z.2‖) :
    ¬ biasLE N f (1/(K:ℝ)^9) := by
  rintro hb
  obtain ⟨u, v, S', hsub, hcard, hnear⟩ := cloudLine hN hK hQ hQK hNP hS hline
  let H := S'.image Prod.fst
  have hKR : 2 ≤ (K:ℝ) := by exact_mod_cast hK
  have hKR' : 0 < (K:ℝ) := by linarith
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hhit (h : ℤ) (hh : h ∈ H) : 1/(2*(K:ℝ)) ≤ ‖W N f h (h • u + v)‖ := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
    have hgap : ‖W N f z.1 z.2‖ - ‖W N f z.1 (z.1 • u + v)‖ ≤ 1/(2*(K:ℝ)) := calc
      _ ≤ ‖W N f z.1 z.2 - W N f z.1 (z.1 • u + v)‖ := norm_sub_norm_le ..
      _ ≤ _ := W_lipschitz hs hf ..
      _ ≤ 2 * Real.pi * N * (1/(100*(K:ℝ)*N)) := by gcongr; exact hnear z hz
      _ ≤ 1/(2*(K:ℝ)) := by
        field_simp
        nlinarith only [Real.pi_lt_four, hNR, hKR']
    have hmore := hw z (hsub hz)
    have hhalf : 1/(K:ℝ) = 2 * (1/(2*(K:ℝ))) := by field_simp
    linarith
  have hmass : (H.card:ℝ) * (1/(2*(K:ℝ)))^2 ≤ (N:ℝ)*(1/(K:ℝ)^9)^2 := calc
    (H.card:ℝ) * (1/(2*(K:ℝ)))^2 = ∑ h ∈ H, (1/(2*(K:ℝ)))^2 := by simp
    _ ≤ ∑ h ∈ H, ‖W N f h (h • u + v)‖^2 := by
      apply Finset.sum_le_sum
      intro h hh
      gcongr
      exact hhit _ hh
    _ ≤ _ := W_line_sq_le hN hs hb H u v
    _ ≤ (N:ℝ)*(1/(K:ℝ)^9)^2 := by
      have hpos : 0 ≤ (N:ℝ)*(1/(K:ℝ)^9)^2 := by positivity
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hf hpos
  have hsize : (N:ℝ) ≤ (K:ℝ)^12*(H.card:ℝ) := by exact_mod_cast hcard
  have hmass' : (H.card:ℝ) * (K:ℝ)^16 ≤ 4 * N := by
    field_simp at hmass
    linarith only [hmass]
  have h4 : (4:ℝ) < (K:ℝ)^4 := lt_of_lt_of_le (by norm_num : (4:ℝ) < 2^4)
    (by gcongr)
  have hbad := mul_le_mul_of_nonneg_right hsize (pow_nonneg hKR'.le 4)
  have : (N:ℝ) * (K:ℝ)^4 ≤ 4*N := by nlinarith only [hbad,hmass']
  nlinarith only [this, mul_lt_mul_of_pos_left h4 hNR]

end
end E773
