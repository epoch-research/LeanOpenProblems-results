import Submission.D713Interfaces
import Submission.D713BookMoment

/-! The sharp odd-book upper bound in arbitrary graphs, and a normalized
stability estimate that retains both mass variance and label disagreements. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Finset Filter
open scoped Classical Topology
namespace D713.BookBounds

noncomputable def radius (n : ℕ) := Real.sqrt n
@[simp] theorem radius_sq (n : ℕ) : radius n ^ 2 = n := Real.sq_sqrt (by positivity)
theorem radius_pos {n : ℕ} (hn : 0 < n) : 0 < radius n := Real.sqrt_pos.2 (by positivity)
theorem radius_top : Tendsto radius atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem score_fin {n : ℕ} (G : SimpleGraph (Fin n)) : score G = G.edgeFinset.card / ((n:ℝ)*radius n) := by
  simp only [score, Fintype.card_fin, radius, Real.sqrt_eq_rpow]
  rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_of_nonneg (by positivity : 0 ≤ (n:ℝ)) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1), Real.rpow_one]
  ring

noncomputable def alpha (k : ℕ) : ℝ := 2*k*Real.sqrt k
noncomputable def beta (k : ℕ) : ℝ := 16*(k:ℝ)^2*alpha k

theorem alpha_sq (k : ℕ) : alpha k ^ 2 = 4*(k:ℝ)^3 := by rw [alpha,mul_pow,Real.sq_sqrt (by positivity)]; ring

theorem beta_mul_coeff (k : ℕ) : beta k * bkCoeff k = 16*(k:ℝ)^4 := by
  unfold beta alpha bkCoeff; nlinarith only [congrArg (fun r : ℝ ↦ 16*(k:ℝ)^3*r) (Real.sq_sqrt (Nat.cast_nonneg k))]

theorem beta_pos {k : ℕ} (hk : 0 < k) : 0 < beta k := by unfold beta alpha; positivity

noncomputable def deviation {n : ℕ} (G : SimpleGraph (Fin n)) (k M : ℕ) (v : Fin n) : ℝ :=
  (mass G k M v - alpha k * radius n)^2

noncomputable def energy {n : ℕ} (G : SimpleGraph (Fin n)) (k M : ℕ) : ℝ :=
  (2*k*(∑ v, deviation G k M v) + ∑ v, (errors G k M v : ℝ)) / (n:ℝ)^2

theorem energy_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (k M : ℕ) : 0 ≤ energy G k M := by unfold energy deviation; positivity

/-- Completing the square simultaneously gives the sharp coefficient and control
of the local losses in a near-extremizer. -/
theorem energy_bound {n k M : ℕ} (hn : 0 < n) (hk : 0 < k) (G : SimpleGraph (Fin n))
    (hM : 2*(2*k-1)+2 ≤ M) (hf : (bookCount k).Free G) (hc : CleanAt G M) :
    energy G k M + (beta k - 2 * (errCoeff k (2*k-1) M : ℝ) / radius n) * score G ≤ 16*(k:ℝ)^4 := by
  let C := errCoeff k (2*k-1) M
  let u := alpha k * radius n
  let s (v : Fin n) : ℝ := mass G k M v
  let e : ℝ := G.edgeFinset.card
  let loss := ∑ v, (errors G k M v : ℝ)
  have hm : 2*k*(∑ v, s v ^ 2) + loss ≤ (n:ℝ)^2*(8*(k:ℝ)^4) + 2*e*C := by
    simpa only [s,loss,e,C, Fintype.card_fin, Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sum,Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (moment hk hM hf hc)
  have hl : 4*(k:ℝ)*e ≤ ∑ v, s v := by dsimp [e,s]; exact_mod_cast mass_lower hk hM hf hc
  have hu : u^2 = 4*(k:ℝ)^3*n := by rw [show u^2 = alpha k^2*radius n^2 by exact mul_pow ..,alpha_sq,radius_sq]
  have hu₀ : 0 ≤ u := by dsimp [u,alpha,radius]; positivity
  have ex : ∑ v, deviation G k M v = (∑ v, s v^2) - 2*u*∑ v, s v + n*u^2 := by
    have term (v) : deviation G k M v = s v ^ 2 - 2*u*s v + u^2 := by dsimp [deviation,s,u]; ring
    simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have main : 2*k*(∑ v, deviation G k M v) + loss + 16*(k:ℝ)^2*u*e ≤ 16*(k:ℝ)^4*n^2 + 2*e*C := by
    rw [ex,hu]
    nlinarith only [hm, mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*(k:ℝ)*u by positivity)]
  have hn' : (0:ℝ) < n := by positivity
  have hr := radius_pos hn
  rw [score_fin]; unfold energy beta
  change (2*k*_ + loss)/(n:ℝ)^2 + (16*(k:ℝ)^2*alpha k-2*C/radius n)*(e/(n*radius n)) ≤ _
  field_simp
  dsimp only [u] at main
  rw [radius_sq]
  nlinarith only [mul_le_mul_of_nonneg_right main hn'.le]

/-- A single cutoff works on all orders: `M = n^(1/4) + O_k(1)`. -/
noncomputable def cutoff (k n : ℕ) := ⌊Real.sqrt (radius n)⌋₊ + (2*(2*k-1)+2)
theorem le_cutoff (k n) : 2*(2*k-1)+2 ≤ cutoff k n := Nat.le_add_left ..
theorem cutoff_top (k : ℕ) : Tendsto (cutoff k) atTop atTop :=
  tendsto_atTop_mono (fun _ ↦ Nat.le_add_right _ _) (tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp radius_top))

theorem cutoff_ratio (k : ℕ) : Tendsto (fun n ↦ (cutoff k n:ℝ)/radius n) atTop (𝓝 0) := by
  have h₁ := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp radius_top)
  have h₂ : Tendsto (fun n ↦ ((2*(2*k-1)+2:ℕ):ℝ)/radius n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop radius_top
  apply squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (by positivity) (Real.sqrt_nonneg _)) _ (zero_add (0:ℝ) ▸ h₁.add h₂)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hr := radius_pos hn
  have hs := Real.sqrt_pos.mpr hr
  dsimp only [Function.comp_apply]; rw [cutoff,Nat.cast_add,add_div]
  apply add_le_add _ (le_refl _)
  calc _ ≤ Real.sqrt (radius n) / radius n := div_le_div_of_nonneg_right (Nat.floor_le hs.le) hr.le
       _ = _ := by field_simp; exact Real.sq_sqrt hr.le

theorem err_ratio (k : ℕ) : Tendsto (fun n ↦ (errCoeff k (2*k-1) (cutoff k n):ℝ)/radius n) atTop (𝓝 0) := by
  let a : ℝ := 2*((2*k-1-1:ℕ):ℝ)
  let b : ℝ := ((2*k*(3*k)^2+1:ℕ):ℝ)
  have hr : Tendsto (fun n ↦ 1/radius n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop radius_top
  have h := (((hr.add (cutoff_ratio k)).const_mul a).add hr).mul_const b
  convert h using 1
  · ext n; dsimp [a,b,errCoeff]; push_cast; ring
  · simp

/-- Relative bound for the cleaned score; useful also for passing saturation to the clean graph. -/
theorem clean_score_lower {n k M : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hM : 2*(2*k-1)+2 ≤ M) (hf : (bookCount k).Free G) :
    (1 - ((2*k-1-1:ℕ):ℝ)/M) * score G ≤ score (clean G M) := by
  have h := clean_loss hM hf
  have hm : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hr := radius_pos hn
  simp only [score_fin]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
  field_simp
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  push_cast only [Nat.cast_mul, Nat.cast_add] at hh
  linarith only [hh]

end D713.BookBounds

namespace D713
open BookBounds

/-- The unrestricted upper coefficient for all odd square books. -/
theorem upperBook {k : ℕ} (hk : 0 < k) : UpperBook k := by
  intro ε hε
  let f n := 1 - ((2*k-1-1:ℕ):ℝ) / cutoff k n
  let g n := beta k - 2 * ((errCoeff k (2*k-1) (cutoff k n):ℝ)/radius n)
  have hf : Tendsto f atTop (𝓝 1) := by
    simpa [f] using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (cutoff_top k)) (a := ((2*k-1-1:ℕ):ℝ))).const_sub 1
  have hg : Tendsto g atTop (𝓝 (beta k)) := by simpa [g] using ((err_ratio k).const_mul 2).const_sub (beta k)
  have lim : Tendsto (fun n ↦ 16*(k:ℝ)^4 / (g n*f n)) atTop (𝓝 (bkCoeff k)) := by
    convert (tendsto_const_nhds (x := 16*(k:ℝ)^4)).div (hg.mul hf) (by simpa using (beta_pos hk).ne') using 1
    · rfl
    · rw [mul_one,← beta_mul_coeff, mul_div_cancel_left₀ _ (beta_pos hk).ne']
  filter_upwards [lim.eventually_lt_const (lt_add_of_pos_right _ hε), hf.eventually_const_lt (by norm_num : (0:ℝ)<1),
    hg.eventually_const_lt (beta_pos hk), eventually_gt_atTop (0:ℕ)] with n he hf' hg' hn
  intro G hG
  let H := clean G (cutoff k n)
  have hH : (bookCount k).Free H := fun h ↦ hG (h.trans (IsContained.of_le clean_le))
  have h₁ := energy_bound hn hk H (le_cutoff k n) hH cleanAt_clean
  have h₂ := clean_score_lower hn G (le_cutoff k n) hG
  apply lt_of_le_of_lt _ he
  apply (le_div_iff₀ (mul_pos hg' hf')).mpr
  calc _ = g n*(f n*score G) := by ring
       _ ≤ g n*score H := mul_le_mul_of_nonneg_left h₂ hg'.le
       _ ≤ _ := by dsimp only [g]; rw [← mul_div_assoc]; linarith only [h₁, energy_nonneg H k (cutoff k n)]

end D713
