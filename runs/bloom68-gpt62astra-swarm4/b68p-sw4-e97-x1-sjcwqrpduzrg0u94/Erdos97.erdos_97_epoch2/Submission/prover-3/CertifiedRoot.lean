import Submission.BarEstimates

/-! # A contraction certificate for the exact bar equations -/

namespace E97Core
open Matrix
set_option maxRecDepth 4096
set_option exponentiation.threshold 2000
noncomputable section

private theorem mat_bound (A : Matrix Row Row ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i j, |A i j| ≤ c) (x : Row → ℝ) : ‖A *ᵥ x‖ ≤ (337 * c) * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  change ‖∑ j : Row, A i j * x j‖ ≤ _
  calc
    _ ≤ ∑ j : Row, ‖A i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Row, (c * ‖x‖) := by
      apply Finset.sum_le_sum; intro j _
      rw [norm_mul]; exact mul_le_mul (by simpa [Real.norm_eq_abs] using h i j)
        (norm_le_pi_norm x j) (norm_nonneg _) hc
    _ = _ := by simp [mul_assoc, Row]

private theorem root_general (B J : Matrix Row Row ℝ) (F : (Row → ℝ) → Row → ℝ)
    (p : Row → ℝ) (d b t u m : ℝ) (hd : 0 < d) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hB : ∀ i j, |B i j| ≤ b) (hJ : ∀ i j, |((1 : Matrix Row Row ℝ) - B * J) i j| ≤ t)
    (hbase : ∀ i, |F p i| ≤ m)
    (hdiff : ∀ x y : Row → ℝ, (∀ i, |x i - p i| ≤ d) → (∀ i, |y i - p i| ≤ d) →
      ∀ i, |((F x - F y) - J *ᵥ (x - y)) i| ≤ u * ‖x-y‖)
    (hL : 337 * t + (337 * b) * u ≤ 1/2) (hM : (337 * b) * m ≤ d / 2) :
    ∃ x : Row → ℝ, (∀ i, |x i - p i| ≤ d) ∧ (∀ i, F x i = 0) := by
  have hdef (v : Row → ℝ) : ‖v - B *ᵥ (J *ᵥ v)‖ ≤ (337 * t) * ‖v‖ := by
    simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] using
      mat_bound ((1 : Matrix Row Row ℝ) - B * J) t ht hJ v
  have hzero (v : Row → ℝ) (h : B *ᵥ (J *ᵥ v) = 0) : v = 0 := by
    have hj := hdef v
    rw [h, sub_zero] at hj
    have ht' : 337 * t < 1 := by nlinarith [mul_nonneg hb hu]
    by_contra hn
    exact (not_lt_of_ge hj) (by simpa using mul_lt_mul_of_pos_right ht' (norm_pos_iff.mpr hn))
  have hJinj : Function.Injective J.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change J *ᵥ v = 0 at hv
    exact hzero v (by rw [hv, Matrix.mulVec_zero])
  have hBzero (w : Row → ℝ) (hw : B *ᵥ w = 0) : w = 0 := by
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hJinj) w
    change J *ᵥ v = w at hv
    have hv0 := hzero v (hv ▸ hw)
    simpa only [hv0, Matrix.mulVec_zero] using hv.symm
  let G := fun x : Row → ℝ => x - B *ᵥ F x
  let T := Metric.closedBall p d
  have hp : p ∈ T := Metric.mem_closedBall_self hd.le
  have mem {x : Row → ℝ} (hx : x ∈ T) : ∀ i, |x i - p i| ≤ d := by
    change dist x p ≤ d at hx
    rw [dist_eq_norm] at hx
    intro i; simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x-p) i).trans hx
  have hG (x y : Row → ℝ) (hx : x ∈ T) (hy : y ∈ T) :
      dist (G x) (G y) ≤ (1/2 : ℝ) * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    let v := x-y; let w := F x-F y-J *ᵥ v
    have hw : ‖w‖ ≤ u*‖v‖ := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hu (norm_nonneg _))).2
      intro i; exact hdiff x y (mem hx) (mem hy) i
    have heq : G x-G y = (v-B *ᵥ (J *ᵥ v)) - B *ᵥ w := by
      dsimp [G,v,w]; simp only [Matrix.mulVec_sub]; abel
    rw [heq]
    calc
      _ ≤ ‖v-B *ᵥ (J *ᵥ v)‖ + ‖B *ᵥ w‖ := norm_sub_le _ _
      _ ≤ (337*t)*‖v‖ + (337*b)*(u*‖v‖) :=
        add_le_add (hdef v) ((mat_bound B b hb hB w).trans (by gcongr))
      _ = (337*t+(337*b)*u)*‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  have hGp : dist (G p) p ≤ d/2 := by
    have hpF : ‖F p‖ ≤ m := (pi_norm_le_iff_of_nonneg hm).2 hbase
    calc
      dist (G p) p = ‖B *ᵥ F p‖ := by simp [G]
      _ ≤ 337 * b * ‖F p‖ := mat_bound B b hb hB _
      _ ≤ 337 * b * m := by gcongr
      _ ≤ _ := hM
  have maps : Set.MapsTo G T T := by
    intro x hx
    exact (dist_triangle (G x) (G p) p).trans <| by
      have h := hG x p hx hp; change dist x p ≤ d at hx; linarith
  have contr : ContractingWith (1/2 : NNReal) (maps.restrict G T T) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro a b
    change dist (G a) (G b) ≤ ((1/2 : NNReal) : ℝ) * dist (a : Row → ℝ) b
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hG a b a.2 b.2
  obtain ⟨x,hx,hfx,_⟩ := ContractingWith.exists_fixedPoint'
    (s := T) (Metric.isClosed_closedBall (x := p) (ε := d)).isComplete maps contr hp (edist_ne_top p (G p))
  have h : x-B *ᵥ F x = x := hfx
  have h' : B *ᵥ F x = 0 := by exact sub_eq_self.mp h
  refine ⟨x,mem hx,fun i => ?_⟩
  exact congrFun (hBzero _ h') i

/-- The dyadic inverse need not be obtained by any particular algorithm: these integer
entrywise inequalities suffice to give a simultaneous exact solution inside the certified box. -/
theorem exists_exact_bars (bI : Row → Row → ℤ)
    (hbi : ∀ r e : Row, |bI r e| ≤ 2^198 * U)
    (hbj : ∀ r a : Row, |(∑ e : Row, bI r e * jI e a) - (if r = a then U*D*K else 0)|
      * 2^200 ≤ U*D*K)
    (hfi : ∀ e : Row, |fI e| * 2^500 ≤ D*K^2)
    (hci : ∀ i : Row, |centerI i| < K)
    (hcos : |Real.cos angle - (C : ℝ)/(D : ℝ)| ≤ 2/(D : ℝ))
    (hsin : |Real.sin angle - (S : ℝ)/(D : ℝ)| ≤ 2/(D : ℝ)) :
    ∃ x : Row → ℝ, (∀ i, |x i - x0 i| ≤ 1/(R : ℝ)) ∧ ∀ e, barF x e = 0 := by
  have u0 : (0 : ℝ) < (U : ℝ) := by exact_mod_cast U_pos
  have d0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast D_pos
  have k0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast K_pos
  have r0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast R_pos
  let B : Matrix Row Row ℝ := fun r e => (bI r e : ℝ) / (U : ℝ)
  let J : Matrix Row Row ℝ := jmid
  have hB : ∀ r e, |B r e| ≤ 2^198 := by
    intro r e
    dsimp only [B]; rw [abs_div, abs_of_pos u0]
    exact (div_le_iff₀ u0).2 (by exact_mod_cast hbi r e)
  have hprod (r a : Row) : (B*J) r a = ((∑ e, bI r e*jI e a : ℤ) : ℝ) /
      ((U:ℝ)*(D:ℝ)*(K:ℝ)) := by
    rw [Matrix.mul_apply, Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro e _
    simp only [B, J, jmid, Int.cast_mul]; ring
  have hJ (r a : Row) : |((1 : Matrix Row Row ℝ)-B*J) r a| ≤ 1/2^200 := by
    let d := (U:ℝ)*(D:ℝ)*(K:ℝ)
    have hd : 0 < d := by dsimp only [d]; positivity
    let s := (∑ e, bI r e * jI e a : ℤ)
    let g : ℝ := if r = a then d else 0
    have hg : (1 : Matrix Row Row ℝ) r a = g/d := by
      dsimp only [g]; split_ifs with h
      · simp [Matrix.one_apply, h, hd.ne']
      · simp [h]
    have h : |(s:ℝ) - g| * (2:ℝ)^200 ≤ d := by
      dsimp only [s, g, d]
      split_ifs with hh <;> simpa only [hh, ↓reduceIte, Int.cast_mul, Int.cast_zero] using
        (show |((∑ e, bI r e * jI e a:ℤ):ℝ) - ((if r=a then U*D*K else 0:ℤ):ℝ)| * (2:ℝ)^200
            ≤ ((U*D*K:ℤ):ℝ) by exact_mod_cast hbj r a)
    rw [Matrix.sub_apply, hg, hprod, ← sub_div, abs_div, abs_of_pos hd, abs_sub_comm]
    change |(s:ℝ) - g|/d ≤ 1/2^200
    exact (div_le_div_iff₀ hd (by positivity)).mpr (by simpa using h)
  obtain ⟨hX,hY⟩ := bar_slot_bounds hci
  have hF (e : Row) : |barF x0 e| ≤ 1/2^500 + 256/(D:ℝ) := by
    have hm : |fmid e| ≤ (1:ℝ)/2^500 := by
      rw [fmid, abs_div, abs_of_pos (by positivity : 0 < (D:ℝ)*(K:ℝ)^2)]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul]; exact_mod_cast hfi e
    calc
      |barF x0 e| = |(barF x0 e - fmid e) + fmid e| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (bar_err_center hcos hsin hX hY e) hm).trans (le_of_eq (add_comm _ _)))
  exact root_general B J barF x0 (1/(R:ℝ)) (2^198) (1/2^200) (256/(D:ℝ)+256/(R:ℝ))
    (1/2^500+256/(D:ℝ)) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hB hJ hF
    (fun x y hx hy i => bar_err_diff hcos hsin hX hY hx hy i)
    (by norm_num [D, R]) (by norm_num [D, R])

end
end E97Core
