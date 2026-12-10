import FormalConjecturesUtil

/-! # Uniform exponent tradeoff for the two-marker height refinement -/
set_option linter.unusedSimpArgs false
namespace HeightLoss11
open Real Filter



noncomputable def target (H L : ℝ) := H^(-(1/100) : ℝ) * L^(-8 : ℝ)
structure Scale (X L H : ℝ) : Prop where
  x_one : 1 ≤ X
  l_low : 2 ≤ L
  slow : L ≤ X^(1/2000:ℝ)
  h_low : L^(1000:ℕ) ≤ H
  h_hi : H ≤ X^(1/1000:ℝ)
structure Row (X L H P Q M R F : ℝ) : Prop where
  p_low : X^(38/100:ℝ) ≤ P
  q_low : X^(14/100:ℝ) ≤ Q
  m_pos : 0 < M
  m_hi : M ≤ H^(101/100:ℝ) * X / (P*Q)
  r_hi : R ≤ H
  f_hi : F ≤ R*H^(1/100:ℝ)*L
  f_lo : R/H^(1/100:ℝ) ≤ F
  f_nonneg : 0 ≤ F
  smallM : R < H^(1/10:ℝ) → H^(98/100:ℝ)/L ≤ M
noncomputable def arithLoss (P Q M F : ℝ) : ℝ :=
  (1+F)^2 * √(M/(P*Q) + 1/P + 1/Q + 1/M)
noncomputable def archLoss (L Q M F : ℝ) : ℝ := √(M/Q) + √(L/F)

theorem eventually_scale : ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
    (log X)^1000 ≤ H → H ≤ X^(1/1000:ℝ) → Scale X (log X) H := by
  have h := (isLittleO_log_rpow_atTop (show 0 < (1/2000:ℝ) by norm_num)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 2, h] with X hx hl hslow H hH hcap
  refine ⟨hx, hl, ?_, hH, hcap⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ log X by linarith), abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ X) _), one_mul] using hslow

theorem eventually_band_slack : ∀ᶠ X : ℝ in atTop, ∀ P Q : ℝ,
    X^(39/100:ℝ) ≤ 2*P → X^(15/100:ℝ) ≤ 2*Q →
    X^(38/100:ℝ) ≤ P ∧ X^(14/100:ℝ) ≤ Q := by
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).eventually_ge_atTop 2]
    with X hx h2 P Q hp hq
  have hx' : 0 < X := by linarith
  rw [show (39/100:ℝ) = 38/100 + 1/100 by norm_num, Real.rpow_add hx'] at hp
  rw [show (15/100:ℝ) = 14/100 + 1/100 by norm_num, Real.rpow_add hx'] at hq
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx'.le (38/100)),
    mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx'.le (14/100))]

variable {X L H P Q M R F : ℝ}
private theorem h_one (h : Scale X L H) : 1 ≤ H :=
  (one_le_pow₀ (by linarith [h.l_low] : 1 ≤ L)).trans h.h_low
private theorem log_data (z : Scale X L H) (b : Row X L H P Q M R F) :
    0 ≤ log X ∧ 0 ≤ log L ∧ 1000*log L ≤ log H ∧ log H ≤ (1/1000)*log X ∧
      log L ≤ (1/2000)*log X ∧ (38/100)*log X ≤ log P ∧ (14/100)*log X ≤ log Q ∧
      log M ≤ (101/100)*log H + log X - (log P+log Q) := by
  have hx : 0 < X := by linarith [z.x_one]
  have hl : 0 < L := by linarith [z.l_low]
  have hH : 0 < H := by linarith [h_one z]
  have hp := (Real.rpow_pos_of_pos hx _).trans_le b.p_low
  have hq := (Real.rpow_pos_of_pos hx _).trans_le b.q_low
  have hm := b.m_pos
  have l1 := log_le_log (show 0 < L^1000 by positivity) z.h_low
  have l2 := log_le_log hH z.h_hi
  have l3 := log_le_log hl z.slow
  have l4 := log_le_log (Real.rpow_pos_of_pos hx _) b.p_low
  have l5 := log_le_log (Real.rpow_pos_of_pos hx _) b.q_low
  have l6 := log_le_log hm b.m_hi
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat] at l1 l2 l3 l4 l5 l6
  exact ⟨log_nonneg z.x_one, log_nonneg (by linarith [z.l_low]), l1, l2, l3, l4, l5, l6⟩
private lemma sqrt_four {a b c d t : ℝ} (ht : 0 ≤ t) (ha : a ≤ t^2)
    (hb : b ≤ t^2) (hc : c ≤ t^2) (hd : d ≤ t^2) : √(a+b+c+d) ≤ 2*t := by
  apply Real.sqrt_le_iff.mpr
  constructor <;> nlinarith
private theorem amp (z : Scale X L H) (b : Row X L H P Q M R F)
    {Y : ℝ} (hY : 1 ≤ Y) (hr : R ≤ Y) : (1+F)^2 ≤ 4*(Y*H^(1/100:ℝ)*L)^2 := by
  have hH := h_one z
  have hnom := Real.one_le_rpow hH (show (0:ℝ)≤1/100 by norm_num)
  have hl : 1 ≤ L := by linarith [z.l_low]
  have hone : 1 ≤ Y*H^(1/100:ℝ)*L := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hY hnom) hl
  have hf : F ≤ Y*H^(1/100:ℝ)*L := b.f_hi.trans (by gcongr)
  have hFpos := b.f_nonneg
  nlinarith only [mul_nonneg (show 0 ≤ 2*(Y*H^(1/100:ℝ)*L) - (1+F) by linarith) (show 0 ≤ 2*(Y*H^(1/100:ℝ)*L) + (1+F) by linarith)]


theorem arith_of_large (z : Scale X L H) (b : Row X L H P Q M R F)
    (hbig : X^(2/100:ℝ) ≤ M) : arithLoss P Q M F ≤ 8*target H L := by
  have hx : 0 < X := by linarith [z.x_one]
  have hl : 0 < L := by linarith [z.l_low]
  have hH : 0 < H := by linarith [h_one z]
  have hp := (Real.rpow_pos_of_pos hx _).trans_le b.p_low
  have hq := (Real.rpow_pos_of_pos hx _).trans_le b.q_low
  have hm := b.m_pos
  obtain ⟨l0,lL,l1,l2,l3,l4,l5,l6⟩ := log_data z b
  have l7 := log_le_log (Real.rpow_pos_of_pos hx _) hbig
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat] at l7
  have hs : √(M/(P*Q)+1/P+1/Q+1/M) ≤ 2 * X^(-(1/100):ℝ) := by
    apply sqrt_four (by positivity) <;> (apply (Real.log_le_log_iff (by positivity) (by positivity)).mp; simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat]; linarith)
  have hmul : (H*H^(1/100:ℝ)*L)^2 * X^(-(1/100):ℝ) ≤ target H L := by unfold target; (apply (Real.log_le_log_iff (by positivity) (by positivity)).mp; simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat]; linarith)
  have ha := amp z b (h_one z) b.r_hi
  unfold arithLoss
  calc _ ≤ (4*(H*H^(1/100:ℝ)*L)^2) * (2*X^(-(1/100):ℝ)) := by gcongr
       _ ≤ _ := by nlinarith only [hmul]

theorem arith_of_smallR (z : Scale X L H) (b : Row X L H P Q M R F)
    (hR : R < H^(1/10:ℝ)) : arithLoss P Q M F ≤ 8*target H L := by
  have hx : 0 < X := by linarith [z.x_one]
  have hl : 0 < L := by linarith [z.l_low]
  have hH : 0 < H := by linarith [h_one z]
  have hp := (Real.rpow_pos_of_pos hx _).trans_le b.p_low
  have hq := (Real.rpow_pos_of_pos hx _).trans_le b.q_low
  have hm := b.m_pos
  obtain ⟨l0,lL,l1,l2,l3,l4,l5,l6⟩ := log_data z b
  have l7 := log_le_log (show 0 < H^(98/100:ℝ)/L by positivity) (b.smallM hR)
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat] at l7
  have hs : √(M/(P*Q)+1/P+1/Q+1/M) ≤ 2 * (L^(1/2:ℝ)*H^(-(49/100):ℝ)) := by
    apply sqrt_four (by positivity) <;> (apply (Real.log_le_log_iff (by positivity) (by positivity)).mp; simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat]; linarith)
  have hmul : (H^(1/10:ℝ)*H^(1/100:ℝ)*L)^2 * (L^(1/2:ℝ)*H^(-(49/100):ℝ)) ≤ target H L := by unfold target; (apply (Real.log_le_log_iff (by positivity) (by positivity)).mp; simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat]; linarith)
  have ha := amp z b (Real.one_le_rpow (h_one z) (by norm_num : (0:ℝ) ≤ 1/10)) hR.le
  unfold arithLoss
  calc _ ≤ (4*(H^(1/10:ℝ)*H^(1/100:ℝ)*L)^2) * (2*(L^(1/2:ℝ)*H^(-(49/100):ℝ))) := by gcongr
       _ ≤ _ := by nlinarith only [hmul]

theorem arch_of_mode (z : Scale X L H) (b : Row X L H P Q M R F)
    (hmc : M < X^(2/100:ℝ)) (hra : H^(1/10:ℝ) ≤ R) : archLoss L Q M F ≤ 2 * target H L ∧
      X^(12/100:ℝ) ≤ Q/M ∧ 0 < F ∧ F ≤ X^(-(3/10):ℝ) * (P/M) := by
  have hx : 0 < X := by linarith [z.x_one]
  have hl : 0 < L := by linarith [z.l_low]
  have hH : 0 < H := by linarith [h_one z]
  have hp := (Real.rpow_pos_of_pos hx _).trans_le b.p_low
  have hq := (Real.rpow_pos_of_pos hx _).trans_le b.q_low
  have hm := b.m_pos
  obtain ⟨l0,lL,l1,l2,l3,l4,l5,l6⟩ := log_data z b
  have hr := (Real.rpow_pos_of_pos hH _).trans_le hra
  have hf := (div_pos hr (Real.rpow_pos_of_pos hH _)).trans_le b.f_lo
  have lm := log_le_log hm hmc.le
  have lr := log_le_log (Real.rpow_pos_of_pos hH _) hra
  have lRu := log_le_log hr b.r_hi
  have lf := log_le_log hf b.f_hi
  have lFl := log_le_log (div_pos hr (Real.rpow_pos_of_pos hH _)) b.f_lo
  simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat] at lm lr lRu lf lFl
  have aux {c : ℝ} (hc : c ≤ (target H L)^2) : √c ≤ target H L := Real.sqrt_le_iff.mpr ⟨by unfold target; positivity, hc⟩
  constructor
  · unfold archLoss
    rw [two_mul]
    apply add_le_add <;> apply aux <;> unfold target <;> (apply (Real.log_le_log_iff (by positivity) (by positivity)).mp; simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat]; linarith)
  · refine ⟨?_, hf, ?_⟩ <;> (apply (Real.log_le_log_iff (by positivity) (by positivity)).mp; simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_rpow, Real.log_inv, Real.log_pow, Real.log_one, Nat.cast_ofNat]; linarith)

/-- Reduction of an actual retained row to the scalar assumptions.
`M` is the primitive conductor `v d / gcd(vd,h*(v a_d-u))`; the arithmetic
caller supplies the divisibility consequences `M ≤ v d`, `M ≥ v/|h|`.
Use `R=|u/v|/X`. The dyadic cofactor level is `X*H^.01/(4PQ)`. -/
theorem row_of_parameters (z : Scale X L H) {v d h tau : ℝ}
    (hHt : H = max 2 (max v R)) (hp : X^(38/100:ℝ) ≤ P) (hq : X^(14/100:ℝ) ≤ Q)
    (hR : 0 ≤ R) (hM : 0 < M) (hd : 0 < d) (hh : 1 ≤ h)
    (hcof : d ≤ X*H^(1/100:ℝ)/(4*P*Q)) (htau : tau = X/(d*P*Q))
    (hret : h*tau ≤ H^(1/100:ℝ)*L) (hmodhi : M ≤ v*d) (hmodlo : v/h ≤ M)
    : Row X L H P Q M R (h*R*tau) ∧ h ≤ H^(1/50:ℝ)*L := by
  have hX : 0 < X := by linarith [z.x_one]
  have hL : 0 < L := by linarith [z.l_low]
  have hH1 := h_one z
  have hH : 0 < H := by linarith
  have hP := (Real.rpow_pos_of_pos hX _).trans_le hp
  have hQ := (Real.rpow_pos_of_pos hX _).trans_le hq
  have hhpos : 0 < h := by linarith
  have hH2 : 2 < H := by
    have hh0 : (2:ℝ)^2 ≤ L^1000 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 2 ≤ 1000)).trans (pow_le_pow_left₀ (by norm_num) z.l_low 1000)
    linarith [z.h_low]
  have hv : v ≤ H := hHt ▸ (le_max_left v R).trans (le_max_right _ _)
  have hr : R ≤ H := hHt ▸ (le_max_right v R).trans (le_max_right _ _)
  have hdb : d*(P*Q) ≤ X*H^(1/100:ℝ) := by
    have := (le_div_iff₀ (show 0 < 4*P*Q by positivity)).mp hcof
    nlinarith [mul_pos (mul_pos hd hP) hQ]
  have ht : 0 < tau := htau ▸ div_pos hX (by positivity)
  have htlo : 1 ≤ tau * H^(1/100:ℝ) := by
    rw [htau, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [hdb]
  have hprod : H^(1/100:ℝ)*H^(1/100:ℝ) = H^(1/50:ℝ) := by rw [←Real.rpow_add hH]; norm_num
  have hlarge : h ≤ H^(1/50:ℝ)*L := calc
    _ ≤ h*(tau*H^(1/100:ℝ)) := by simpa using mul_le_mul_of_nonneg_left htlo hhpos.le
    _ = h*tau*H^(1/100:ℝ) := by ring
    _ ≤ H^(1/100:ℝ)*L*H^(1/100:ℝ) := by gcongr
    _ = _ := by rw [←hprod]; ring
  refine ⟨⟨hp, hq, hM, ?_, hr, ?_, ?_, by positivity, ?_⟩, hlarge⟩
  · have hd0 := mul_le_mul_of_nonneg_left hdb hH.le
    have hm0 := mul_le_mul_of_nonneg_right hmodhi (mul_nonneg hP.le hQ.le)
    have hvs := mul_le_mul_of_nonneg_right hv (mul_nonneg hd.le (mul_nonneg hP.le hQ.le))
    apply (le_div_iff₀ (by positivity)).mpr
    rw [show (101/100:ℝ) = 1 + 1/100 by norm_num, Real.rpow_add hH, Real.rpow_one]
    linarith
  · calc _ = R*(h*tau) := by ring
         _ ≤ R*(H^(1/100:ℝ)*L) := by gcongr
         _ = _ := by ring
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos hH _)).mpr
    have := mul_le_mul_of_nonneg_left htlo hR
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg hR (mul_nonneg ht.le (Real.rpow_nonneg hH.le (1/100))))]
  · intro hsmall
    have hhroot : H^(1/10:ℝ) ≤ H := by simpa using Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num : (1/10:ℝ) ≤ 1)
    have hveq : H = v := by
      have : R < H := hsmall.trans_le hhroot
      rcases max_cases (2:ℝ) (max v R) with ⟨e,_⟩|⟨e,_⟩
      · linarith [hHt.trans e]
      · rcases max_cases v R with ⟨e2,_⟩|⟨e2,_⟩
        · exact hHt.trans (e.trans e2)
        · linarith [hHt.trans (e.trans e2)]
    have hLo := (div_le_iff₀ hhpos).mp hmodlo
    rw [← hveq] at hLo
    apply (div_le_iff₀ hL).mpr
    apply le_of_not_gt
    intro hfail
    have hpow : H^(98/100:ℝ)*H^(1/50:ℝ)=H := by rw [←Real.rpow_add hH]; norm_num
    have hcontra := mul_lt_mul_of_pos_right hfail (Real.rpow_pos_of_pos hH (1/50))
    rw [hpow] at hcontra
    nlinarith [mul_le_mul_of_nonneg_left hlarge hM.le]

/-- Select the cheaper regime without a premise on whether the reduced conductor is large. -/
theorem row_alternative (z : Scale X L H) (b : Row X L H P Q M R F) :
    arithLoss P Q M F ≤ 8*target H L ∨
    archLoss L Q M F ≤ 2*target H L ∧ X^(12/100:ℝ) ≤ Q/M ∧
    0 < F ∧ F ≤ X^(-(3/10):ℝ)*(P/M) := by
  by_cases h : X^(2/100:ℝ) ≤ M
  · exact .inl (arith_of_large z b h)
  by_cases r : R < H^(1/10:ℝ)
  · exact .inl (arith_of_smallR z b r)
  · exact .inr (arch_of_mode z b (lt_of_not_ge h) (le_of_not_gt r))

end HeightLoss11
