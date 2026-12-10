import FormalConjecturesUtil

/-! # Matched inactive margins in a slowly changing finite-product window -/

open Finset BigOperators
namespace E66Aux20.Rolling

/-- Prefix period up to, but not including, ordinal factor `t`. -/
def prefixProd (F : ℕ → ℕ) (t : ℕ) := ∏ c ∈ Finset.range t, F c

@[simp] theorem prefix_succ (F : ℕ → ℕ) (t : ℕ) :
    prefixProd F (t + 1) = prefixProd F t * F t := by simp [prefixProd, Finset.prod_range_succ]

theorem prefix_dvd_later (F : ℕ → ℕ) {t s : ℕ} (h : t ≤ s) : prefixProd F t ∣ prefixProd F s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih => simpa [← Nat.add_assoc] using dvd_mul_of_dvd_left (ih (by omega)) (F (t+k))

theorem prefix_pos {F : ℕ → ℕ} (hF : ∀ c, 0 < F c) (t : ℕ) : 0 < prefixProd F t :=
  Finset.prod_pos (fun c _ ↦ hF c)

/-- Physical interval where W(t) starts being used. Its quotient by U(t) equals L(t),
    so low and high inactive digits have identical logarithmic margins there. -/
def epoch (U m : ℕ → ℕ) (t : ℕ) := U t * U (t - m t)

theorem epoch_div_upper {U m : ℕ → ℕ} {t : ℕ} (h : 0 < U t) :
    epoch U m t / U t = U (t - m t) := Nat.mul_div_cancel_left _ h

theorem left_step {m : ℕ → ℕ} {t : ℕ} (ht : m t ≤ t)
    (hm : m t ≤ m (t+1)) (hm' : m (t+1) ≤ m t + 1) :
    t - m t ≤ (t+1) - m (t+1) ∧ (t+1) - m (t+1) ≤ t - m t + 1 := by omega

private theorem frac_le_log1p {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x/2 ≤ Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have hs : x/2 ≤ x/(1+x) := by
    gcongr
    linarith
  have he : x/(1+x) = 1 - (1+x)⁻¹ := by field_simp; ring
  exact hs.trans (he ▸ Real.one_sub_inv_le_log_of_pos hp)

/-- Geometric increments in the log prefixProd period imply controlled inactive margins.
    Constants chosen loosely to absorb at most one change of round inside a window. -/
theorem window_ratio {S : ℕ → ℝ} {l m : ℕ} (hm : 2 ≤ m)
    (hpos : ∀ t, 0 < S t)
    (hinc : ∀ c, l ≤ c → c < l+m →
      (1 + Real.log m / (64*m)) * S c ≤ S (c+1) ∧
      S (c+1) ≤ (1 + Real.log m / (8*m)) * S c) :
    (m:ℝ)^(-(1/8:ℝ)) ≤ S l / S (l+m) ∧
    S l / S (l+m) ≤ (m:ℝ)^(-(1/128:ℝ)) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hl := Real.log_nonneg hm1
  have ha : 0 ≤ Real.log m / (64*m) := by positivity
  have hb : 0 < 1 + Real.log m / (8*m) := by positivity
  have ha' : Real.log m / (64*m) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 64*m)).mpr
    linarith [Real.log_le_sub_one_of_pos hm0]
  have hloginc : ∀ c, l ≤ c → c < l+m →
      Real.log m / (128*m) ≤ Real.log (S (c+1)) - Real.log (S c) ∧
      Real.log (S (c+1)) - Real.log (S c) ≤ Real.log m / (8*m) := by
    intro c hc hc'
    obtain ⟨h1,h2⟩ := hinc c hc hc'
    have h3 := Real.log_le_log (mul_pos (show 0 < 1 + Real.log m / (64*m) by linarith) (hpos c)) h1
    have h4 := Real.log_le_log (hpos _) h2
    rw [Real.log_mul (by positivity) (hpos _).ne'] at h3 h4
    have hlo := frac_le_log1p ha ha'
    have hhi := Real.log_le_sub_one_of_pos hb
    constructor
    · calc
        _ = (Real.log m / (64*m))/2 := by ring
        _ ≤ _ := by linarith
    · linarith
  have hsum (i : ℕ) (hi : i ≤ m) :
      i * (Real.log m / (128*m)) ≤ Real.log (S (l+i)) - Real.log (S l) ∧
      Real.log (S (l+i)) - Real.log (S l) ≤ i * (Real.log m / (8*m)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨h1,h2⟩ := ih (by omega)
      obtain ⟨h3,h4⟩ := hloginc (l+i) (by omega) (by omega)
      simp only [← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
      constructor <;> nlinarith
  have ⟨h1,h2⟩ := hsum m le_rfl
  have hM1 : (m:ℝ) * (Real.log m/(128*m)) = Real.log m/128 := by field_simp
  have hM2 : (m:ℝ) * (Real.log m/(8*m)) = Real.log m/8 := by field_simp
  rw [hM1] at h1
  rw [hM2] at h2
  rw [Real.rpow_def_of_pos hm0, Real.rpow_def_of_pos hm0]
  have hN : 0 < S l / S (l+m) := div_pos (hpos _) (hpos _)
  constructor
  · rw [← Real.log_le_log_iff (Real.exp_pos _) hN, Real.log_exp,
      Real.log_div (hpos _).ne' (hpos _).ne']
    linarith
  · rw [← Real.log_le_log_iff hN (Real.exp_pos _), Real.log_exp,
      Real.log_div (hpos _).ne' (hpos _).ne']
    linarith

end E66Aux20.Rolling

namespace E66Aux20.Rolling

/-- Multiplicative increase at ordinal `t` adapts to the nearby active length. -/
noncomputable def step (w : ℕ) : ℝ := Real.log w / (32*w)

private theorem step_bounds {v m : ℕ} (hm : 3 ≤ m) (hv : v ≤ m) (hv' : m ≤ v+1) :
    Real.log m / (64*m) ≤ step v ∧ 2 * step v ≤ Real.log m / (8*m) := by
  have hV : (2:ℝ) ≤ v := by exact_mod_cast (by omega : 2 ≤ v)
  have hM : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hVM : (v:ℝ) ≤ m := by exact_mod_cast hv
  have hMV : (m:ℝ) ≤ v + 1 := by exact_mod_cast hv'
  have hvp : (0:ℝ) < v := by linarith
  have hlogv := Real.log_nonneg (show 1 ≤ (v:ℝ) by linarith)
  have hlogm := Real.log_nonneg (show 1 ≤ (m:ℝ) by linarith)
  have hlogvm := Real.log_le_log hvp hVM
  have hlogmv : Real.log m ≤ 2 * Real.log v := by
    have h : Real.log m ≤ Real.log ((v:ℝ)^2) := by
      apply Real.log_le_log hM
      nlinarith
    simpa [Real.log_pow] using h
  constructor
  · unfold step
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hlogmv hvp.le, mul_le_mul_of_nonneg_left hVM hlogv]
  · unfold step
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hlogvm hM.le,
      mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ 2*v by linarith) hlogv]

theorem window_ratio_of_length {S : ℕ → ℝ} (m : ℕ → ℕ) {t : ℕ}
    (hpos : ∀ c, 0 < S c) (hm : 3 ≤ m t) (hmt : m t ≤ t)
    (hnear : ∀ c, t-m t ≤ c → c<t → m c ≤ m t ∧ m t ≤ m c+1)
    (hinc : ∀ c, t-m t ≤ c → c<t →
      (1 + step (m c))*S c ≤ S (c+1) ∧ S (c+1) ≤ (1 + 2*step (m c))*S c) :
    (m t:ℝ)^(-(1/8:ℝ)) ≤ S (t-m t)/S t ∧
      S (t-m t)/S t ≤ (m t:ℝ)^(-(1/128:ℝ)) := by
  have heq : t - m t + m t = t := Nat.sub_add_cancel hmt
  have := window_ratio (S:=S) (l:=t-m t) (m:=m t) (by omega) hpos (by
    intro c hc hc'
    rw [heq] at hc'
    obtain ⟨h1,h2⟩ := hinc c hc hc'
    obtain ⟨h3,h4⟩ := hnear c hc hc'
    obtain ⟨h5,h6⟩ := step_bounds hm h3 h4
    constructor
    · exact (mul_le_mul_of_nonneg_right (add_le_add_right h5 1) (hpos c).le).trans h1
    · exact h2.trans (mul_le_mul_of_nonneg_right (add_le_add_right h6 1) (hpos c).le))
  rwa [heq] at this

end E66Aux20.Rolling

namespace E66Aux20.Rolling

/-- Control of the logarithmic mesh of the physical breakpoints, including the lower
    bound needed to make contributions from non-adjacent older intervals negligible. -/
theorem epoch_mesh {S : ℕ → ℝ} {l l' t : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (h_lt : S l ≤ S t)
    (hu1 : (1+a)*S t ≤ S (t+1)) (hu2 : S (t+1) ≤ (1+b)*S t)
    (hl1 : S l ≤ S l') (hl2 : S l' ≤ (1+b)*S l) :
    (1+a/2)*(S t+S l) ≤ S (t+1) + S l' ∧
    S (t+1) + S l' ≤ (1+b)*(S t+S l) := by
  constructor
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr h_lt)]
  · nlinarith

open Filter Topology Asymptotics
open scoped Topology

/-- At large windows, an individual ordinal's log-size is negligible even relative to
    the smaller inactive margin, not merely relative to the whole log-scale. -/
theorem tendsto_step_div_margin :
    Tendsto (fun m : ℕ ↦ step m / (m:ℝ)^(-(1/8:ℝ))) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ)<7/8 by norm_num)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun m : ℕ ↦ (Real.log m / ((m:ℝ)^(7/8:ℝ)))/32) atTop (𝓝 0) := by
    simpa using h.div_const 32
  refine h'.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with m hm
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hh : (m:ℝ) ^ (7/8:ℝ) = m * (m:ℝ)^(-(1/8:ℝ)) := by
    have ee : (7/8:ℝ) = 1 + -(1/8) := by norm_num
    rw [ee, Real.rpow_add hm0, Real.rpow_one]
  rw [hh, step]
  ring

end E66Aux20.Rolling
#print axioms E66Aux20.Rolling.window_ratio_of_length
#print axioms E66Aux20.Rolling.tendsto_step_div_margin
