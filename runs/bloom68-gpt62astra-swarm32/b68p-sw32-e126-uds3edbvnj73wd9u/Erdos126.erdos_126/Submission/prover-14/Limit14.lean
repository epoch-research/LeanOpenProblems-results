import FormalConjecturesUtil

/-! Transferring a pointwise polynomial cardinal bound to the extremal function. -/

open Filter Asymptotics

namespace Erdos126

lemma tendsto_of_poly14 {f : ℕ → ℕ} {C d : ℕ} (h : ∀ n, n ≤ C * (f n + 1)^d) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  have hf : Tendsto f atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_gt_atTop (C * k^d)] with n hn
    by_contra! hlt
    have h' : f n + 1 ≤ k := hlt
    exact (not_le.mpr hn) ((h n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h' d)))
  have hfR : Tendsto (fun n => (f n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hf
  have hplus : Tendsto (fun n => (f n : ℝ) + 1) atTop atTop := hfR.atTop_add tendsto_const_nhds
  apply tendsto_atTop.2
  intro r
  obtain ⟨k, hkr⟩ := exists_nat_ge r
  have hlog₀ := isLittleO_iff_nat_mul_le.1 Real.isLittleO_log_id_atTop (2 * (k * (d + 1)))
  filter_upwards [hplus.eventually hlog₀, hf.eventually_ge_atTop C, hf.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℕ)] with n hlog hC hfn hn
  have hn' : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hn'' : (0 : ℝ) < n := by positivity
  have hnpoly : n ≤ (f n + 1)^(d + 1) := by
    rw [pow_succ, mul_comm]
    exact (h n).trans (Nat.mul_le_mul_right _ (by omega))
  have hnR : (n : ℝ) ≤ ((f n : ℝ)+1)^(d+1) := by exact_mod_cast hnpoly
  have hln := Real.log_le_log hn'' hnR
  rw [Real.log_pow] at hln
  have h1 : (1 : ℝ) ≤ f n := by exact_mod_cast hfn
  have hlog' : (2 * ((k:ℝ) * ((d:ℝ)+1))) * Real.log ((f n : ℝ)+1) ≤ (f n:ℝ)+1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith only [h1] : 1 ≤ (f n:ℝ)+1)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ f n + 1)] using hlog
  apply hkr.trans ((le_div_iff₀ hn').2 ?_)
  have hk := mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg (α := ℝ) k)
  push_cast at hk
  linarith only [hk, (by nlinarith only [hlog', h1] :
    (k:ℝ) * ((d+1:ℝ)*Real.log ((f n:ℝ)+1)) ≤ f n)]

lemma exists_extremizer14 {s : Finset ℕ → ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, IsGreatest { m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ s A } (f n))
    (n : ℕ) : ∃ A : Finset ℕ, A.card = n ∧ s A = f n := by
  by_contra! h
  apply (Nat.not_succ_le_self (f n))
  apply (hf n).2
  intro A hA
  exact Nat.lt_of_le_of_ne ((hf n).1 A hA) (Ne.symm (h A hA))

lemma extremal_tendsto14 {s : Finset ℕ → ℕ} {f : ℕ → ℕ}
    (hf : ∀ n, IsGreatest { m : ℕ | ∀ A : Finset ℕ, A.card = n → m ≤ s A } (f n))
    {C d : ℕ} (hpoly : ∀ A, A.card ≤ C * (s A + 1)^d) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply tendsto_of_poly14 (C := C) (d := d)
  intro n
  rcases exists_extremizer14 hf n with ⟨A, rfl, hs⟩
  simpa only [hs] using hpoly A

end Erdos126
