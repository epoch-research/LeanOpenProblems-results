import FormalConjecturesUtil

/-! # Passing from dense examples at field sizes to asymptotic lower bounds -/

open Asymptotics Filter SimpleGraph
namespace Erdos571
variable {V : Type*} (G : SimpleGraph V)

theorem lower_bounded_gaps {α K C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ (m : ℝ) ≤ K * n ∧
        (m : ℝ)^α ≤ C * extremalNumber m G) :
    (fun n : ℕ ↦ (n:ℝ)^α) =O[atTop] (fun n : ℕ ↦ (extremalNumber n G : ℝ)) := by
  refine isBigO_iff.mpr ⟨C * (2 * K^2), ?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with n hn hn2
  obtain ⟨m,hm,hm',he⟩ := hn
  have hm2 := hn2.trans hm
  have hc := antitoneOn_extremalNumber_div_choose_two G hn2 hm2 hm
  change (extremalNumber m G / (m.choose 2) : ℝ) ≤ (extremalNumber n G / (n.choose 2) : ℝ) at hc
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hm2) (by exact_mod_cast Nat.choose_pos hn2)] at hc
  have hnn : 2 ≤ (n:ℝ) := by exact_mod_cast hn2
  have hmn : 0 ≤ K * n := by linarith [show 0 ≤ (m:ℝ) by positivity]
  have hcn : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn2
  have hc2 : (m.choose 2 : ℝ) ≤ 2*K^2*(n.choose 2) := by
    rw [Nat.cast_choose_two,Nat.cast_choose_two]
    have hmsq := sq_le_sq₀ (by positivity : 0 ≤ (m:ℝ)) hmn |>.2 hm'
    nlinarith [mul_nonneg (sq_nonneg K) (show 0 ≤ (n:ℝ)*(n-2) by nlinarith)]
  have hex : (extremalNumber m G : ℝ) ≤ 2*K^2*extremalNumber n G := by
    apply (le_of_mul_le_mul_right _ hcn)
    calc
      _ ≤ _ := hc
      _ ≤ _ := mul_le_mul_of_nonneg_left hc2 (by positivity)
      _ = _ := by ring
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) α),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n G))]
  calc
    _ ≤ (m:ℝ)^α := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hα
    _ ≤ _ := he
    _ ≤ _ := mul_le_mul_of_nonneg_left hex hC
    _ = _ := by ring

theorem lower_geometric (b d : ℕ) (hb : 1 < b) (hd : 0 < d) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (h : ∀ᶠ k : ℕ in atTop, ((d*b^k : ℕ):ℝ)^α ≤ C * extremalNumber (d*b^k) G) :
    (fun n : ℕ ↦ (n:ℝ)^α) =O[atTop] (fun n : ℕ ↦ (extremalNumber n G : ℝ)) := by
  apply lower_bounded_gaps G (K := d*b) hα hC
  obtain ⟨k0,h0⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (b^k0),eventually_ge_atTop 1] with n hn hpos
  let k := (Nat.log b n).succ
  have hk : k0 ≤ k := (Nat.le_log_of_pow_le hb hn).trans (Nat.le_succ _)
  refine ⟨d*b^k,?_,?_,h0 k hk⟩
  · calc n ≤ b^k := (Nat.lt_pow_succ_log_self hb n).le
         _ ≤ _ := Nat.le_mul_of_pos_left _ hd
  · have h' := Nat.pow_log_le_self b (x:=n) (by omega)
    exact_mod_cast show d*b^k ≤ d*b*n by dsimp [k]; rw [pow_succ]; nlinarith only [Nat.mul_le_mul_left (d*b) h']

theorem lower_from_field_hosts (p b s : ℕ) (hp : 1 < p) (hb : 0 < b)
    (h : ∀ᶠ k : ℕ in atTop, (p^k)^(b+s) ≤ extremalNumber (2*(p^k)^b) G) :
    (fun n : ℕ ↦ (n:ℝ)^(((b+s:ℕ):ℝ)/b)) =O[atTop] (fun n : ℕ ↦ (extremalNumber n G : ℝ)) := by
  let α : ℝ := ((b+s:ℕ):ℝ)/b
  apply lower_geometric G (p^b) 2 (one_lt_pow₀ hp (by omega)) (by decide) (C:=2^α) (by positivity) (by positivity)
  filter_upwards [h] with k hk
  have hk' : (p^b)^k = (p^k)^b := by simp only [← pow_mul, Nat.mul_comm b k]
  rw [hk', Nat.cast_mul,Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (((p^k)^(b+s) : ℕ) : ℝ) := by
      simp only [Nat.cast_pow]
      rw [← Real.rpow_natCast ((p:ℝ)^k) b,
        ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]
      rw [Real.rpow_natCast]
    _ ≤ _ := by exact_mod_cast hk
end Erdos571
