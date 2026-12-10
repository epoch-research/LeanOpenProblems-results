import Mathlib

/-! Interpolating a geometric sequence of host orders.  Use antitonicity of the
normalized extremal number; no assumption about isolated vertices is needed. -/
namespace E571Lower
open SimpleGraph Filter Asymptotics

private theorem bracket_orders {s b B n : ℕ} (hs : 1 < s) (hb : 0 < b) (hn : 2 < n)
    (hB : 2*B^b < n) : ∃ l : ℕ, l ≠ 0 ∧ B < s^l ∧ n ≤ 2*(s^l)^b ∧ 2*(s^l)^b ≤ s^b*n := by
  have hex : ∃ l : ℕ, n ≤ 2*(s^l)^b := by
    have h₁ : n < s^n := Nat.lt_pow_self hs
    have h₂ := Nat.le_self_pow hb.ne' (s^n)
    exact ⟨n,by omega⟩
  have hh := Nat.find_spec hex
  have h₀ : Nat.find hex ≠ 0 := by
    intro h
    simp [h] at hh
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h₀
  have hk' := Nat.find_min hex (show k < Nat.find hex by omega)
  have hpre : 2*(s^k)^b ≤ n := (lt_of_not_ge hk').le
  refine ⟨Nat.find hex,h₀,?_,hh,?_⟩
  · by_contra! hn'
    have := Nat.pow_le_pow_left hn' b
    omega
  · rw [hk, pow_succ, mul_pow]
    calc
      2*((s^k)^b*s^b) = s^b*(2*(s^k)^b) := by ring
      _ ≤ s^b*n := Nat.mul_le_mul_left _ hpre

private theorem density_transfer {W : Type} (H : SimpleGraph W) {n N C : ℕ}
    (hn : 2 ≤ n) (hnN : n ≤ N) (hN : N ≤ C*n) :
    (extremalNumber N H : ℝ) ≤ 4*(C:ℝ)^2*(extremalNumber n H : ℝ) := by
  have hN' := hn.trans hnN
  have hnc : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos hn
  have hNc : (0:ℝ) < N.choose 2 := by exact_mod_cast Nat.choose_pos hN'
  have hcross := (div_le_div_iff₀ hNc hnc).mp <|
    antitoneOn_extremalNumber_div_choose_two H (show n ∈ Set.Ici 2 from hn) hN' hnN
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ)^2 ≤ 4*(n.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr hn')]
  have h₂ : (N.choose 2:ℝ) ≤ (C:ℝ)^2*(n:ℝ)^2 := calc
    _ ≤ (N:ℝ)^2 := by rw [Nat.cast_choose_two]; nlinarith [sq_nonneg (N:ℝ),Nat.cast_nonneg (α := ℝ) N]
    _ ≤ ((C:ℝ)*n)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hN) _
    _ = _ := mul_pow ..
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ)^2)).mp
  calc
    _ ≤ (extremalNumber N H:ℝ)*(4*(n.choose 2:ℝ)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = 4*((extremalNumber N H:ℝ)*(n.choose 2:ℝ)) := by ring
    _ ≤ 4*((extremalNumber n H:ℝ)*(N.choose 2:ℝ)) := mul_le_mul_of_nonneg_left hcross (by norm_num)
    _ ≤ 4*((extremalNumber n H:ℝ)*((C:ℝ)^2*(n:ℝ)^2)) := by gcongr
    _ = _ := by ring

private theorem host_rpow {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) (q : ℕ) :
    ((2*q^b : ℕ) : ℝ)^(2-(a:ℝ)/b) ≤ 4*(q^(2*b-a) : ℕ) := by
  let r := 2-(a:ℝ)/b
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hr : r ≤ 2 := sub_le_self _ (by positivity)
  have hbr : (b:ℝ)*r = ((2*b-a : ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : a ≤ 2*b),Nat.cast_mul,Nat.cast_ofNat]
    dsimp [r]; field_simp
  have h₂ : (2:ℝ)^r ≤ 4 := calc
    _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
    _ = _ := by norm_num
  push_cast
  change ((2:ℝ)*(q:ℝ)^b)^r ≤ _
  rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul (by positivity),hbr,Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

/-- A lower bound on all sufficiently large finite-field orders gives a lower
bound at every sufficiently large integer order. -/
theorem lower_of_field_orders {W : Type} (H : SimpleGraph W) {s a b B : ℕ} (hs : 1 < s)
    (hab : a ≤ b) (hb : 0 < b) (h : ∀ l : ℕ, l ≠ 0 → B < s^l →
      (s^l)^(2*b-a) ≤ extremalNumber (2*(s^l)^b) H) :
    IsBigO atTop (fun n : ℕ => (n:ℝ)^(2-(a:ℝ)/b)) (fun n : ℕ => (extremalNumber n H:ℝ)) := by
  let C := s^b
  apply IsBigO.of_bound (16*(C:ℝ)^2)
  filter_upwards [eventually_ge_atTop (2*B^b+3)] with n hn
  obtain ⟨l,hl,hlB,hnN,hN⟩ := bracket_orders hs hb (show 2 < n by omega) (show 2*B^b < n by omega)
  let N := 2*(s^l)^b
  have hE : ((s^l)^(2*b-a) : ℕ) ≤ (extremalNumber N H:ℝ) := by exact_mod_cast h l hl hlB
  have ht := density_transfer H (show 2 ≤ n by omega) hnN hN
  have hdiv : (a:ℝ)/(b:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  have hr : 0 ≤ 2-(a:ℝ)/b := by linarith
  simp only [Real.norm_natCast,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  calc
    _ ≤ (N:ℝ)^(2-(a:ℝ)/b) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnN) hr
    _ ≤ 4*((s^l)^(2*b-a):ℕ) := host_rpow hab hb _
    _ ≤ 4*(extremalNumber N H:ℝ) := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ ≤ 4*(4*(C:ℝ)^2*(extremalNumber n H:ℝ)) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = _ := by ring

end E571Lower
