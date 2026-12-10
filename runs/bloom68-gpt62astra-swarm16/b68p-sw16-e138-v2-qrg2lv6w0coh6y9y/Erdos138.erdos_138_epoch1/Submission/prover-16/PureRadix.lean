import FormalConjecturesUtil

/-! Numerical choices for the variable-dimension progression construction. -/

namespace Erdos138.PureRadix
open Filter

/-- Any fixed polynomial is eventually bounded by the dyadic exponential. -/
theorem eventually_poly (A B : ℕ) : ∀ᶠ n : ℕ in atTop, A * n ^ B ≤ 2 ^ n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) B (by norm_num : 1 < (2:ℝ))).def
    (by positivity : 0 < 1 / ((A:ℝ)+1))
  filter_upwards [h] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^B),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^n)] at hn
  have h1 : (n:ℝ)^B ≤ (2:ℝ)^n / ((A:ℝ)+1) := by convert hn using 1; ring
  have h2 := (le_div_iff₀ (by positivity : (0:ℝ)<(A:ℝ)+1)).1 h1
  have h3 : (A:ℝ)*(n:ℝ)^B ≤ (2:ℝ)^n := by nlinarith [pow_nonneg (n.cast_nonneg : (0:ℝ)≤n) B]
  exact_mod_cast h3

/-- All fixed-polynomial word-count and radix-dissociation factors fit in one ambient prime. -/
theorem eventually_poly_block (A B : ℕ) : ∀ᶠ n : ℕ in atTop,
    (A * (n ^ 13 + 1)^B) ^ (n ^ 6) ≤ 2 ^ (n ^ 7) := by
  filter_upwards [eventually_poly (A * 2^B) (13*B), eventually_ge_atTop 1] with n h hn
  have hn13 : 1 ≤ n^13 := Nat.one_le_pow _ _ hn
  have hfit : A * (n^13+1)^B ≤ 2^n := by
    calc _ ≤ A * (2*n^13)^B := by gcongr; omega
         _ = A*2^B*n^(13*B) := by rw [mul_pow, pow_mul]; ac_rfl
         _ ≤ _ := h
  calc _ ≤ (2 ^ n)^(n^6) := Nat.pow_le_pow_left hfit _
       _ = _ := by rw [← pow_mul]; congr 1; ring

def rate (b : ℕ) : ℕ := 8192*(b+1)

theorem rate_pos (b : ℕ) : 0 < rate b := by dsimp [rate]; positivity

theorem prime_exists (C n : ℕ) : ∃ p : ℕ, p.Prime ∧ 2^(C*n^7)<p ∧ p≤2*2^(C*n^7) :=
  Nat.exists_prime_lt_and_le_two_mul _ (by positivity)

theorem next_thirteenth_lt {b C n p : ℕ} (hn : 1 ≤ n) (hc : rate b ≤ C)
    (hp : 2 ^ (C * n^7) < p) : b ^ ((n+1)^13) < p^(n^6) := by
  have hh : (n+1)^13 ≤ 8192*n^13 := by
    calc _ ≤ (2*n)^13 := Nat.pow_le_pow_left (by omega) _
         _ = 8192*n^13 := by ring
  have hE : (b+1)*(n+1)^13 ≤ C*n^7*n^6 := by
    calc _ ≤ (b+1)*(8192*n^13) := Nat.mul_le_mul_left _ hh
         _ = rate b*n^13 := by unfold rate; ring
         _ ≤ C*n^13 := Nat.mul_le_mul_right _ hc
         _ = _ := by ring
  calc b^((n+1)^13) ≤ (2^(b+1))^((n+1)^13) := Nat.pow_le_pow_left (by
          have : b+1 < 2^(b+1) := Nat.lt_two_pow_self
          omega) _
       _ ≤ (2^(C*n^7))^(n^6) := by
          rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right (by decide) hE
       _ < _ := Nat.pow_lt_pow_left hp (by positivity)

/-- Casting a dyadic estimate to a real exponential estimate, without computing logarithms. -/
theorem cast_le_exp_of_le_two_pow {x t : ℕ} (h : x ≤ 2^t) : (x : ℝ) ≤ Real.exp t := by
  calc (x:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast h
       _ ≤ (Real.exp 1)^t := by gcongr; linarith [Real.add_one_le_exp 1]
       _ = _ := by rw [← Real.exp_nat_mul]; simp

theorem count_bound {n p C : ℕ} (hn : 1 ≤ n) (hp : p ≤ 2*2^(C*n^7)) :
    (p^(n^6))^2 ≤ 2^((2*C+2)*n^13) := by
  have hpp : p ≤ 2^(C*n^7+1) := by simpa [pow_succ, mul_comm] using hp
  rw [← pow_mul]
  calc _ ≤ (2^(C*n^7+1))^(n^6*2) := Nat.pow_le_pow_left hpp _
       _ ≤ _ := by
         rw [← pow_mul]
         apply Nat.pow_le_pow_right (by decide)
         have h6 : n^6 ≤ n^13 := Nat.pow_le_pow_right hn (by decide)
         nlinarith only [h6]

theorem count_exp {n p C : ℕ} (hn : 1≤n) (hp : p≤2*2^(C*n^7)) :
    ((p^(n^6))^2:ℕ) ≤ Real.exp ((2*(C:ℝ)+2)*(n:ℝ)^13) := by
  have := cast_le_exp_of_le_two_pow (count_bound hn hp)
  convert this using 1 <;> push_cast <;> ring

def wordCap (p D k : ℕ) := p^2*(k*(k+1)+1)^(3*D)
def heightCap (p D k : ℕ) := 64*D*p^2*k^2+1

private theorem square_le_two {p n C : ℕ} (hn : 1≤n) (hp : p≤2*2^(C*n^7)) :
    p^2 ≤ 2^((2*C+2)*n^7) := by
  have hp' : p≤2^(C*n^7+1) := by simpa [pow_succ,mul_comm] using hp
  calc _ ≤ (2^(C*n^7+1))^2 := Nat.pow_le_pow_left hp' _
       _ ≤ _ := by rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide)
                   have h7 : 1≤n^7 := Nat.one_le_pow _ _ hn
                   nlinarith only [h7]

theorem eventually_word_cap (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ p ≤ 2*2^(C*n^7),
    wordCap p (n^6) (n^13) ≤ 2^((2*C+3)*n^7) := by
  filter_upwards [eventually_poly_block 1 6, eventually_ge_atTop 1] with n hh hn p hp
  let k := n^13
  have hx : (k*(k+1)+1)^3 ≤ 1*(k+1)^6 := by
    calc _ ≤ ((k+1)^2)^3 := by gcongr; nlinarith
         _ = _ := by ring
  unfold wordCap
  calc _ ≤ 2^((2*C+2)*n^7)*2^(n^7) := by
            apply Nat.mul_le_mul (square_le_two hn hp)
            rw [pow_mul]; exact (Nat.pow_le_pow_left hx _).trans hh
       _ = _ := by rw [← pow_add]; congr 1; ring

theorem eventually_height_cap (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ p ≤ 2*2^(C*n^7),
    heightCap p (n^6) (n^13) ≤ 2 ^ ((2*C+4)*n^7) := by
  filter_upwards [eventually_poly 64 32, eventually_ge_atTop 1] with n hh hn p hp
  have hh' : 64*n^6*(n^13)^2 ≤ 2^(n^7) := by
    calc _ = 64*n^32 := by ring
         _ ≤ _ := hh
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by simpa using (Nat.pow_le_pow_right hn (show 1≤7 by decide)))
  have hprod : 64*n^6*p^2*(n^13)^2 ≤ 2^((2*C+3)*n^7) := by
    calc _ = (64*n^6*(n^13)^2)*p^2 := by ring
         _ ≤ (2^(n^7))*2^((2*C+2)*n^7) := Nat.mul_le_mul hh' (square_le_two hn hp)
         _ = _ := by rw [← pow_add]; congr 1; ring
  unfold heightCap
  calc _ ≤ 2^((2*C+3)*n^7)+1 := Nat.add_le_add_right hprod 1
       _ ≤ 2^((2*C+3)*n^7+1) := by
         rw [pow_succ (2:ℕ) ((2*C+3)*n^7)]
         have : 0 < 2^((2*C+3)*n^7) := by positivity
         omega
       _ ≤ _ := by apply Nat.pow_le_pow_right (by decide); have := Nat.one_le_pow 7 n hn; nlinarith

theorem eventually_dissoc (C : ℕ) (hc : 0<C) : ∀ᶠ n : ℕ in atTop,
    ∀ p : ℕ, 2^(C*n^7) < p →
      10*(n^6)*(n^13)^2*((n^13)^3)^(n^6) < p := by
  filter_upwards [eventually_poly_block 10 6, eventually_ge_atTop 1] with n hh hn p hp
  let k := n^13
  let D := n^6
  have hk : 1≤k := Nat.one_le_pow _ _ hn
  have hD : 1≤D := Nat.one_le_pow _ _ hn
  have hDk : D≤k := Nat.pow_le_pow_right hn (by decide)
  have hx : 10*D*k^2 ≤ 10*(k+1)^3 := by
    calc _ ≤ 10*k*k^2 := by gcongr
         _ ≤ _ := by nlinarith [sq_nonneg (k:ℤ)]
  have hy : (10*D*k^2) * (k^3)^D ≤ (10*(k+1)^6)^D := by
    calc _ ≤ (10*(k+1)^3)^D * ((k+1)^3)^D := by
               apply Nat.mul_le_mul (hx.trans ?_) (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _)
               simpa using Nat.pow_le_pow_right (show 1 ≤ 10 * (k+1)^3 by exact Nat.one_le_of_lt (by positivity)) hD
         _ = _ := by rw [←mul_pow]; congr 1; ring
  exact ((hy.trans hh).trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hc))).trans_lt hp

/-- Numeric hypothesis of the clipped balancing lemma, uniform in the choice of radix. -/
theorem eventually_trunc (C : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ p ≤ 2*2^(C*n^7),
    2*(wordCap p (n^6) (n^13):ℝ)*Real.exp (-((n:ℝ)^8)/80) < 1 := by
  filter_upwards [eventually_word_cap C, eventually_ge_atTop (80*(2*C+5)+1)] with n hh hn p hp
  have hn1 : 1≤n := by omega
  have he := cast_le_exp_of_le_two_pow (hh p hp)
  push_cast at he
  have hn' : (80*(2*(C:ℝ)+5)+1) ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 80*(2*(C:ℝ)+4)*(n:ℝ)^7 < (n:ℝ)^8 := by
    calc _ < (n:ℝ)*(n:ℝ)^7 := by apply mul_lt_mul_of_pos_right (by linarith only [hn']) (pow_pos (by exact_mod_cast hn1 : 0 < (n:ℝ)) _)
         _ = _ := by ring
  have h7 : 1≤(n:ℝ)^7 := one_le_pow₀ (by exact_mod_cast hn1)
  calc _ ≤ Real.exp 1 * Real.exp ((2*(C:ℝ)+3)*(n:ℝ)^7) * Real.exp (-((n:ℝ)^8)/80) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            exact mul_le_mul (by linarith [Real.add_one_le_exp 1]) he (by positivity) (Real.exp_nonneg 1)
       _ < _ := by rw [←Real.exp_add, ←Real.exp_add, Real.exp_lt_one_iff]; linarith only [h7,hx]

/-- The deterministic mass budgets discarded by the exceptional-prime selection. -/
theorem eventually_lost_mass : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^4 * (n:ℝ)^8 ≤ (n:ℝ)^13 / 4 ∧
    (n:ℝ)^4 * (n:ℝ)^5 ≤ (n:ℝ)^13 / 40 := by
  filter_upwards [eventually_ge_atTop 40] with n hn
  have hn1 : (40:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ)≤n := by linarith
  constructor
  · calc _ = (n:ℝ)^12 := by ring
         _ ≤ (n:ℝ)^12*((n:ℝ)/4) := le_mul_of_one_le_right (by positivity) (by linarith)
         _ = _ := by ring
  · calc _ = (n:ℝ)^9 := by ring
         _ ≤ (n:ℝ)^9*((n:ℝ)^4/40) := by
             apply le_mul_of_one_le_right (by positivity)
             have hpow : (n:ℝ) ≤ (n:ℝ)^4 := by simpa using (pow_le_pow_right₀ h1 (show 1≤4 by decide))
             linarith
         _ = _ := by ring

end Erdos138.PureRadix
namespace Erdos138.PureRadix
open Filter

/-- All scale inequalities used in selecting the digit prime and the templates, packaged. -/
structure Scales (b C n p : ℕ) : Prop where
  prime : p.Prime
  lower : 2^(C*n^7) < p
  upper : p ≤ 2*2^(C*n^7)
  nlarge : 40 ≤ n
  domain : b^((n+1)^13) < p^(n^6)
  separated : 10*(n^6)*(n^13)^2*((n^13)^3)^(n^6) < p
  wordCap_le : wordCap p (n^6) (n^13) ≤ 2^((2*C+3)*n^7)
  heightCap_le : heightCap p (n^6) (n^13) ≤ 2^((2*C+4)*n^7)
  trunc : 2*(wordCap p (n^6) (n^13):ℝ)*Real.exp (-((n:ℝ)^8)/80) < 1
  lostLong : (n:ℝ)^4 * (n:ℝ)^8 ≤ (n:ℝ)^13 / 4
  lostClip : (n:ℝ)^4 * (n:ℝ)^5 ≤ (n:ℝ)^13 / 40
  nAP : (p^(n^6))^2 ≤ 2^((2*C+2)*n^13)

theorem large (b C : ℕ) (hC : rate b ≤ C) : ∀ᶠ n : ℕ in atTop, ∃ p, Scales b C n p := by
  have hC0 := (rate_pos b).trans_le hC
  filter_upwards [eventually_ge_atTop 40,eventually_dissoc C hC0,eventually_word_cap C,
    eventually_height_cap C,eventually_trunc C,eventually_lost_mass] with n hn hd hw hh ht hl
  obtain ⟨p, hp, h₀, h₁⟩ := prime_exists C n
  have hn1 : 1≤n := by omega
  exact ⟨p,hp,h₀,h₁,hn,next_thirteenth_lt hn1 hC h₀,hd _ h₀,hw p h₁,hh p h₁,
    ht p h₁,hl.1,hl.2,count_bound hn1 h₁⟩

end Erdos138.PureRadix
