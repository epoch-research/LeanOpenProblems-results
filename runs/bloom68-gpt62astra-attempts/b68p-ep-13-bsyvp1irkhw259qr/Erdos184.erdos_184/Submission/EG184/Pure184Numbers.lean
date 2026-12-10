import Submission.EG184.Boost184

/-! A power scale for simultaneous integral routing and counting bounds. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Pure184

/-- The largest natural hundredth root, with intentionally loose upper slack. -/
theorem power_scale {n : ℕ} (hn : (2^100)^100 ≤ n) :
    ∃ x : ℕ, 2^100 ≤ x ∧ x^100 ≤ n ∧ n ≤ x^101 := by
  let x := Nat.findGreatest (fun z ↦ z^100 ≤ n) n
  have h0 : 2^100 ≤ n := le_trans (Nat.le_self_pow (by decide : 100 ≠ 0) _) hn
  have hx : 2^100 ≤ x := Nat.le_findGreatest h0 hn
  have hx1 : 1 ≤ x := le_trans (by decide : 1 ≤ 2^100) hx
  refine ⟨x,hx,Nat.findGreatest_spec (P := fun z ↦ z^100 ≤ n) h0 hn,?_⟩
  by_cases h : x+1 ≤ n
  · have ht : n < (x+1)^100 := lt_of_not_ge fun he ↦ (Nat.not_succ_le_self x) (Nat.le_findGreatest h he)
    calc n ≤ (x+1)^100 := ht.le
         _ ≤ (2*x)^100 := Nat.pow_le_pow_left (by omega) _
         _ = 2^100 * x^100 := mul_pow ..
         _ ≤ x*x^100 := Nat.mul_le_mul_right _ hx
         _ = x^101 := by ring
  · exact (show n ≤ x by omega).trans (Nat.le_self_pow (by decide : 101 ≠ 0) _)

theorem scale_degree {n x d : ℕ} (hx : 8 ≤ x) (hn : x^100 ≤ n)
    (hd : (n : ℝ)^(989/1000 : ℝ)/8 ≤ d) : x^97 ≤ d := by
  have hx8 : (8 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : 1 ≤ (x : ℝ) := by linarith
  have hpow : ((x:ℝ)^100)^(989/1000 : ℝ) = (x:ℝ)^(100*(989/1000) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (x:ℝ))]; norm_num
  have h : (x:ℝ)^98 ≤ (n:ℝ)^(989/1000:ℝ) := calc
    _ = (x:ℝ)^(98:ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (x:ℝ)^(100*(989/1000):ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    _ = _ := hpow.symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
  have h' := mul_le_mul_of_nonneg_left hx8 (by positivity : 0 ≤ (x:ℝ)^97)
  rw [pow_succ] at h
  exact_mod_cast (show (x:ℝ)^97 ≤ d by linarith)

theorem scale_edges {n x m : ℕ} (hx : 1 ≤ x) (hn : n ≤ x^101)
    (hm : (m : ℝ) ≤ (n:ℝ)^(13/10:ℝ)) : m ≤ x^132 := by
  have hf : (m : ℝ) ≤ (x:ℝ)^132 := calc
    _ ≤ _ := hm
    _ ≤ ((x:ℝ)^101)^(13/10:ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
    _ = (x:ℝ)^(101*(13/10):ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (x:ℝ))]; norm_num
    _ ≤ (x:ℝ)^(132:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by norm_num)
    _ = _ := Real.rpow_natCast _ _
  exact_mod_cast hf

theorem scale_separator {n x : ℕ} (hx : 100 ≤ x) (hn : n ≤ x^101) :
    100*n*x^86 ≤ (x^97)^2 ∧ 2*n/x^97 ≤ x^5 ∧ 9*n/x^97 + 2 ≤ x^6 := by
  have hx1 : 1 ≤ x := by omega
  have mono {i j : ℕ} (h : i ≤ j) := Nat.pow_le_pow_right hx1 h
  have mul (k : ℕ) (h : k ≤ x) (i : ℕ) : k*x^i ≤ x^(i+1) := by
    simpa only [pow_succ, mul_comm (x^i) x] using Nat.mul_le_mul_right (x^i) h
  have quo (k : ℕ) (h : k ≤ x) : k*n/x^97 ≤ x^5 := by
    apply Nat.div_le_of_le_mul
    calc k*n ≤ k*x^101 := Nat.mul_le_mul_left _ hn
         _ ≤ x^102 := mul k h 101
         _ = x^97 * x^5 := by rw [←pow_add]
  refine ⟨?_,quo 2 (by omega),?_⟩
  · calc 100*n*x^86 ≤ x^102*x^86 := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hn).trans (mul 100 hx 101))
         _ ≤ (x^97)^2 := by rw [←pow_add, ←pow_mul]; exact mono (by decide)
  · have h := quo 9 (by omega)
    have h' : 3*x^5 ≤ x^6 := mul 3 (by omega) 5
    have h'' : 0 < x^5 := by positivity
    omega

end EG184Work.Pure184

namespace EG184Work.Pure184

/-- Numeric accounting for `r=σ=x^84`, even chunk cap `2*x^68`, and
router length `x^6`. All constants are uniform in the graph and its order. -/
theorem batch_budgets {n x g t m : ℕ} (hx : 100 ≤ x) (hn : x^100 ≤ n)
    (hg : g ≤ x^5) (hm : m ≤ x^132) (ht : t*x^84 ≤ 2*m) :
    x^84+2+2*x^84 ≤ x^86 ∧
    2*(2*m)*x^6/x^84 + (t+6*x^68) + 6*x^68*(x^6+1) ≤ x^86 ∧
    m/x^68 ≤ n ∧ t^2 ≤ n ∧ t*g ≤ n ∧
    g^2*(2*x^84+1) + g*(2*x^84+1) + n ≤ 3*n := by
  have hx1 : 1 ≤ x := by omega
  have pos (i : ℕ) : 0 < x^i := by positivity
  have mono {i j : ℕ} (h : i ≤ j) := Nat.pow_le_pow_right hx1 h
  have mul (k : ℕ) (h : k ≤ x) (i : ℕ) : k*x^i ≤ x^(i+1) := by
    simpa only [pow_succ, mul_comm (x^i) x] using Nat.mul_le_mul_right (x^i) h
  have hot : t ≤ x^49 := by
    apply Nat.le_of_mul_le_mul_right _ (pos 84)
    calc t*x^84 ≤ 2*m := ht
         _ ≤ 2*x^132 := Nat.mul_le_mul_left _ hm
         _ ≤ x^133 := mul 2 (by omega) 132
         _ = x^49*x^84 := by rw [←pow_add]
  have d : x^84 + 2 + 2*x^84 ≤ x^86 := by
    have h : 5*x^84 ≤ x^86 := (mul 5 (by omega) 84).trans (mono (by decide))
    have := pos 84; omega
  refine ⟨d,?_,?_,?_,?_,?_⟩
  · have sat : 2*(2*m)*x^6/x^84 ≤ x^55 := by
      apply Nat.div_le_of_le_mul
      calc 2*(2*m)*x^6 ≤ 2*(2*x^132)*x^6 := by gcongr
           _ = 4*x^138 := by ring
           _ ≤ x^139 := mul 4 (by omega) 138
           _ = x^84*x^55 := by rw [←pow_add]
    have h74 : 6*x^68*(x^6+1) ≤ 12*x^74 := by
      calc _ ≤ 6*x^68*(2*x^6) := Nat.mul_le_mul_left _ (by have := pos 6; omega)
           _ = _ := by ring
    have c : 20*x^74 ≤ x^86 := (mul 20 (by omega) 74).trans (mono (by decide))
    have a : x^55 ≤ x^74 := mono (by decide)
    have b : t ≤ x^74 := hot.trans (mono (by decide))
    have e : x^68 ≤ x^74 := mono (by decide)
    omega
  · apply Nat.div_le_of_le_mul
    calc m ≤ x^132 := hm
         _ ≤ x^(68+100) := mono (by decide)
         _ = x^68*x^100 := pow_add ..
         _ ≤ x^68*n := Nat.mul_le_mul_left _ hn
  · calc t^2 ≤ (x^49)^2 := Nat.pow_le_pow_left hot _
         _ = x^98 := (pow_mul ..).symm
         _ ≤ n := (mono (by decide : 98 ≤ 100)).trans hn
  · calc t*g ≤ x^49*x^5 := Nat.mul_le_mul hot hg
         _ = x^54 := (pow_add ..).symm
         _ ≤ n := (mono (by decide : 54 ≤ 100)).trans hn
  · have h85 : 2*x^84+1 ≤ x^85 := by have h : 3*x^84 ≤ x^85 := mul 3 (by omega) 84; have := pos 84; omega
    have h1 : g^2*(2*x^84+1) ≤ n := calc
      _ ≤ (x^5)^2*x^85 := Nat.mul_le_mul (Nat.pow_le_pow_left hg _) h85
      _ = x^95 := by rw [←pow_mul,←pow_add]
      _ ≤ n := (mono (by decide : 95 ≤ 100)).trans hn
    have h2 : g*(2*x^84+1) ≤ n := calc
      _ ≤ x^5*x^85 := Nat.mul_le_mul hg h85
      _ = x^90 := (pow_add ..).symm
      _ ≤ n := (mono (by decide : 90 ≤ 100)).trans hn
    omega

end EG184Work.Pure184
