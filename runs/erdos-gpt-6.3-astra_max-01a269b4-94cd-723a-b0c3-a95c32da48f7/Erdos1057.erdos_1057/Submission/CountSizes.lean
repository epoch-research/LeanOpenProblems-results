import Mathlib

namespace Erdos1057

/-- Size bounds uniform in `k`: only its lower and upper power bounds matter. -/
theorem count_sizes_bounds {a n u N k L V d : ℕ} {e : ℝ} (hn : 128 ≤ n)
    (hu : 10*(a+16)*(a+3) ≤ u) (hd : d ≤ 3*a+22) (hN : n^(u-4) ≤ N)
    (hklo : n^(3*a+20) ≤ k) (hkhi : k ≤ n^(d+1))
    (hV : V = n^(n^(a+5))) (hL : L ≤ V) (he : e = 1 / (n:ℝ)^(a+4)) :
    2 ≤ k ∧
    64 * (k:ℝ) ≤ (e^2/2) * N ∧
    (2:ℝ)*(L*V)*Real.exp (-((e^2/2)*k)/4) ≤ 1 ∧
    n^((u-(d+9))*k) * (2*(L*V)) ≤ N.choose k ∧
    ∀ b : ℕ, V*(n^b)^k ≤ n^((b+1)*k) := by
  have hn₀ : 0 < n := by omega
  have hn₂ : 2 ≤ n := by omega
  have hu' : 10 * (a + 16) ≤ u :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < a + 3)).trans hu
  have h2V : 2 ≤ V := by
    rw [hV]
    exact hn₂.trans (Nat.le_self_pow (by positivity) _)
  have hLV : 2 * (L * V) ≤ V ^ 3 := by
    rw [pow_succ' V 2, sq]
    exact Nat.mul_le_mul h2V (Nat.mul_le_mul_right _ hL)
  have hVk : V ≤ n ^ k := by
    rw [hV]
    apply Nat.pow_le_pow_right hn₀
    exact (Nat.pow_le_pow_right hn₀ (by omega : a + 5 ≤ 3*a+20)).trans hklo
  -- Clearing this denominator reduces both real estimates to natural-number bounds.
  have hscale (x : ℕ) : e ^ 2 / 2 * x = (x : ℝ) / ((n : ℝ) ^ ((a + 4) * 2) * 2) := by
    rw [he, div_pow, one_pow, ← pow_mul, div_div, div_mul_eq_mul_div, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hn₂.trans ((Nat.le_self_pow (by omega : 3*a+20 ≠ 0) n).trans hklo)
  · rw [hscale, le_div_iff₀ (by positivity)]
    norm_cast
    calc
      _ = k * n ^ ((a + 4) * 2) * 128 := by ring
      _ ≤ n ^ (d + 1) * n ^ ((a + 4) * 2) * n :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hkhi) hn
      _ ≤ n ^ (u - 4) := by
        rw [← pow_add, ← pow_succ]
        exact Nat.pow_le_pow_right hn₀ (by omega)
      _ ≤ N := hN
  · -- Bound V³ using n ≤ exp n, then compare the exponents.
    rw [neg_div, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    calc
      _ ≤ (V : ℝ) ^ 3 := by exact_mod_cast hLV
      _ = (n : ℝ) ^ (n ^ (a + 5) * 3) := by rw [hV, Nat.cast_pow, ← pow_mul]
      _ ≤ Real.exp n ^ (n ^ (a + 5) * 3) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
      _ ≤ Real.exp ((e ^ 2 / 2 * k) / 4) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, hscale, div_div, le_div_iff₀ (by positivity)]
        norm_cast
        calc
          _ = n ^ (a + 5) * n * n ^ ((a + 4) * 2) * 24 := by ring
          _ ≤ n ^ (a + 5) * n * n ^ ((a + 4) * 2) * n := Nat.mul_le_mul_left _ (by omega)
          _ ≤ n ^ (3*a+20) := by
            rw [← pow_succ, ← pow_add, ← pow_succ]
            exact Nat.pow_le_pow_right hn₀ (by omega)
          _ ≤ k := hklo
  · -- Each of the k factors of the descending factorial is at least n^(u-5).
    have hgap : n ^ (u - 5) ≤ N + 1 - k := by
      apply Nat.le_sub_of_add_le
      have hk' : k ≤ n ^ (u - 5) := hkhi.trans (Nat.pow_le_pow_right hn₀ (by omega))
      calc
        _ ≤ n ^ (u - 5) + n ^ (u - 5) := Nat.add_le_add_left hk' _
        _ = n ^ (u - 5) * 2 := (mul_two _).symm
        _ ≤ n ^ (u - 5) * n := Nat.mul_le_mul_left _ hn₂
        _ = n ^ (u - 4) := by rw [← pow_succ, show u - 5 + 1 = u - 4 by omega]
        _ ≤ N + 1 := hN.trans (Nat.le_succ _)
    have hLVk : 2 * (L * V) ≤ (n ^ 3) ^ k := by
      rw [pow_right_comm]
      exact hLV.trans (Nat.pow_le_pow_left hVk 3)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
    rw [← Nat.descFactorial_eq_factorial_mul_choose, pow_mul n (u - (d + 9)) k]
    calc
      _ ≤ (n ^ (d + 1)) ^ k * ((n ^ (u - (d + 9))) ^ k * (n ^ 3) ^ k) :=
        Nat.mul_le_mul (k.factorial_le_pow.trans (Nat.pow_le_pow_left hkhi k))
          (Nat.mul_le_mul_left _ hLVk)
      _ ≤ (n ^ (u - 5)) ^ k := by
        rw [← mul_pow, ← mul_pow, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_right hn₀ (by omega)) k
      _ ≤ (N + 1 - k) ^ k := Nat.pow_le_pow_left hgap k
      _ ≤ N.descFactorial k := N.pow_sub_le_descFactorial k
  · intro b
    rw [pow_mul n (b + 1) k, pow_succ' n b, mul_pow]
    exact Nat.mul_le_mul_right _ hVk

theorem count_sizes {a n u t N k L V d : ℕ} {e : ℝ} (hn : 128 ≤ n) (ht : 1 ≤ t) (ht' : t ≤ n)
    (hu : 10*(a+16)*(a+3) ≤ u) (hd : d = 3*a+20) (hN : n^(u-4) ≤ N) (hk : k = t*n^d)
    (hV : V = n^(n^(a+5))) (hL : L ≤ V) (he : e = 1 / (n:ℝ)^(a+4)) :
    2 ≤ k ∧
    64 * (k:ℝ) ≤ (e^2/2) * N ∧
    (2:ℝ)*(L*V)*Real.exp (-((e^2/2)*k)/4) ≤ 1 ∧
    n^((u-(d+10))*k) * (2*(L*V)) ≤ N.choose k ∧
    V*(n^u)^k ≤ n^((u+1)*k) := by
  have hklo : n ^ (3*a+20) ≤ k := by rw [hk, hd]; exact Nat.le_mul_of_pos_left _ ht
  have hkhi : k ≤ n ^ (d + 1) := by rw [hk, pow_succ']; exact Nat.mul_le_mul_right _ ht'
  obtain ⟨hk₂, hscale, hexp, hchoose, hpow⟩ :=
    count_sizes_bounds hn hu (by omega : d ≤ 3*a+22) hN hklo hkhi hV hL he
  refine ⟨hk₂, hscale, hexp, ?_, hpow u⟩
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < n)
    (Nat.mul_le_mul_right k (by omega)))).trans hchoose

-- Losing one unit of the coefficient pays for rounding `m / w` down.
private lemma window_div_bound {x m w : ℕ} (hw : 1 ≤ w) (hx : x*w ≤ m) :
    (x-1)*m ≤ x*w*(m/w) := by
  have h := Nat.mul_le_mul_left x (Nat.lt_mul_div_self_add (x := m) hw).le
  rw [mul_add, ← mul_assoc] at h
  rw [Nat.sub_mul, one_mul]
  omega

theorem window_count_sizes {a n u w t N k L V d : ℕ} {e : ℝ}
    (hn : 128 ≤ n) (ht : 1 ≤ t) (ht' : t ≤ n) (hu : 10*(a+16)*(a+3) ≤ u)
    (hun : 3*u ≤ n) (hw : 1 ≤ w) (hw' : w ≤ 3*n) (hd : d ≤ 3*a+22)
    (hwd : n^(3*a+20)*w ≤ n^d)
    (hN : n^((u-4)*w) ≤ N) (hk : k = t*(n^d / w))
    (hV : V = n^(n^(a+5))) (hL : L ≤ V) (he : e = 1 / (n:ℝ)^(a+4)) :
    2 ≤ k ∧
    64 * (k:ℝ) ≤ (e^2/2) * N ∧
    (2:ℝ)*(L*V)*Real.exp (-((e^2/2)*k)/4) ≤ 1 ∧
    n^((u-(d+10))*(t*n^d)) * (2*(L*V)) ≤ N.choose k ∧
    V*(n^(u*w))^k ≤ n^((u+1)*(t*n^d)) := by
  have hn₀ : 0 < n := by omega
  have hklo : n ^ (3*a+20) ≤ k := by
    rw [hk]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ ht)
    exact (Nat.le_div_iff_mul_le hw).2 hwd
  have hdl : 3*a+20 ≤ d := (Nat.pow_le_pow_iff_right (by omega : 1 < n)).mp
    ((Nat.le_mul_of_pos_right _ hw).trans hwd)
  have hkhi : k ≤ n ^ (d+1) := by
    rw [hk, pow_succ' n d]
    exact Nat.mul_le_mul ht' (Nat.div_le_self _ _)
  let U := (u-4)*w + 4
  have hU : 10*(a+16)*(a+3) ≤ U := by
    have := Nat.le_mul_of_pos_right (u-4) hw
    unfold U
    omega
  have hN' : n^(U-4) ≤ N := by simpa [U] using hN
  obtain ⟨hk₂, hscale, hexp, hchoose, hpow⟩ :=
    count_sizes_bounds hn hU hd hN' hklo hkhi hV hL he
  refine ⟨hk₂, hscale, hexp, ?_, ?_⟩
  · refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn₀ ?_)) hchoose
    -- The fixed cost d+9 is charged only once, not once per window.
    have hU' : (u-(d+9))*w ≤ U-(d+9) := by
      rw [show u-(d+9) = u-4-(d+5) by omega, Nat.sub_mul]
      have := Nat.le_mul_of_pos_right (d+5) hw
      unfold U
      omega
    have hcost : (u-(d+9))*w ≤ n^d := calc
      _ ≤ u * (3*n) := Nat.mul_le_mul (Nat.sub_le _ _) hw'
      _ = (3*u)*n := by rw [← mul_assoc, mul_comm u]
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hun
      _ ≤ n^d := Nat.pow_le_pow_right hn₀ (by omega)
    calc
      _ = t * ((u-(d+9)-1)*n^d) := by rw [Nat.sub_sub, mul_left_comm]
      _ ≤ t * ((u-(d+9))*w*(n^d/w)) := Nat.mul_le_mul_left _ (window_div_bound hw hcost)
      _ = (u-(d+9))*w*k := by rw [hk, mul_left_comm t]
      _ ≤ _ := Nat.mul_le_mul_right k hU'
  · refine (hpow (u*w)).trans (Nat.pow_le_pow_right hn₀ ?_)
    calc
      (u*w+1)*k ≤ ((u+1)*w)*k := Nat.mul_le_mul_right _ (by rw [add_mul, one_mul]; omega)
      _ = (u+1) * (t * (w*(n^d/w))) := by rw [hk, mul_assoc, mul_left_comm w t]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))

end Erdos1057
