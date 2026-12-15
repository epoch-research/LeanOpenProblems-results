import Submission.InvData

/-! Size bounds for the inverse estimate. -/
noncomputable section
namespace Moat.Inv
open Finset
open scoped BigOperators Pointwise
variable {K j h b d r : ℕ} {z : Path} {S : Finset ℕ}

/-- The saving per prime absorbs the rounding and the prefix losses. -/
private theorem count_exp {j k d m l : ℤ} (hj : 100 ≤ j) (hd : 1 ≤ d) (hdj : d ≤ j)
    (hm : 1 ≤ m) (hjk : j*k ≤ 2*l+11*j) (hk : 100*j*m ≤ k) :
    j+1+(2*j+(j+5000000000*d+2-50000000000*d)*k) ≤ (l-(j+2)*m-d)*2 := by
  have hjm : j ≤ j*m := le_mul_of_one_le_right (by omega) hm
  have hmj : m ≤ j*m := le_mul_of_one_le_left (by omega) (by omega)
  have hdk : k ≤ d*k := le_mul_of_one_le_left (by linarith) hd
  linarith

/-- k primes more than suffice to identify a value of W without removing too many bits. -/
theorem parameters (p : Params K j h b d) (hr : r = b+5000*d)
    (hS : E ((↑(2^r:ℕ):ℤ) - ((j:ℤ)+2)*↑(2^(b+2000*d):ℕ) - d) ≤ (S.card:ℝ)) :
    ∃ k : ℕ, 2*(2^r)+10*j ≤ j*k ∧ (2:ℝ)*k ≤ E ((j:ℤ)-5000000000*d) ∧
      E ( (j:ℤ)+1 ) * (E (2*(j:ℤ))*E (((j:ℤ)+5000000000*d+2-50000000000*d)*k)) ≤ (S.card:ℝ)^2 := by
  have hh := p.hbig
  have hj := hh.trans p.hj
  have hj0 : 0 < j := by omega
  have hd := p.dh
  have hb := p.dlo
  have hbj := p.bj
  let k := (2*2^r+10*j)/j+1
  have hlo : 2*2^r+10*j ≤ j*k := (Nat.lt_mul_div_succ _ hj0).le
  have hhi : j*k ≤ 2*2^r+11*j := by
    unfold k
    rw [Nat.mul_succ]
    have := Nat.mul_div_le (2*2^r+10*j) j
    omega
  refine ⟨k, hlo, ?_, ?_⟩
  · have hkr : k ≤ 2^r := by
      refine Nat.le_of_mul_le_mul_left (hhi.trans ?_) hj0
      have hle : j ≤ 2^r := p.jle.trans (Nat.pow_le_pow_right (by decide) (by omega))
      have := Nat.mul_le_mul_right (2^r) hj
      omega
    have hk : (k:ℝ) ≤ E r := by rw [← E_natCast]; exact Nat.cast_le.mpr hkr
    refine (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [E_two_mul, E_le]; omega
  · have hk : 100*j*2^(b+2000*d) ≤ k := by
      apply Nat.le_of_mul_le_mul_left _ hj0
      calc
        _ ≤ 2^h*(2^7*2^h*2^(b+2000*d)) := Nat.mul_le_mul p.jle
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) p.jle))
        _ ≤ 2^r := by
          rw [← pow_add, ← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ j*k := by omega
    refine le_trans ?_ (pow_le_pow_left₀ (E_nonneg _) hS 2)
    rw [E_mul, E_mul, E_pow, E_le, Nat.cast_ofNat]
    refine count_exp (by omega) (by omega) (by omega) ?_ ?_ ?_
    · have : 1 ≤ 2^(b+2000*d) := Nat.one_le_two_pow
      omega
    · exact_mod_cast hhi
    · exact_mod_cast hk

theorem lin_norm (p : Params K j h b d) (w : Walk K (2^(2^r)) z)
    {m : ℕ} (hm : m ≤ 2^(j+1)) {a c : ℕ × ℕ}
    (ha : a ∈ times (2^r) ×ˢ times (2^r)) (hc : c ∈ times (2^r) ×ˢ times (2^r)) :
    nn (z a.1 + m • z a.2 - (z c.1 + m • z c.2)) < 2^(2*2^r+10*j) := by
  obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
  obtain ⟨hc₁, hc₂⟩ := mem_product.mp hc
  have h₁ := w.diam (times_mem.mp ha₁) (times_mem.mp hc₁)
  have h₂ := w.diam (times_mem.mp ha₂) (times_mem.mp hc₂)
  have hm' : 1+m ≤ 2^(j+2) := by
    rw [pow_succ 2 (j+1)]
    have : 1 ≤ 2^(j+1) := Nat.one_le_two_pow
    omega
  have hr : K*2^(2^r) + m*(K*2^(2^r)) ≤ 2^(j+2+(h+2^r)) := by
    rw [← one_add_mul, pow_add, pow_add 2 h]
    exact Nat.mul_le_mul hm' (Nat.mul_le_mul_right _ p.Kle)
  rw [add_sub_add_comm, ← smul_sub]
  refine ((h₁.add (h₂.smul m)).mono hr).nn.trans_lt ?_
  rw [← pow_mul, ← pow_succ']
  have := p.hbig
  have := p.hj
  exact pow_lt_pow_right₀ (by decide) (by omega)

end Moat.Inv
