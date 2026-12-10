import FormalConjecturesUtil

/-! Numerical parameters for the quantized-cell construction. -/
open Filter
namespace Erdos138.QParam

def k (u:ℕ):ℕ := u^8
def B (u:ℕ):ℕ := 2^(u^4)
def m (C u:ℕ):ℕ := C*u^4
def nBound (C u:ℕ):ℕ := 2^(C*k u)
def rBound (C u:ℕ):ℕ := m C u * B u ^ 2+1
def tBound (C u:ℕ):ℕ := k u ^ (20*m C u)
def J (u:ℕ):ℕ := u^3
def L (u:ℕ):ℕ := u^5
def Q (u:ℕ):ℕ := 2^(u^2)
def H (C:ℕ):ℕ := 2^(100000*(C+1))
def E (C:ℕ):ℕ := 2^(100000*(C+1)*H C)

lemma eventually_linear_pow (M :ℕ) : ∀ᶠ j:ℕ in atTop, M*(j+1) ≤ 2^j := by
  have h₁ : Tendsto (fun j:ℕ ↦ (j:ℝ)*(1/2:ℝ)^j + (1/2:ℝ)^j) atTop (nhds 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))
  have hh := (h₁.const_mul (M:ℝ)).eventually_lt_const (by simp : (M:ℝ)*0<1)
  filter_upwards [hh] with j hj
  change (M:ℝ)*(_ + _) < 1 at hj
  rw [one_div, inv_pow, ← add_one_mul, ← mul_assoc, mul_inv_lt_iff₀ (by positivity : (0:ℝ)<2^j),one_mul] at hj
  exact_mod_cast hj.le

lemma eventually_param_large (A :ℕ) : ∀ᶠ j:ℕ in atTop, A ≤ 2^j := by
  filter_upwards [eventually_ge_atTop A] with j hj using hj.trans <| Nat.le_of_lt j.lt_two_pow_self

lemma pow2_template_exponent {C j:ℕ} : tBound C (2^j)=2^(160*C*j*(2^j)^4) := by
  simp only [tBound,k,m,←pow_mul]
  congr 1
  ring

lemma rb_small {C u:ℕ} (hC : C≤u) (hu:10≤u) : rBound C u ≤ 2^(4*u^4) := by
  have h1 : C*u^4+1 ≤ u^5+1 := by rw [pow_succ u 4, mul_comm (u^4) u]; gcongr
  have h2 : u^5+1 ≤ 2^(2*u^4) := by
    have hs : u^5 ≤ (2^u)^5 := Nat.pow_le_pow_left (Nat.le_of_lt u.lt_two_pow_self) _
    rw [← pow_mul] at hs
    have hu4 : u ≤ u^4 := by exact Nat.le_self_pow (by decide) _
    have h5 : u*5+1 ≤ 2*u^4 := by nlinarith [Nat.le_self_pow (a:=u) (n:=3) (by decide)]
    calc u^5+1 ≤ 2^(u*5)+2^(u*5) := Nat.add_le_add hs (Nat.one_le_pow _ _ (by decide))
         _ = 2^(u*5+1) := by rw [pow_succ]; omega
         _ ≤ _ := Nat.pow_le_pow_right (by decide) h5
  have h3 : (C*u^4+1)*2^(2*u^4) ≤ 2^(2*u^4)*2^(2*u^4) := Nat.mul_le_mul_right _ (h1.trans h2)
  calc rBound C u ≤ (C*u^4+1)*2^(2*u^4) := by
         change C*u^4*(2^(u^4))^2+1 ≤ _
         rw [mul_comm 2 (u^4),pow_mul,add_mul,one_mul]
         exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by positivity)) _
       _ ≤ _ := h3
       _ = _ := by rw [←pow_add]; congr 1; omega
end Erdos138.QParam
