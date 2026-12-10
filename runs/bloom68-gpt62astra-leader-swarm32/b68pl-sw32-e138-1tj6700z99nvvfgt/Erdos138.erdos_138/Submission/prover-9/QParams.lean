import Submission.QNumBasic

/-! Convergence and size budgets for the three-layer finite coloring. -/
open Filter
namespace Erdos138.QParam

/-- Uniformly balance all short rich templates by one fair baseline. -/
lemma entropy_budget (C : ℕ) : ∀ᶠ j : ℕ in atTop, let u := 2^j
    2 * (tBound C u : ℝ) < Real.exp ((k u : ℝ) / (50 * (J u : ℝ))) := by
  filter_upwards [eventually_linear_pow (10000*(C+1)), eventually_param_large 2] with j hj hj2
  let u : ℕ := 2^j
  change 10000*(C+1)*(j+1) ≤ u at hj
  change 2 ≤ u at hj2
  change 2 * (tBound C (2^j) : ℝ) < _
  rw [pow2_template_exponent]
  push_cast
  change 2 * (2:ℝ)^(160*C*j*u^4) < Real.exp ((k u : ℝ) / (50 * (J u : ℝ)))
  have h₁ : 50*(160*C*j+1) < u := by nlinarith
  have h₂ : 50*(160*C*j*u^4+1) < u^5 := by
    rw [pow_succ u 4, mul_comm (u^4) u]
    calc 50*(160*C*j*u^4+1) ≤ (50*(160*C*j+1))*u^4 := by nlinarith [show 0<u^4 by positivity]
         _ < _ := Nat.mul_lt_mul_of_pos_right h₁ (by positivity)
  have huR : (0:ℝ) < u := by exact_mod_cast (show 0<u by omega)
  calc 2 * (2:ℝ)^(160*C*j*u^4) ≤ Real.exp 1 * (Real.exp 1)^(160*C*j*u^4) := by
         gcongr <;> linarith [Real.exp_one_gt_d9]
       _ = Real.exp ((160*C*j*u^4 + 1:ℕ):ℝ) := by rw [mul_comm, ←pow_succ, ←Real.exp_nat_mul, mul_one]
       _ < _ := by
         apply Real.exp_lt_exp.mpr
         have h₂R : (50:ℝ) * (((160*C*j*u^4 + 1:ℕ):ℝ)) < u^5 := by exact_mod_cast h₂
         change _ < ((u^8:ℕ):ℝ) / (50 * ((u^3:ℕ):ℝ))
         have heq : ((u^8:ℕ):ℝ) / (50 * ((u^3:ℕ):ℝ)) = u^5 / 50 := by
           push_cast; field_simp
         rw [heq]
         linarith

lemma local_modular_budget (C : ℕ) : ∀ᶠ j : ℕ in atTop, let u : ℕ := 2^j
    4*(k u+1)*(Q u^3)^3 ≤ 2^(16*u^2) ∧ 8*H C*(16*u^2) ≤ J u := by
  filter_upwards [eventually_param_large (128*H C+20)] with j hj
  let u : ℕ := 2^j
  change 128*H C+20 ≤ u at hj
  have hu : 20 ≤ u := by omega
  constructor
  · have hx : 4*(u^8+1) ≤ 2^(7*u^2) := by
      have ha : 4*(u^8+1) ≤ 2^(3+u*8) := by
        have hu8 : u^8 ≤ (2^u)^8 := Nat.pow_le_pow_left u.lt_two_pow_self.le 8
        rw [← pow_mul 2 u] at hu8
        rw [pow_add]; norm_num; nlinarith [Nat.one_le_two_pow (n:=u*8)]
      exact ha.trans (Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right u hu]))
    have hq : (Q u^3)^3 = 2^(9*u^2) := by simp only [Q,←pow_mul]; congr 1; ring
    change 4*(u^8+1)*(Q u ^ 3)^3 ≤ 2^(16*u^2)
    rw [hq]; calc _ ≤ 2^(7*u^2)*2^(9*u^2) := Nat.mul_le_mul_right _ hx
              _ = 2^(16*u^2) := by rw [←pow_add]; congr 1; ring
  · change 8*H C*(16*u^2) ≤ u^3
    calc _ = (128*H C)*u^2 := by ring
         _ ≤ u*u^2 := Nat.mul_le_mul_right _ (by omega)
         _ = _ := by ring

private lemma binomial_gain_step (b n : ℕ) : (b+n)*b^n ≤ b*(b+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc _ ≤ ((b+n)*b^n)*(b+1) := by rw [pow_succ]; nlinarith [Nat.zero_le (n*b^n)]
         _ ≤ _ := by rw [pow_succ (b+1), ←mul_assoc]; exact Nat.mul_le_mul_right _ ih

private lemma binomial_gain (w l s:ℕ) (hw:2 ≤ w) (hsl:s*w≤l) : 2^s*(w-1)^l ≤ w^l := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w≠0 by omega)
  have hb : 0 < b := by omega
  change 2^s*b^l ≤ (b+1)^l
  have h1 : 2*b^b ≤ (b+1)^b := by
    apply Nat.le_of_mul_le_mul_left (c:=b) _ hb
    calc b*(2*b^b) = (b+b)*b^b := by ring
         _ ≤ _ := binomial_gain_step ..
  have h2 : 2 * b^(b+1) ≤ (b+1)^(b+1) := by
    rw [pow_succ b, pow_succ (b+1), ←mul_assoc]
    exact Nat.mul_le_mul h1 (by omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hsl
  rw [hr, pow_add, pow_add, ←mul_assoc]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_left (by omega) _)
  simpa only [mul_pow, ←pow_mul, Nat.mul_comm (b+1) s] using Nat.pow_le_pow_left h2 s

/-- Uniform density lower bound for each conditional strictly local final row. -/
lemma local_integer_budget (C : ℕ) : ∀ᶠ j : ℕ in atTop, let u := 2^j
    4*rBound C u^3*(E C-1)^(L u / 2) ≤ E C^(L u/2) := by
  filter_upwards [eventually_param_large (C+100*E C+10)] with j hj
  let u : ℕ := 2^j
  change C+100*E C+10 ≤ u at hj
  change 4*rBound C u^3*(E C-1)^(L u/2) ≤ _
  have hu : 10 ≤ u := by omega
  have h1 : 4*rBound C u^3 ≤ 2^(2 + 12*u^4) := by
    calc _ ≤ 4*(2^(4*u^4))^3 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (rb_small (by omega) hu) 3)
         _ = 2^(2+12*u^4) := by rw [←pow_mul,pow_add]; congr 1; congr 1; ring
  apply (Nat.mul_le_mul_right _ h1).trans
  apply binomial_gain
  · unfold E H
    exact Nat.pow_le_pow_right (n:=2) (by decide) (i:=1) (show 0 < _ from Nat.mul_pos (by positivity) (Nat.two_pow_pos _))
  · apply (Nat.le_div_iff_mul_le (by decide : 0<2)).2
    change (2+12*u^4)*E C*2 ≤ u^5
    have hm : 28*E C ≤ u := by omega
    calc _ ≤ (28*E C)*u^4 := by nlinarith [Nat.mul_le_mul_right (E C) (Nat.one_le_pow 4 u (by omega))]
         _ ≤ u*u^4 := Nat.mul_le_mul_right _ hm
         _ = _ := by ring

private lemma mul_lt_div_margin (a b z n:ℕ) (hb:0<b) (hn:b≤n) (hz:2*a*b<z) : a*n < z*(n/b) := by
  have ht := Nat.div_pos hn hb
  have hmod := Nat.mod_lt n hb
  have he := Nat.mod_add_div n b
  have hbm : b ≤ b*(n/b) := Nat.le_mul_of_pos_right b ht
  have hx : n ≤ 2*b*(n/b) := by nlinarith
  calc a*n ≤ (2*a*b)*(n/b) := by simpa only [mul_assoc, Nat.mul_comm 2 a] using Nat.mul_le_mul_left a hx
       _ < _ := Nat.mul_lt_mul_of_pos_right hz ht

lemma sparse_budgets (C : ℕ) : ∀ᶠ j : ℕ in atTop, let u := 2^j
    nBound C u ^ 2 * 4^(k u) < H C^(k u/50) ∧
    nBound C u ^ 2 * 4^(k u) < E C^(k u/(400*H C)) := by
  filter_upwards [eventually_param_large (1000*(H C+1))] with j hj
  let u : ℕ := 2^j
  change 1000*(H C+1) ≤ u at hj
  have hk : u ≤ k u := Nat.le_self_pow (by decide) u
  have hb : 400*H C ≤ k u := by omega
  have h1 : 50 ≤ k u := by omega
  have hhpos : 0 < H C := by dsimp [H]; positivity
  have heq : nBound C u ^ 2 * 4^(k u) = 2^((2*C+2)*(k u)) := by
    change (2^(C*k u))^2*(2^2)^(k u) = _
    rw [←pow_mul,←pow_mul,←pow_add]; congr 1; ring
  change (nBound C u ^ 2 * 4^(k u) < _ ∧ _)
  rw [heq]
  constructor
  · unfold H; rw [←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (mul_lt_div_margin _ _ _ _ (by decide : 0<50) h1 (by omega))
  · unfold E; rw [←pow_mul]
    have hbase (v:ℕ) (hv:0<v) : 2*(2*C+2)*(400*v) < 100000*(C+1)*v := by
      calc _ = 1600*(C+1)*v := by ring
           _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by decide : (1600:ℕ)<100000) (Nat.succ_pos _)) hv
    exact Nat.pow_lt_pow_right (by decide) (mul_lt_div_margin _ _ _ _ (Nat.mul_pos (by decide) hhpos) hb (hbase _ hhpos))
end Erdos138.QParam
