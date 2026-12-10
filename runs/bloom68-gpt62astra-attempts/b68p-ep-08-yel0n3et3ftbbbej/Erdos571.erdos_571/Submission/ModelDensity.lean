import Submission.ModelDensityField

/-!
# From dense binary-field models to all large orders

The model on two tagged copies of `𝔽_q^b` has `2*q^b` vertices. These orders
have bounded gaps on a multiplicative scale. We compare **downwards** from a
larger model order using monotonicity of the normalized extremal number; this
does not require that adding isolated vertices preserves forbidden-graph freeness.
-/

noncomputable section
open Filter SimpleGraph

namespace Erdos571
namespace ModelDensity

/-- Choose a field order `2^j > D` whose graph order is between `n` and a fixed
multiple of `n`. The logarithm is taken to the base `2^b`. -/
private theorem tower_cover (b D : ℕ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, j ≠ 0 ∧ D < 2^j ∧ 2 ≤ n ∧
      n ≤ 2*(2^j)^b ∧ 2*(2^j)^b ≤ (2*2^b)*n := by
  filter_upwards [eventually_ge_atTop (2*D^b + 2)] with n hn
  let B := 2^b
  let j := (Nat.log B n).succ
  have hB : 1 < B := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hb.ne'
  have hpow : (2^j)^b = B^j := by simp only [B, ← pow_mul, Nat.mul_comm j b]
  have hlo : n ≤ B^j := (Nat.lt_pow_succ_log_self hB n).le
  have hhi : B^j ≤ B*n := by
    rw [show j = (Nat.log B n).succ from rfl, pow_succ, Nat.mul_comm _ B]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hnm : n ≤ 2*(2^j)^b := by rw [hpow]; omega
  have hD : D < 2^j := by
    by_contra! h
    have := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h b)
    omega
  refine ⟨j, Nat.succ_ne_zero _, hD, by omega, hnm, ?_⟩
  rw [hpow, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hhi

/-- Removing vertices from an extremal graph at order `m` loses only a constant
fraction of its edges if `2 ≤ n ≤ m ≤ C*n`. -/
private theorem compare_orders {W : Type*} (H : SimpleGraph W) {n m : ℕ} {C : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ m) (hmC : (m : ℝ) ≤ C*n) :
    (extremalNumber m H : ℝ) ≤ (2*C^2) * extremalNumber n H := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcn : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hcm : 0 < (m.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (hn.trans hnm)
  have hchoose : (m.choose 2 : ℝ) ≤ (2*C^2) * (n.choose 2 : ℝ) := calc
    _ = m * ((m : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ m
    _ ≤ (m : ℝ)^2 / 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) m]
    _ ≤ (C*n)^2 / 2 := by gcongr
    _ = C^2 * ((n : ℝ)^2 / 2) := by ring
    _ ≤ C^2 * (2 * (n.choose 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
      rw [Nat.cast_choose_two]
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hn')]
    _ = _ := by ring
  have hr := antitoneOn_extremalNumber_div_choose_two H hn (hn.trans hnm) hnm
  apply le_of_mul_le_mul_right _ hcn
  calc
    _ ≤ (extremalNumber n H : ℝ) * (m.choose 2 : ℝ) := (div_le_div_iff₀ hcm hcn).mp hr
    _ ≤ (extremalNumber n H : ℝ) * ((2*C^2) * (n.choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hchoose (by positivity)
    _ = _ := by ring

end ModelDensity

open ModelDensity in
/-- A coefficient-only nonzero polynomial certificate of `H`-freeness in the
algebraic model implies the extremal lower bound for every sufficiently large
vertex count. No assumption about isolated vertices of `H` is needed. -/
theorem model_lower {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hab : a ≤ b)
    {W : Type*} (H : SimpleGraph W) (h : MvPolynomial (Fin (Model.Ncoeff a b d)) (ZMod 2))
    (hh : h ≠ 0)
    (hfree : ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (c : Fin (Model.Ncoeff a b d) → K),
      MvPolynomial.aeval c h ≠ 0 → H.Free (Model.graph c)) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ᶠ n : ℕ in atTop,
      c0 * (n : ℝ) ^ (2 - (a : ℝ)/b) ≤ (extremalNumber n H : ℝ) := by
  let r : ℝ := 2 - (a : ℝ)/b
  let C : ℝ := ((2 * 2^b : ℕ) : ℝ)
  let A := (2 : ℝ)^r * 2 * (2*C^2)
  have hA : 0 < A := by dsimp [A, C]; positivity
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans_le hab
  have hr : 0 ≤ r := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hb').mpr
    linarith only [show (a : ℝ) ≤ b by exact_mod_cast hab, hb']
  have hbr : (b : ℝ)*r = ((2*b-a : ℕ) : ℝ) := by
    simp only [r, Nat.cast_sub (by omega : a ≤ 2*b), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hb'.ne']
  refine ⟨A⁻¹, inv_pos.mpr hA, ?_⟩
  filter_upwards [tower_cover b (h.totalDegree + 4) hb] with n ⟨j, hj, hs, hn, hnm, hmC⟩
  let q := 2^j
  let m := 2*q^b
  have htower : (q : ℝ)^(2*b-a) / 2 ≤ (extremalNumber m H : ℝ) :=
    tower_lower H hb hd hab hh hfree hj hs
  have hcmp : (extremalNumber m H : ℝ) ≤ (2*C^2) * extremalNumber n H := by
    apply compare_orders H hn hnm
    dsimp only [C]
    exact_mod_cast (show m ≤ (2*2^b)*n from hmC)
  have hnR : (n : ℝ) ≤ 2*(q : ℝ)^b := by exact_mod_cast (show n ≤ 2*q^b from hnm)
  have hpow : ((q : ℝ)^b)^r = (q : ℝ)^(2*b-a) := by
    rw [← Real.rpow_natCast_mul (by positivity), hbr, Real.rpow_natCast]
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ hA).mpr
  calc
    (n : ℝ)^r ≤ (2*(q : ℝ)^b)^r := Real.rpow_le_rpow (by positivity) hnR hr
    _ = (2 : ℝ)^r * (q : ℝ)^(2*b-a) := by rw [Real.mul_rpow (by norm_num) (by positivity), hpow]
    _ ≤ (2 : ℝ)^r * (2 * (extremalNumber m H : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [htower]) (by positivity)
    _ ≤ (2 : ℝ)^r * (2 * ((2*C^2) * extremalNumber n H)) := by gcongr
    _ = (extremalNumber n H : ℝ) * A := by dsimp only [A]; ring

end Erdos571
