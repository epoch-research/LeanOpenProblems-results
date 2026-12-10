import Submission.TorusParams

/-!
# Numerical budgets for the two random tables

All parameters other than the word length `k` are fixed.  The sparse bias is
chosen first, then the dimension and coarse radix scale, and *only then* the
(free) polynomial catalog exponents.  The sparse bounds allow the exponent to
be rounded **down**, so neither divisibility nor a lower bound on `b` is needed.
-/

namespace Torus138

open Filter Topology

/-- Sparse Bernoulli bias with a free dyadic magnitude. -/
noncomputable def rateP (j : ℕ) : ℝ := ((2 : ℝ) ^ j)⁻¹

theorem rateP_pos (j : ℕ) : 0 < rateP j := by unfold rateP; positivity

theorem rateP_le_half {j : ℕ} (hj : 0 < j) : rateP j ≤ 1/2 := by
  rw [rateP, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hj)

theorem log_rateP (j : ℕ) : Real.log (rateP j) = -((j : ℝ) * Real.log 2) := by
  rw [rateP, Real.log_inv, Real.log_pow]

/-- The strict no-wrap gap used by the deterministic geometry, with *natural*
constants, products, and inequalities as in `track_geometry`. -/
theorem eventually_four_mul_mul_paramq_lt_paramQ {K D : ℕ} (hK : 0 < K) (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, 4 * k * paramq k < paramQ K D k := by
  filter_upwards [(tendsto_mul_paramq_div_paramQ hK hD).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/4)] with k hk
  have h := (div_lt_iff₀ (Nat.cast_pos.mpr (paramQ_pos K D k))).mp hk
  have hr : 4 * (k : ℝ) * paramq k < paramQ K D k := by linarith
  exact_mod_cast hr

/-- Version of the exponential log-rate test with a **natural** quotient in the
penalty.  This allows the integer visit bounds to be used without converting
them to real powers. -/
theorem tendsto_pow_mul_pow_mul_exp_neg_natDiv_of_logRate (t s m : ℕ) {f : ℕ → ℝ} {a c : ℝ}
    (hf : ∀ᶠ k in atTop, 0 < f k) (hr : Tendsto (fun k => Real.log (f k) / k) atTop (𝓝 a))
    (hgap : (s : ℝ) * a < c / m) :
    Tendsto (fun k : ℕ => (k : ℝ)^t * (f k)^s * Real.exp (-c * ((k / m : ℕ) : ℝ)))
      atTop (𝓝 0) := by
  let g (k : ℕ) := (f k)^s * Real.exp (-c * ((k / m : ℕ) : ℝ))
  have hg : ∀ᶠ k in atTop, 0 < g k := hf.mono fun k hk => mul_pos (pow_pos hk _) (Real.exp_pos _)
  have hdiv := tendsto_nat_mul_div_ratio 1 m
  simp only [one_mul, Nat.cast_one] at hdiv
  have hlog : Tendsto (fun k : ℕ => Real.log (g k) / k) atTop (𝓝 ((s : ℝ)*a - c/m)) := by
    have h := (hr.const_mul (s : ℝ)).sub (hdiv.const_mul c)
    rw [mul_one_div] at h
    refine h.congr' ?_
    filter_upwards [hf] with k hk
    simp only [g, Real.log_mul (pow_ne_zero _ hk.ne') (Real.exp_ne_zero _),
      Real.log_pow, Real.log_exp]
    ring
  have h := tendsto_pow_mul_pow_mul_exp_neg_of_logRate t 1 hg hlog (c := 0)
    (by simpa only [Nat.cast_one, one_mul] using sub_neg.mpr hgap)
  simpa only [g, pow_one, neg_zero, zero_mul, Real.exp_zero, mul_one, mul_assoc] using h

/-- Global balanced-track failure cost.  Works even when `b = 0`; the cast and
log of a zero population are never used as a positivity witness. -/
theorem tendsto_pow_mul_paramN_sq_mul_pow_div (t b m : ℕ) {p : ℝ} (hp : 0 < p)
    (hgap : 2 * Real.log b < -Real.log p / m) :
    Tendsto (fun k : ℕ => (k : ℝ)^t * (paramN b k : ℝ)^2 * p^(k / m)) atTop (𝓝 0) := by
  rcases eq_or_ne b 0 with rfl | hb
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    simp [paramN, zero_pow hk.ne']
  have hf : ∀ᶠ k in atTop, (0 : ℝ) < paramN b k :=
    .of_forall fun k => Nat.cast_pos.mpr (pow_pos (Nat.pos_of_ne_zero hb) k)
  have h := tendsto_pow_mul_pow_mul_exp_neg_natDiv_of_logRate t 2 m hf (tendsto_log_paramN_div b)
    (c := -Real.log p) (by simpa only [Nat.cast_ofNat] using hgap)
  refine h.congr fun k => ?_
  rw [neg_neg, mul_comm (Real.log p), Real.exp_nat_mul, Real.exp_log hp]

/-- A floored natural exponent gives the *larger* sparse weight. -/
theorem rpow_div_le_pow_natDiv {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (k m : ℕ) :
    p ^ ((k : ℝ) / m) ≤ p ^ (k / m) := by
  simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge hp hp'
    (Nat.cast_div_le : ((k / m : ℕ) : ℝ) ≤ (k : ℝ) / m)

/-- Global sparse cost with an unrounded **real** exponent. -/
theorem tendsto_pow_mul_paramN_sq_mul_rpow_div (t b m : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hgap : 2 * Real.log b < -Real.log p / m) :
    Tendsto (fun k : ℕ => (k : ℝ)^t * (paramN b k : ℝ)^2 * p^((k : ℝ) / m))
      atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun k => by positivity) _
    (tendsto_pow_mul_paramN_sq_mul_pow_div t b m hp hgap)
  exact .of_forall fun k => mul_le_mul_of_nonneg_left (rpow_div_le_pow_natDiv hp hp' k m)
    (by positivity)

/-- The four independent inequalities needed before the final length is chosen.
`m, n` are sparse-exponent divisors (normally `8, 2`), and `s` is the power of
the radix in the flat catalog (normally `6`). -/
structure TorusRateGaps (b K D m n s : ℕ) (p cA cL : ℝ) : Prop where
  K_pos : 0 < K
  D_pos : 0 < D
  p_pos : 0 < p
  p_le_half : p ≤ 1/2
  any_gap : Real.log 2 / K < cA
  repeat_pos : 0 < cL
  global_gap : 2 * Real.log b < -Real.log p / m
  flat_gap : (s : ℝ) * ((paramG b : ℝ) * Real.log 2 / D) < p / n

/-- Select `D` and `K` after *any* fixed sparse bias with a global rate gap. -/
theorem eventually_torusRateGaps_of_bias (b m n s : ℕ) (hn : 0 < n)
    {p cA cL : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hglobal : 2 * Real.log b < -Real.log p / m)
    (hA : 0 < cA) (hL : 0 < cL) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ K : ℕ in atTop, TorusRateGaps b K D m n s p cA cL := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat ((s : ℝ) * ((paramG b : ℝ) * Real.log 2))).eventually_lt_const
      (div_pos hp (Nat.cast_pos.mpr hn))] with D hD hDg
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).eventually_lt_const hA] with K hK hKg
  exact ⟨hK, hD, hp, hp', hKg, hL, hglobal, by rwa [← mul_div_assoc]⟩

/-- For divisor `m`, the explicit magnitude `m*(2*b+1)` already suffices for
all bases `b`, and increasing it makes the global estimate only stronger. -/
theorem rateP_global_gap (b : ℕ) {m j : ℕ} (hm : 0 < m) (hj : m*(2*b+1) ≤ j) :
    2 * Real.log b < -Real.log (rateP j) / m := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Real.log b ≤ (b : ℝ) * Real.log 2 := by
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [← Real.log_pow]
      apply Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))
      exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hj' : (m : ℝ)*(2*b+1) ≤ j := by exact_mod_cast hj
  rw [log_rateP, neg_neg, lt_div_iff₀ hm']
  calc
    2 * Real.log b * m < ((2*(b : ℝ)+1) * Real.log 2) * m := by
      apply mul_lt_mul_of_pos_right _ hm'
      linarith
    _ = ((m : ℝ)*(2*b+1))*Real.log 2 := by ring
    _ ≤ (j : ℝ)*Real.log 2 := mul_le_mul_of_nonneg_right hj' h2.le

/-- An arbitrarily small fixed bias can be used. For *each* sufficiently large
magnitude, *every* sufficiently large fixed dimension works, and the same is
true of `K`. In particular a polynomial loss depending on `D` or `K` does not
affect either choice. -/
theorem eventually_torusRateGaps (b m n s : ℕ) (hm : 0 < m) (hn : 0 < n)
    {cA cL : ℝ} (hA : 0 < cA) (hL : 0 < cL) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
      TorusRateGaps b K D m n s (rateP j) cA cL := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop (m*(2*b+1))] with j hj hjb
  exact eventually_torusRateGaps_of_bias b m n s hn (rateP_pos j) (rateP_le_half hj)
    (rateP_global_gap b hm hjb) hA hL

/-- Two per-key local deletion budgets.  Keep the larger floor-exponential flat
weight here: it dominates both `(1-p)^(k/n)` and `exp(-p*k/n)` (also when `n`
does not divide `k`). `A,L,I,F` are completely free fixed polynomial exponents. -/
structure TorusRateBounds (b K D k m n s A L I F : ℕ) (p cA cL : ℝ) : Prop where
  mesh_lt : 4 * k * paramq k < paramQ K D k
  fair : (paramQ K D k : ℝ)^D * (k : ℝ)^A * (2 * Real.exp (-cA * k)) +
      (k : ℝ)^L * (2 * Real.exp (-cL * paramH k)) ≤ 1 / (4 * (k : ℝ))
  sparse : (paramN b k : ℝ)^2 * (k : ℝ)^I * (2 * p^(k/m)) +
      (paramR (paramG b) D k : ℝ)^s * (k : ℝ)^F * (2 * Real.exp (-p * ((k/n : ℕ) : ℝ))) ≤
      1 / (4 * (k : ℝ))

private theorem eventually_pairRate (e₁ e₂ : ℕ) {f₁ f₂ w₁ w₂ : ℕ → ℝ}
    (h₁ : Tendsto (fun k : ℕ => (k : ℝ)^(e₁+1) * f₁ k * w₁ k) atTop (𝓝 0))
    (h₂ : Tendsto (fun k : ℕ => (k : ℝ)^(e₂+1) * f₂ k * w₂ k) atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop, f₁ k * (k : ℝ)^e₁ * (2 * w₁ k) + f₂ k * (k : ℝ)^e₂ * (2 * w₂ k) ≤
      1 / (4 * (k : ℝ)) := by
  filter_upwards [(h₁.add h₂).eventually_lt_const (by norm_num : (0 : ℝ) + 0 < 1/8),
    eventually_gt_atTop (0 : ℕ)] with k hb hk
  simp only [pow_succ] at hb
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4*k)).mpr
  linarith

/-- The grouped local-avoidance estimates, at any fixed parameters with the stated
rate gaps. Choose each polynomial exponent *after* fixing the dimension. -/
theorem TorusRateGaps.eventually_bounds {b K D m n s : ℕ} {p cA cL : ℝ}
    (h : TorusRateGaps b K D m n s p cA cL) (A L I F : ℕ) :
    ∀ᶠ k : ℕ in atTop, TorusRateBounds b K D k m n s A L I F p cA cL := by
  have hQ := tendsto_pow_mul_paramQ_pow_mul_exp_neg (A+1) K h.D_pos h.any_gap
  have hL := tendsto_pow_mul_exp_neg_paramH (L+1) h.repeat_pos
  have hN := tendsto_pow_mul_paramN_sq_mul_pow_div (I+1) b m h.p_pos h.global_gap
  have hR := tendsto_pow_mul_pow_mul_exp_neg_natDiv_of_logRate (F+1) s n
    (.of_forall fun k => Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
      (two_le_paramR (paramG b) D k))) (tendsto_log_paramR_div (paramG b) D) h.flat_gap
  have hf := eventually_pairRate A L (f₂ := fun _ => 1) hQ (by simpa only [mul_one] using hL)
  filter_upwards [eventually_four_mul_mul_paramq_lt_paramQ h.K_pos h.D_pos, hf,
    eventually_pairRate I F hN hR] with k hk hfair hsparse
  exact ⟨hk, by simpa only [one_mul] using hfair, hsparse⟩

/-- In the standard two-table instance the divisors are `8` and `2`, with a
sixth-power radix loss. The outer eventual quantifiers allow any preassigned
lower bounds on the three fixed parameters. -/
theorem eventually_fairSparseRateGaps (b : ℕ) {cA cL : ℝ} (hA : 0 < cA) (hL : 0 < cL) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ D : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
      TorusRateGaps b K D 8 2 6 (rateP j) cA cL :=
  eventually_torusRateGaps b 8 2 6 (by decide) (by decide) hA hL

/-- Single grouped selection theorem with an explicit bias, the standard sparse
exponents, and polynomial exponents quantified *inside* the choices of `D,K`. -/
theorem eventually_fairSparseBudgets (b : ℕ) {cA cL : ℝ} (hA : 0 < cA) (hL : 0 < cL) :
    let p := rateP (8*(2*b+1))
    ∀ᶠ D : ℕ in atTop, ∀ᶠ K : ℕ in atTop, TorusRateGaps b K D 8 2 6 p cA cL ∧
      ∀ A L I F : ℕ, ∀ᶠ k : ℕ in atTop, TorusRateBounds b K D k 8 2 6 A L I F p cA cL := by
  have hj : 0 < 8*(2*b+1) := by omega
  filter_upwards [eventually_torusRateGaps_of_bias b 8 2 6 (by decide) (rateP_pos _)
    (rateP_le_half hj) (rateP_global_gap b (by decide) le_rfl) hA hL] with D hD
  exact hD.mono fun _ h => ⟨h, h.eventually_bounds⟩

section Applications

variable {b K D k m n s A L I F : ℕ} {p cA cL : ℝ}

/-- Apply the budget directly to word counts (natural numbers) and *upper*
probability bounds; exact per-key counts or exact probabilities are not needed. -/
theorem TorusRateBounds.fair_of_le (h : TorusRateBounds b K D k m n s A L I F p cA cL)
    {a l : ℕ} {wA wL : ℝ} (ha : a ≤ paramQ K D k ^ D * k ^ A) (hl : l ≤ k ^ L)
    (hA : wA ≤ 2 * Real.exp (-cA * k)) (hL : wL ≤ 2 * Real.exp (-cL * paramH k)) :
    (a : ℝ) * wA + (l : ℝ) * wL ≤ 1 / (4 * (k : ℝ)) := by
  apply le_trans _ h.fair
  have ha' : (a : ℝ) ≤ (paramQ K D k : ℝ)^D * (k : ℝ)^A := by exact_mod_cast ha
  have hl' : (l : ℝ) ≤ (k : ℝ)^L := by exact_mod_cast hl
  exact add_le_add ((mul_le_mul_of_nonneg_left hA a.cast_nonneg).trans
    (mul_le_mul_of_nonneg_right ha' (by positivity)))
    ((mul_le_mul_of_nonneg_left hL l.cast_nonneg).trans
      (mul_le_mul_of_nonneg_right hl' (by positivity)))

/-- Natural counts and arbitrary per-word weight upper bounds for the sparse stage. -/
theorem TorusRateBounds.sparse_of_le (h : TorusRateBounds b K D k m n s A L I F p cA cL)
    (hp : 0 ≤ p) {i f : ℕ} {wI wF : ℝ} (hi : i ≤ paramN b k ^ 2 * k ^ I)
    (hf : f ≤ paramR (paramG b) D k ^ s * k ^ F) (hI : wI ≤ 2 * p^(k/m))
    (hF : wF ≤ 2 * Real.exp (-p * ((k/n : ℕ) : ℝ))) :
    (i : ℝ) * wI + (f : ℝ) * wF ≤ 1 / (4 * (k : ℝ)) := by
  apply le_trans _ h.sparse
  have hi' : (i : ℝ) ≤ (paramN b k : ℝ)^2 * (k : ℝ)^I := by exact_mod_cast hi
  have hf' : (f : ℝ) ≤ (paramR (paramG b) D k : ℝ)^s * (k : ℝ)^F := by exact_mod_cast hf
  exact add_le_add ((mul_le_mul_of_nonneg_left hI i.cast_nonneg).trans
    (mul_le_mul_of_nonneg_right hi' (by positivity)))
    ((mul_le_mul_of_nonneg_left hF f.cast_nonneg).trans
      (mul_le_mul_of_nonneg_right hf' (by positivity)))

/-- Standard flat event weight bounded by the rounded-down exponential. -/
theorem one_sub_pow_le_exp_neg_mul {p : ℝ} (hp : p ≤ 1) (v : ℕ) :
    (1-p)^v ≤ Real.exp (-p * (v : ℝ)) := by
  rw [mul_comm (-p), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hp) (by linarith [Real.add_one_le_exp (-p)]) _

/-- Both event bounds in natural powers, with quotients rounded down. -/
theorem TorusRateBounds.sparse_nat (h : TorusRateBounds b K D k m n s A L I F p cA cL)
    (hp : p ≤ 1) :
    (paramN b k : ℝ)^2 * (k : ℝ)^I * (2 * p^(k/m)) +
      (paramR (paramG b) D k : ℝ)^s * (k : ℝ)^F * (2 * (1-p)^(k/n)) ≤ 1/(4*(k : ℝ)) := by
  apply le_trans _ h.sparse
  gcongr
  exact one_sub_pow_le_exp_neg_mul hp _

/-- Both event bounds in real powers, with no rounding of `k/m` or `k/n`. -/
theorem TorusRateBounds.sparse_real (h : TorusRateBounds b K D k m n s A L I F p cA cL)
    (hp : 0 < p) (hp' : p < 1) :
    (paramN b k : ℝ)^2 * (k : ℝ)^I * (2 * p^((k : ℝ)/m)) +
      (paramR (paramG b) D k : ℝ)^s * (k : ℝ)^F * (2 * (1-p : ℝ)^((k : ℝ)/n)) ≤
      1/(4*(k : ℝ)) := by
  apply le_trans _ (h.sparse_nat hp'.le)
  gcongr
  · exact rpow_div_le_pow_natDiv hp hp'.le k m
  · exact rpow_div_le_pow_natDiv (sub_pos.mpr hp') (by linarith) k n

/-- Height penalty for a weighted fair list with maximal fiber size `k/H + 1`.
The quotient in the fiber size is natural, not real. -/
theorem half_le_div_natDiv_succ {k H : ℕ} (hHk : H ≤ k) :
    (H : ℝ)/2 ≤ (k : ℝ) / ((k/H+1 : ℕ) : ℝ) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have h : H * (k/H) ≤ k := by rw [mul_comm]; exact Nat.div_mul_le_self k H
  have hr : (H : ℝ) * ((k/H : ℕ) : ℝ) ≤ k := by exact_mod_cast h
  have hr' : (H : ℝ) ≤ k := by exact_mod_cast hHk
  push_cast
  linarith

/-- Convert the weighted fair penalty to the `H`-scale when the fiber bound is
`k / H + 1`.  In particular take `c = 1/8` for `exp(-k/(8w))`. -/
theorem exp_neg_div_natDiv_succ_le {k H : ℕ} {c : ℝ} (hHk : H ≤ k) (hc : 0 ≤ c) :
    Real.exp (-c * k / ((k/H+1 : ℕ) : ℝ)) ≤ Real.exp (-(c/2) * H) := by
  apply Real.exp_monotone
  rw [mul_div_assoc]
  calc
    -c * ((k : ℝ) / ((k/H+1 : ℕ) : ℝ)) ≤ -c * ((H : ℝ)/2) :=
      mul_le_mul_of_nonpos_left (half_le_div_natDiv_succ hHk) (neg_nonpos.mpr hc)
    _ = -(c/2) * H := by ring

end Applications

end Torus138
