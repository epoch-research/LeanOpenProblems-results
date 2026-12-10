import FormalConjecturesUtil

/-!
# Centering the sparse bipartite exponential bound

After padded Jensen on rows of active degree at most `m`, the second Bernoulli
average has scalar exponent `∑ u, p u * (exp (coef m t w q u) - 1)`.  Here we
subtract the *signed* first-order term. The resulting estimate charges the full
weight bound `W` only on edges above the light cutoff `b`.
-/

namespace Erdos66.NearScalar

open scoped BigOperators

/-- Row coefficient left by the padded exponential average. -/
noncomputable def coef {U V : Type*} [Fintype V] (m : ℕ) (t : ℝ) (w : U → V → ℝ)
    (q : V → ℝ) (u : U) : ℝ :=
  (∑ v, q v * (Real.exp ((m : ℝ) * t * w u v) - 1)) / (m : ℝ)

/-- Bipartite mean under two independent vertex marginals. -/
noncomputable def mean {U V : Type*} [Fintype U] [Fintype V] (p : U → ℝ) (q : V → ℝ)
    (w : U → V → ℝ) : ℝ :=
  ∑ u, ∑ v, p u * q v * w u v

private lemma abs_exp_step_le {x d : ℝ} (h : |x| ≤ d) :
    |Real.exp x - 1| ≤ Real.exp d - 1 := by
  apply abs_le.mpr
  constructor
  · linarith [Real.add_one_le_exp x, Real.add_one_le_exp d, (abs_le.mp h).1]
  · linarith [Real.exp_le_exp.mpr (abs_le.mp h).2]

private lemma exp_tangent (x : ℝ) : Real.exp x - 1 ≤ Real.exp x * x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith only [h]

private lemma centered_step {x d : ℝ} (h : |x| ≤ d) :
    Real.exp x - 1 ≤ x + (Real.exp d - 1) * |x| := by
  calc
    _ ≤ x + (Real.exp x - 1) * x := by linarith only [exp_tangent x]
    _ ≤ x + |Real.exp x - 1| * |x| := add_le_add le_rfl (by
      simpa only [abs_mul] using le_abs_self ((Real.exp x - 1) * x))
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_exp_step_le h) (abs_nonneg x))

/-- Compose the centered exponential envelopes, using the triangle inequality only
on the *remainder*. Thus the linear term `x` never changes to `|x|`. -/
private lemma compose_step (x : ℝ) {d : ℝ} (hd : 0 ≤ Real.exp d - 1) :
    Real.exp x - 1 + (Real.exp d - 1) * |Real.exp x - 1| ≤
      x + (Real.exp (|x| + d) - 1) * |x| := by
  have h : |Real.exp x - 1| ≤ Real.exp |x| * |x| :=
    (abs_exp_step_le (le_refl |x|)).trans (exp_tangent |x|)
  calc
    _ ≤ x + (Real.exp |x| - 1) * |x| + (Real.exp d - 1) * (Real.exp |x| * |x|) :=
      add_le_add (centered_step (le_refl |x|)) (mul_le_mul_of_nonneg_left h hd)
    _ = _ := by rw [Real.exp_add]; ring

private lemma compose_sum {V : Type*} [Fintype V] {a x : V → ℝ} {d : ℝ}
    (ha : ∀ v, 0 ≤ a v) (hd : |∑ v, a v * (Real.exp (x v) - 1)| ≤ d) :
    Real.exp (∑ v, a v * (Real.exp (x v) - 1)) - 1 ≤
      ∑ v, a v * (x v + (Real.exp (|x v| + d) - 1) * |x v|) := by
  have he : 0 ≤ Real.exp d - 1 := sub_nonneg.mpr <|
    Real.one_le_exp_iff.mpr ((abs_nonneg _).trans hd)
  have habs : |∑ v, a v * (Real.exp (x v) - 1)| ≤ ∑ v, a v * |Real.exp (x v) - 1| := by
    simpa only [abs_mul, abs_of_nonneg (ha _)] using
      Finset.abs_sum_le_sum_abs (fun v ↦ a v * (Real.exp (x v) - 1)) Finset.univ
  calc
    _ ≤ _ := centered_step hd
    _ ≤ (∑ v, a v * (Real.exp (x v) - 1)) +
          (Real.exp d - 1) * (∑ v, a v * |Real.exp (x v) - 1|) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left habs he)
    _ = ∑ v, a v * (Real.exp (x v) - 1 + (Real.exp d - 1) * |Real.exp (x v) - 1|) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    _ ≤ _ := Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (compose_step (x v) he) (ha v)

private lemma split_edge {x b W k d : ℝ} (hx : 0 ≤ x) (hW : x ≤ W) (hb : 0 ≤ b)
    (hk : 0 ≤ k) (hd : 0 ≤ d) :
    (Real.exp (k * x + d) - 1) * x ≤ (Real.exp (k * b + d) - 1) * x +
      Real.exp (k * W + d) * (if b < x then x else 0) := by
  have mono {y z : ℝ} (hyz : y ≤ z) : Real.exp (k * y + d) ≤ Real.exp (k * z + d) :=
    Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hyz hk) le_rfl)
  by_cases h : b < x
  · rw [if_pos h]
    have hlight : 0 ≤ Real.exp (k * b + d) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp_iff.mpr (add_nonneg (mul_nonneg hk hb) hd))
    exact (mul_le_mul_of_nonneg_right (by linarith only [mono hW]) hx).trans
      (le_add_of_nonneg_left (mul_nonneg hlight hx))
  · rw [if_neg h, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right (mono (le_of_not_gt h)) 1) hx

private lemma abs_arg (m : ℕ) (t : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |(m : ℝ) * t * x| = (m : ℝ) * |t| * x := by
  simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)), abs_of_nonneg hx]

variable {U V : Type*} [Fintype V]

/-- A row is small if its total marginal on nonzero entries is small on the
exponential scale. No bound on the cardinality of the support is needed here. -/
theorem abs_coef_le_of_rowMass {m : ℕ} {t W s δ : ℝ} {w : U → V → ℝ} {q : V → ℝ} (u : U)
    (hm : 0 < m) (hq : ∀ v, 0 ≤ q v) (hw : ∀ u v, 0 ≤ w u v) (hW : ∀ u v, w u v ≤ W)
    (hs : (∑ v ∈ Finset.univ.filter (fun v => w u v ≠ 0), q v) ≤ s)
    (hδ : s * Real.exp ((m : ℝ) * |t| * W) ≤ δ) : |coef m t w q u| ≤ δ := by
  classical
  let S := Finset.univ.filter (fun v => w u v ≠ 0)
  let z v := (m : ℝ) * t * w u v
  have hsum : (∑ v ∈ S, q v * (Real.exp (z v) - 1)) = ∑ v, q v * (Real.exp (z v) - 1) :=
    Finset.sum_filter_of_ne fun v _ h hv ↦ h (by simp [z, hv])
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  calc
    |coef m t w q u| = |∑ v ∈ S, q v * (Real.exp (z v) - 1)| / (m : ℝ) := by
      rw [coef, abs_div, abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m : ℝ)), hsum]
    _ ≤ _ := div_le_self (abs_nonneg _) hm₁
    _ ≤ ∑ v ∈ S, |q v * (Real.exp (z v) - 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v ∈ S, q v * Real.exp ((m : ℝ) * |t| * W) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hq v)]
      apply mul_le_mul_of_nonneg_left _ (hq v)
      have hz : |z v| ≤ (m : ℝ) * |t| * W := by
        dsimp only [z]
        rw [abs_arg _ _ (hw u v)]
        exact mul_le_mul_of_nonneg_left (hW u v) (by positivity)
      linarith only [abs_exp_step_le hz]
    _ = (∑ v ∈ S, q v) * Real.exp ((m : ℝ) * |t| * W) := (Finset.sum_mul ..).symm
    _ ≤ s * Real.exp ((m : ℝ) * |t| * W) := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
    _ ≤ δ := hδ

variable [Fintype U]

/-- Center the padded-Jensen exponent at the original mean, for either sign of
`t`. All weights, not just light ones, may be included in the first mean. -/
theorem centered_le {m : ℕ} {t b W δ : ℝ} {p : U → ℝ} {q : V → ℝ} {w : U → V → ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hp : ∀ u, 0 ≤ p u) (hq : ∀ v, 0 ≤ q v)
    (hw : ∀ u v, 0 ≤ w u v) (hW : ∀ u v, w u v ≤ W) (hc : ∀ u, |coef m t w q u| ≤ δ) :
    (∑ u, p u * (Real.exp (coef m t w q u) - 1)) - t * mean p q w ≤
      |t| * ((Real.exp ((m : ℝ) * |t| * b + δ) - 1) * mean p q w +
        Real.exp ((m : ℝ) * |t| * W + δ) * mean p q (fun u v => if b < w u v then w u v else 0)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let light := Real.exp ((m : ℝ) * |t| * b + δ) - 1
  let heavy := Real.exp ((m : ℝ) * |t| * W + δ)
  let masked u v := if b < w u v then w u v else 0
  have row (u : U) : Real.exp (coef m t w q u) - 1 ≤
      ∑ v, q v * (t * w u v + |t| * (light * w u v + heavy * masked u v)) := by
    let a v := q v / (m : ℝ)
    let x v := (m : ℝ) * t * w u v
    have heq : coef m t w q u = ∑ v, a v * (Real.exp (x v) - 1) := by
      rw [coef, Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ ↦ by dsimp [a, x]; ring
    have hd := (abs_nonneg _).trans (hc u)
    rw [heq]
    refine (compose_sum (a := a) (x := x) (fun v ↦ div_nonneg (hq v) hm'.le) (heq ▸ hc u)).trans ?_
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc
      a v * (x v + (Real.exp (|x v| + δ) - 1) * |x v|) =
          q v * (t * w u v + |t| * ((Real.exp ((m : ℝ) * |t| * w u v + δ) - 1) * w u v)) := by
        dsimp only [a, x]
        rw [abs_arg _ _ (hw u v)]
        field_simp [hm'.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (hq v)
        refine add_le_add le_rfl ?_
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
        exact split_edge (hw u v) (hW u v) hb (by positivity) hd
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ ∑ u, p u * (∑ v, q v * (t * w u v + |t| * (light * w u v + heavy * masked u v))) :=
      Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (row u) (hp u)
    _ = _ := by
      dsimp only [mean, light, heavy, masked]
      simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- Explicit parameters for a fourfold cut tilt. Put `a = ε / (16 * (C + 1))`,
`z = log (1 + a)`. The proof takes `δ₀ = z / 2`, `t₀ = z / (8 * (m * b + 1))`,
and `c₁ = ε / 16`. None of these choices depend on the heavy bound `W`.
After subtracting `t₀ * ε * L` in Chernoff's bound the remaining exponent is
at most `-c * L`. -/
theorem exists_cut_params {ε C b : ℝ} {m : ℕ} (hε : 0 < ε) (hC : 0 ≤ C) (hm : 0 < m) (hb : 0 ≤ b) :
    ∃ t₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ c₁ > (0 : ℝ),
      c = (1 / 2) * t₀ * ε ∧ ∀ {t W L M H : ℝ}, |t| = 4 * t₀ → 0 ≤ L → M ≤ C * L →
        H * Real.exp ((m : ℝ) * |t| * W + δ₀) ≤ c₁ * L →
        |t| * ((Real.exp ((m : ℝ) * |t| * b + δ₀) - 1) * M + Real.exp ((m : ℝ) * |t| * W + δ₀) * H) ≤
          (1 / 2) * t₀ * ε * L := by
  let a := ε / (16 * (C + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha_eq : a * (16 * (C + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have haC : a * C ≤ ε / 16 := by nlinarith only [ha_eq, ha.le]
  let z := Real.log (1 + a)
  have hz : 0 < z := Real.log_pos (by linarith only [ha])
  let t₀ := z / (8 * ((m : ℝ) * b + 1))
  have hk : 0 ≤ (m : ℝ) * b := mul_nonneg (by exact_mod_cast hm.le) hb
  have hden : 0 < 8 * ((m : ℝ) * b + 1) := by linarith only [hk]
  have ht₀ : 0 < t₀ := div_pos hz hden
  have ht_eq : t₀ * (8 * ((m : ℝ) * b + 1)) = z := div_mul_cancel₀ _ hden.ne'
  let A := Real.exp ((m : ℝ) * (4 * t₀) * b + z / 2) - 1
  have hA₀ : 0 ≤ A := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hA : A ≤ a := by
    have harg : (m : ℝ) * (4 * t₀) * b + z / 2 ≤ z := by nlinarith only [ht_eq, ht₀.le]
    have hexp := Real.exp_le_exp.mpr harg
    have heq : Real.exp z = 1 + a := Real.exp_log (by positivity)
    dsimp only [A]
    linarith only [hexp, heq]
  refine ⟨t₀, ht₀, z / 2, by positivity, (1 / 2) * t₀ * ε, by positivity, ε / 16, by positivity, rfl, ?_⟩
  intro t W L M H ht hL hM hH
  rw [ht] at hH ⊢
  have hlight : A * M ≤ (ε / 16) * L := calc
    _ ≤ A * (C * L) := mul_le_mul_of_nonneg_left hM hA₀
    _ = (A * C) * L := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA hC).trans haC) hL
  rw [mul_comm H] at hH
  calc
    _ ≤ (4 * t₀) * ((ε / 16) * L + (ε / 16) * L) :=
      mul_le_mul_of_nonneg_left (add_le_add hlight hH) (by positivity)
    _ = _ := by ring

end Erdos66.NearScalar
