import Submission.StarWindowMixingEnergy

/-!
# Pointwise relative mixing from an actual absolute graph gap

The principal theorem is the two-endpoint relative estimate, not total
variation or stationarity. The fixed window time is then discharged from
actual order, degree and gap bounds. All kernels use current degrees.
-/

set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowMixing
open StarWindow
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (B : SimpleGraph V) [DecidableRel B.Adj]

/-- The degree-centered point mass, with no old stationary distribution. -/
def seed (u v : V) : ℝ := (if v = u then 1 else 0) - degree B u / volume B

lemma seed_mean (hpos : ∀ v, 0 < B.degree v) (u : V) :
    (∑ v, degree B v * seed B u v) = 0 := by
  letI : Nonempty V := ⟨u⟩
  have hv := ne_of_gt (volume_pos B hpos)
  simp only [seed, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul]
  change degree B u - volume B * (degree B u / volume B) = 0
  field_simp
  ring

lemma seed_norm_le (hpos : ∀ v, 0 < B.degree v) (u : V) :
    degreeNorm B (seed B u) ≤ degree B u := by
  letI : Nonempty V := ⟨u⟩
  have hv := volume_pos B hpos
  have hd : degreeNorm B (fun v => if v = u then (1 : ℝ) else 0) = degree B u := by
    simp [degreeNorm, mul_ite]
  have hs : (∑ v, degree B v * (if v = u then (1 : ℝ) else 0)) = degree B u := by
    simp [mul_ite]
  change degreeNorm B (fun v => (if v = u then (1 : ℝ) else 0) - degree B u / volume B) ≤ _
  rw [degreeNorm_shift, hd, hs]
  have he : degree B u - 2 * (degree B u / volume B) * degree B u +
      (degree B u / volume B) ^ 2 * volume B = degree B u - degree B u ^ 2 / volume B := by
    field_simp
    ring
  rw [he]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) hv.le)

lemma action_seed (hpos : ∀ v, 0 < B.degree v) (r : ℕ) (u v : V) :
    action B r (seed B u) v =
      (degree B u / volume B) * (power B r u v / pi B v - 1) := by
  letI : Nonempty V := ⟨u⟩
  have hv : volume B ≠ 0 := ne_of_gt (volume_pos B hpos)
  have hdv : degree B v ≠ 0 := ne_of_gt (by exact_mod_cast hpos v)
  have hb := power_degree_balance B hpos r u v
  change action B r (fun w => (if w = u then (1 : ℝ) else 0) - degree B u / volume B) v = _
  rw [action_sub, action_const B hpos]
  have hi : action B r (fun w => if w = u then (1 : ℝ) else 0) v = power B r v u := by
    simp [action, mul_ite]
  rw [hi]
  unfold pi
  field_simp
  nlinarith [congrArg (fun x => volume B * x) hb]

/-- Squared relative mixing, retaining BOTH endpoint stationary factors. -/
theorem relative_mixing_sq (hpos : ∀ v, 0 < B.degree v) {μ Δ : ℝ}
    (hμ : 0 ≤ μ) (hΔ : 0 < Δ) (hgap : HasGap B μ) (hmax : ∀ v, degree B v ≤ Δ)
    (r : ℕ) (u v : V) :
    (power B r u v / pi B v - 1) ^ 2 * (pi B u * pi B v) ≤
      (Real.exp (-μ / (2 * Δ)) ^ r) ^ 2 := by
  have hdu : 0 < degree B u := by exact_mod_cast hpos u
  have hc := (degreeNorm_coordinate B (action B r (seed B u)) v).trans
    (action_contraction B hpos hμ hΔ hgap hmax (seed B u) (seed_mean B hpos u) r)
  have hu := mul_le_mul_of_nonneg_left (seed_norm_le B hpos u)
    (sq_nonneg (Real.exp (-μ / (2 * Δ)) ^ r))
  have h := hc.trans hu
  rw [action_seed B hpos r u v] at h
  apply (mul_le_mul_iff_right₀ hdu).mp
  calc
    degree B u * ((power B r u v / pi B v - 1) ^ 2 * (pi B u * pi B v)) =
        degree B v * ((degree B u / volume B) * (power B r u v / pi B v - 1)) ^ 2 := by
      simp only [pi]
      ring
    _ ≤ (Real.exp (-μ / (2 * Δ)) ^ r) ^ 2 * degree B u := h
    _ = _ := mul_comm _ _

/-- Genuine pointwise relative mixing of the actual lazy walk. -/
theorem relative_mixing (hpos : ∀ v, 0 < B.degree v) {μ Δ : ℝ}
    (hμ : 0 ≤ μ) (hΔ : 0 < Δ) (hgap : HasGap B μ) (hmax : ∀ v, degree B v ≤ Δ)
    (r : ℕ) (u v : V) :
    |power B r u v / pi B v - 1| ≤
      Real.exp (-μ * (r : ℝ) / (2 * Δ)) / Real.sqrt (pi B u * pi B v) := by
  letI : Nonempty V := ⟨u⟩
  have hp : 0 < pi B u * pi B v := mul_pos (pi_pos B hpos u) (pi_pos B hpos v)
  have hs := Real.sqrt_pos.mpr hp
  have hs2 := Real.sq_sqrt hp.le
  have hc : 0 ≤ Real.exp (-μ / (2 * Δ)) ^ r := (pow_pos (Real.exp_pos _) _).le
  have h := relative_mixing_sq B hpos hμ hΔ hgap hmax r u v
  have habs : |power B r u v / pi B v - 1| * Real.sqrt (pi B u * pi B v) ≤
      Real.exp (-μ / (2 * Δ)) ^ r := by
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hs.le) hc).mp
    simpa only [mul_pow, sq_abs, hs2] using h
  have hexp : Real.exp (-μ * (r : ℝ) / (2 * Δ)) = Real.exp (-μ / (2 * Δ)) ^ r := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  exact (le_div_iff₀ hs).mpr habs

lemma volume_le {n Δ : ℝ} (hΔ : 0 ≤ Δ) (hcard : (Fintype.card V : ℝ) ≤ n)
    (hmax : ∀ v, degree B v ≤ Δ) : volume B ≤ n * Δ := by
  calc
    volume B ≤ ∑ _ : V, Δ := Finset.sum_le_sum fun v _ => hmax v
    _ = (Fintype.card V : ℝ) * Δ := by simp
    _ ≤ n * Δ := mul_le_mul_of_nonneg_right hcard hΔ

/-- Uniform stationary lower bound, on the current bulk. -/
lemma pi_lower [Nonempty V] (hpos : ∀ v, 0 < B.degree v) {n δ Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hcard : (Fintype.card V : ℝ) ≤ n)
    (hmin : ∀ v, δ ≤ degree B v) (hmax : ∀ v, degree B v ≤ Δ) (v : V) :
    δ / (n * Δ) ≤ pi B v := by
  exact div_le_div₀ (degree_nonneg B v) (hmin v) (volume_pos B hpos)
    (volume_le B hΔ hcard hmax)

/-- A direct real-time gate for the one-quarter relative error. -/
theorem relative_mixing_quarter (hpos : ∀ v, 0 < B.degree v) {n δ Δ μ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hΔ : 0 < Δ) (hμ : 0 < μ)
    (hcard : (Fintype.card V : ℝ) ≤ n) (hmin : ∀ v, δ ≤ degree B v)
    (hmax : ∀ v, degree B v ≤ Δ) (hgap : HasGap B μ)
    (r : ℕ) (htime : (2 * Δ / μ) * Real.log (4 * n * Δ / δ) ≤ (r : ℝ)) (u v : V) :
    |power B r u v / pi B v - 1| ≤ 1 / 4 := by
  letI : Nonempty V := ⟨u⟩
  have hp : 0 < pi B u * pi B v := mul_pos (pi_pos B hpos u) (pi_pos B hpos v)
  have hl : δ / (n * Δ) ≤ Real.sqrt (pi B u * pi B v) := by
    apply (Real.le_sqrt (by positivity) hp.le).mpr
    simpa only [sq] using mul_le_mul (pi_lower B hpos hΔ.le hcard hmin hmax u)
      (pi_lower B hpos hΔ.le hcard hmin hmax v) (by positivity) (pi_pos B hpos u).le
  have hlog : Real.log (4 * n * Δ / δ) ≤ μ * (r : ℝ) / (2 * Δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * Δ)).mpr
    have ht := mul_le_mul_of_nonneg_left htime hμ.le
    field_simp at ht ⊢
    nlinarith
  have he := Real.exp_le_exp.mpr (neg_le_neg hlog)
  have hx : 0 < 4 * n * Δ / δ := by positivity
  rw [Real.exp_neg (Real.log (4 * n * Δ / δ)), Real.exp_log hx] at he
  have he' : Real.exp (-μ * (r : ℝ) / (2 * Δ)) ≤ δ / (4 * n * Δ) := by
    calc
      Real.exp (-μ * (r : ℝ) / (2 * Δ)) = Real.exp (-(μ * (r : ℝ) / (2 * Δ))) := by congr 1; ring
      _ ≤ (4 * n * Δ / δ)⁻¹ := he
      _ = _ := by field_simp
  have hs := Real.sqrt_pos.mpr hp
  refine (relative_mixing B hpos hμ.le hΔ hgap hmax r u v).trans ?_
  apply (div_le_iff₀ hs).mpr
  have hsl := mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hid : (1 / 4 : ℝ) * (δ / (n * Δ)) = δ / (4 * n * Δ) := by ring
  rw [hid] at hsl
  exact he'.trans hsl

/-- The uniform fixed time from the local-star-window architecture. -/
def windowTime (N g d : ℝ) : ℕ :=
  ⌈((65536 : ℝ) * N / g) * Real.log (64 * N ^ 2 / d)⌉₊

/-- The architecture's time really discharges pointwise one-quarter mixing. -/
theorem windowTime_mixes (hpos : ∀ v, 0 < B.degree v) {N g d : ℝ}
    (hN : 0 < N) (hg : 0 < g) (hd : 0 < d)
    (hcard : (Fintype.card V : ℝ) ≤ N) (hmin : ∀ v, d / 16 ≤ degree B v)
    (hmax : ∀ v, degree B v ≤ N) (hgap : HasGap B (g / 32768))
    (r : ℕ) (hr : windowTime N g d ≤ r) (u v : V) :
    |power B r u v / pi B v - 1| ≤ 1 / 4 := by
  apply relative_mixing_quarter B hpos hN (by positivity) hN (by positivity)
    hcard hmin hmax hgap r ?_ u v
  have ht := (Nat.le_ceil (((65536 : ℝ) * N / g) * Real.log (64 * N ^ 2 / d))).trans
    (show (windowTime N g d : ℝ) ≤ r by exact_mod_cast hr)
  convert ht using 1 <;> congr 1 <;> ring

/-- The chosen `2t+1` window covers every transition with a mixed half. -/
lemma two_mixed_halves (t j : ℕ) (hj : j < 2 * t + 1) :
    t ≤ j ∨ t ≤ (2 * t + 1) - j - 1 := by omega

end StarWindowMixing
