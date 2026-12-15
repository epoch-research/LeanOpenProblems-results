import Submission.TDef

/-!
# Two potentials from the sieve-tree drift

Write `P = powW k`. The joint saving in `Drift` includes `flow W`, the
sum of the child weights with an extra factor `log p / t`. We recover
that factor by multiplying `W` by `log t` (for the charge) or `1 + T/t`
(for the guide). The corrections in `P` then give the desired sign even
where `W` itself is small.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

namespace Potential
variable {k : ℕ} {W : Test} {δ K : ℝ} {b : Bool} {t : ℝ} {z : ℕ}

private lemma pow_bounds (k : ℕ) (h : Live b t z) :
    0 ≤ powW k b t z ∧ powW k b t z ≤ 1 / t^2 := by
  have hu := div_nonneg h.log_pos.le h.pos.le
  exact ⟨div_nonneg (pow_nonneg hu _) (sq_nonneg _),
    div_le_div_of_nonneg_right (pow_le_one₀ hu ((div_le_one h.pos).mpr h.hu))
      (sq_nonneg _)⟩

private def U (k : ℕ) (W : Test) (δ : ℝ) : Test := fun b t z ↦
  4 / δ * (log t * W b t z + δ * powW k b t z)

private def V (k : ℕ) (W : Test) (δ T : ℝ) : Test := fun b t z ↦
  (1 + T/t) * W b t z - T/t * (δ * powW k b t z)

/-- At a child of log-prime `v`, the log multiplier drops by at least `v/t`. -/
private lemma log_step {v : ℝ} (ht : 0 < t) (hv : 0 < t - v) :
    log (t - v) ≤ log t - v/t := by
  have h := log_le_sub_one_of_pos (div_pos hv ht)
  rw [log_div hv.ne' ht.ne', sub_div, div_self ht.ne'] at h
  linarith

/-- Sum the drop over children. We can afford to count the nonnegative
power correction twice, so as to use exactly the saving in `Drift`. -/
private lemma up_U (hd : Drift k W δ K) (h : Live b t z) :
    up (U k W δ) b t z ≤ 4 / δ * (log t * up W b t z - flow W b t z +
      δ * (2 * up (powW k) b t z)) := by
  simp only [up, flow, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hc := h.child hp
  have hw := (hd.bound _ _ _ hc).1
  have hP := (pow_bounds k hc).1
  have hδ := hd.hδ
  rw [U, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ((log t - log p / t) * W (!b) (t - log p) p +
        δ * (2 * powW k (!b) (t - log p) p)) / p :=
      div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right (log_step h.pos hc.pos) hw)
          (mul_le_mul_of_nonneg_left (by linarith only [hP]) hδ.le)) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The reciprocal multiplier increases by at least `(T/t) * (v/t)`,
but the half-length restriction prevents it from more than doubling. -/
private lemma scale_step {v T : ℝ} (hT : 0 ≤ T) (ht : 0 < t) (hv : t/2 ≤ t - v) :
    (1 + T/t) + T/t * (v/t) ≤ 1 + T/(t-v) ∧ T/(t-v) ≤ 2 * (T/t) := by
  have hv' : 0 < t - v := lt_of_lt_of_le (by positivity) hv
  constructor
  · field_simp
    linarith only [mul_nonneg hT (sq_nonneg v)]
  · calc
      T/(t-v) ≤ T/(t/2) := div_le_div_of_nonneg_left hT (by positivity) hv
      _ = _ := by ring

/-- The increase now contributes `flow W` on the other side of the
inequality. The upper bound on the multiplier is for the negative term. -/
private lemma up_V (hd : Drift k W δ K) (h : Live b t z) {T : ℝ} (hT : 0 ≤ T) :
    (1 + T/t) * up W b t z + T/t * flow W b t z -
      2 * (T/t) * (δ * up (powW k) b t z) ≤ up (V k W δ T) b t z := by
  simp only [up, flow, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hc := h.child hp
  have hw := (hd.bound _ _ _ hc).1
  have hP := (pow_bounds k hc).1
  obtain ⟨hlo, hhi⟩ := scale_step hT h.pos (h.child_half hp)
  calc
    _ = (((1 + T/t) + T/t * (log p / t)) * W (!b) (t - log p) p -
        2 * (T/t) * (δ * powW k (!b) (t - log p) p)) / p := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (sub_le_sub (mul_le_mul_of_nonneg_right hlo hw)
        (mul_le_mul_of_nonneg_right hhi (mul_nonneg hd.hδ.le hP))) (Nat.cast_nonneg _)

/-- Of the `δ/2` saving, at most `δ/4` is lost to the near-harmonicity
error multiplied by `log t`. The normalization of `U` makes the rest
pay for one full `powW` at this node. -/
private lemma charge_step (hd : Drift k W δ K) (h : Live b t z) (ht : K ≤ t)
    (hl : 0 ≤ log t) (hsmall : K * (log t / t) ≤ δ/4) :
    up (U k W δ) b t z + powW k b t z ≤ U k W δ b t z := by
  have hδ := hd.hδ
  have he : log t * (up W b t z - W b t z) ≤ δ/4 * powW k b t z := by
    calc
      _ ≤ log t * (K * powW k b t z / t) :=
        mul_le_mul_of_nonneg_left (abs_le.mp (hd.error _ _ _ h ht)).2 hl
      _ = K * (log t / t) * powW k b t z := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (pow_bounds k h).1
  have hcost : powW k b t z = 4/δ * (δ/4 * powW k b t z) := by field_simp
  refine (add_le_add (up_U hd h) hcost.le).trans ?_
  rw [← mul_add, U]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [he, hd.saving _ _ _ h ht]

private lemma charge (hd : Drift k W δ K) : Charge := by
  have hδ := hd.hδ
  have hK : 0 < K := by linarith only [hd.hK]
  have hsm : ∀ᶠ t : ℝ in atTop, K * (log t / t) ≤ δ / 4 :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul K).eventually_le_const
      (by rw [mul_zero]; positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_log_atTop.eventually_ge_atTop 1).and hsm)
  -- The same constant bounds the size of the potential and the threshold.
  obtain ⟨C, hKC, hC, hLC⟩ := ((eventually_ge_atTop K).and
    ((eventually_ge_atTop (4/δ * (K + δ))).and (eventually_ge_atTop L))).exists
  refine ⟨k, U k W δ, C, hd.hk, hd.hK.trans hKC, ?_⟩
  intro b t z h ht
  obtain ⟨hl, hsmall⟩ := hL t (hLC.trans ht)
  have hl0 : 0 ≤ log t := zero_le_one.trans hl
  have hr : 0 < 4/δ := by positivity
  obtain ⟨hw0, hw⟩ := hd.bound _ _ _ h
  obtain ⟨hP0, hP⟩ := pow_bounds k h
  refine ⟨?_, ?_, charge_step hd h (hKC.trans ht) hl0 hsmall⟩
  · calc
      powW k b t z ≤ 4 * powW k b t z := by linarith only [hP0]
      _ = 4/δ * (δ * powW k b t z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hl0 hw0)) hr.le
  · have hw' := hw.trans (mul_le_mul_of_nonneg_left hP hK.le)
    have hP' : powW k b t z ≤ log t * (1/t^2) :=
      hP.trans (le_mul_of_one_le_left (by positivity) hl)
    calc
      U k W δ b t z ≤ 4/δ * (log t * (K * (1/t^2)) + δ * (log t * (1/t^2))) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw' hl0)
          (mul_le_mul_of_nonneg_left hP' hδ.le)) hr.le
      _ = 4/δ * (K + δ) * log t / t^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl0) (sq_nonneg _)

/-- For `t ≥ T` the multiplier on the approximation error is at most two.
The saving is scaled by `T/t`, so `T ≥ 4K/δ` suffices at every scale. -/
private lemma guide_step (hd : Drift k W δ K) (h : Live b t z) {T : ℝ}
    (hKT : K ≤ T) (hcost : 4*K/δ ≤ T) (ht : T ≤ t) :
    V k W δ T b t z ≤ up (V k W δ T) b t z := by
  have hK : 0 < K := by linarith only [hd.hK]
  have hT := hK.trans_le hKT
  have ht0 := h.pos
  have hr0 := div_nonneg hT.le ht0.le
  have hr1 := (div_le_one ht0).mpr ht
  have hP := (pow_bounds k h).1
  have he : (1 + T/t) * (W b t z - up W b t z) ≤ T/t * (δ/2 * powW k b t z) := by
    have he₀ := (abs_le.mp (hd.error _ _ _ h (hKT.trans ht))).1
    calc
      _ ≤ (1 + T/t) * (K * powW k b t z / t) :=
        mul_le_mul_of_nonneg_left (by linarith only [he₀]) (by positivity)
      _ ≤ 2 * (K * powW k b t z / t) :=
        mul_le_mul_of_nonneg_right (by linarith only [hr1]) (by positivity)
      _ = (4*K) * (powW k b t z / (2*t)) := by ring
      _ ≤ (T*δ) * (powW k b t z / (2*t)) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hd.hδ).mp hcost) (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (up_V hd h hT.le)
  rw [V]
  have hs := mul_le_mul_of_nonneg_left (hd.saving _ _ _ h (hKT.trans ht)) hr0
  linarith only [he, hs]

private lemma guide (hd : Drift k W δ K) : Guide := by
  -- The three constraints on C give the global upper bound, the step
  -- inequality, and the lower bound at a starting even node, respectively.
  obtain ⟨C, hC3, hC4, hCδ⟩ := ((eventually_ge_atTop (3*K)).and
    ((eventually_ge_atTop (4*K/δ)).and (eventually_ge_atTop ((1+δ)*K)))).exists
  have hδ := hd.hδ
  have hK : 0 < K := by linarith only [hd.hK]
  have hKC : K ≤ C := by linarith only [hK, hC3]
  have hC := hK.trans_le hKC
  refine ⟨C, hd.hK.trans hKC, ?_⟩
  intro T hT
  have hT0 := hC.trans_le hT
  refine ⟨V k W δ T, ?_⟩
  intro b t z h ht
  have ht0 := h.pos
  have hr0 := div_nonneg hT0.le ht0.le
  have hr2 : T/t ≤ 2 := (div_le_iff₀ ht0).mpr (by linarith only [ht])
  obtain ⟨hw0, hw⟩ := hd.bound _ _ _ h
  obtain ⟨hP0, hP⟩ := pow_bounds k h
  refine ⟨?_, guide_step hd h (hKC.trans hT) (hC4.trans hT), ?_, ?_⟩
  · calc
      V k W δ T b t z ≤ (1 + T/t) * W b t z :=
        sub_le_self _ (mul_nonneg hr0 (mul_nonneg hδ.le hP0))
      _ ≤ 3 * (K * (1/t^2)) := mul_le_mul (by linarith only [hr2])
        (hw.trans (mul_le_mul_of_nonneg_left hP hK.le)) hw0 (by norm_num)
      _ = 3*K / t^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hC3 (sq_nonneg _)
  · -- At the stopping scale `T/t ≥ 1`, the negative term dominates for small cutoffs.
    intro ht' hu
    have hw' := hd.small _ _ _ h (hu.trans (div_le_div_of_nonneg_left ht0.le hK hKC))
    have hr1 := (one_le_div ht0).mpr ht'
    rw [V, sub_nonpos]
    calc
      _ ≤ 3 * (δ/4 * powW k b t z) :=
        mul_le_mul (by linarith only [hr2]) hw' hw0 (by norm_num)
      _ ≤ δ * powW k b t z := by linarith only [mul_nonneg hδ.le hP0]
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg hδ.le hP0) hr1
  · -- Far above the stopping scale `T/t ≤ 1/C`, the loss is small instead.
    intro hb hCt hu
    have hw' : 1/(K*t^2) ≤ W b t z := by subst b; exact hd.large _ _ h hu
    have hr : T/t ≤ 1/C := (div_le_div_iff₀ ht0 hC).mpr (by rw [one_mul, mul_comm]; exact hCt)
    rw [V, le_sub_iff_add_le]
    calc
      _ ≤ 1/(C*t^2) + 1/C * (δ * (1/t^2)) := by gcongr
      _ ≤ 1/(K*t^2) := by field_simp; linarith only [hCδ]
      _ ≤ W b t z := hw'
      _ ≤ _ := le_mul_of_one_le_left hw0 (le_add_of_nonneg_right hr0)

end Potential

/-- The same joint drift controls both the accumulated charge and the
transfer of a positive gain down to the stopping scale. -/
theorem controls {k : ℕ} {W : Test} {δ K : ℝ} (hd : Drift k W δ K) : Charge ∧ Guide :=
  ⟨Potential.charge hd, Potential.guide hd⟩

end E970.Tree
