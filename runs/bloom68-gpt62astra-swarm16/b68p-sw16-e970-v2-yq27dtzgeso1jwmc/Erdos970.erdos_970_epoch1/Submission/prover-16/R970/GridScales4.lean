import Submission.R970.GridMoment4

/-!
# Explicit scales for simultaneous grid sampling

The power-budget caller `grid_of_power_bounds` uses `n = x^40` samples per axis
and moment order `2 * x^10`. `eventually_grid_real` takes the signal scale
`δ = L^(-K)` and absorbs both the exponential budgets and the floor in
`x = ⌊L^(1/100)⌋`. `eventually_grid_meso` specializes to `L = log H` and
a mesoscopic `Y` between `L^(3/100)` and `L^(8/100)`.

`GridGuarantee.run` quantifies over *all* types and data after the scalar
parameters have been chosen. All means are uniform; samples are with
replacement, as in `gridAverage`.
-/

namespace Erdos970.Grid4

open Finset Filter Function
open scoped BigOperators

universe u v w

/-- One grid simultaneously controls every probe and preserves half the norm
of the signal mean. `s` is a lower bound on the number of axes, `n` is the
number of draws per axis, `q` bounds the number of probes, `η` bounds their
conditional two-axis means, `σ` is the signal floor, and `ε` is the desired
grid probe accuracy. In particular the data may depend on the scale. -/
structure GridGuarantee (s n : ℕ) (q η σ ε : ℝ) : Prop where
  /-- Apply the guarantee to one family of probes and one distinguished observable. -/
  run : ∀ {α : Type u} [Fintype α] [DecidableEq α] {X : α → Type v}
    [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)] {Γ : Type w} [Fintype Γ],
    s ≤ Fintype.card α → (Fintype.card Γ : ℝ) ≤ q →
    ∀ (f : Γ → ((a : α) → X a) → ℂ) (g : ((a : α) → X a) → ℂ),
    (∀ t y, ‖f t y‖ ≤ 1) → (∀ y, ‖g y‖ ≤ 1) →
    (∀ t a b, a ≠ b → ∀ y : (a : α) → X a,
      ‖𝔼 u : X a, 𝔼 v : X b, f t (update (update y a u) b v)‖ ≤ η) →
    σ ≤ ‖𝔼 y, g y‖ → ∃ draw : (a : α) → Fin n → X a,
      (∀ t, ‖gridAverage (f t) draw‖ ≤ ε) ∧ ‖𝔼 y, g y‖ / 2 ≤ ‖gridAverage g draw‖

/-- Weaken the budgets or the requested conclusion of a uniform guarantee. -/
theorem GridGuarantee.mono {s s' n : ℕ} {q q' η η' σ σ' ε ε' : ℝ}
    (h : GridGuarantee.{u,v,w} s n q η σ ε) (hs : s ≤ s') (hq : q' ≤ q)
    (hη : η' ≤ η) (hσ : σ ≤ σ') (hε : ε ≤ ε') : GridGuarantee.{u,v,w} s' n q' η' σ' ε' := by
  constructor
  intro α _ _ X _ _ Γ _ hα hΓ f g hf hg hp hm
  obtain ⟨d, hd, hdg⟩ := h.run (hs.trans hα) (hΓ.trans hq) f g hf hg
    (fun t a b hab y ↦ (hp t a b hab y).trans hη) (hσ.trans hm)
  exact ⟨d, fun t ↦ (hd t).trans hε, hdg⟩

/-- Power saving per half-moment. No oddness assumption on `card α` is needed;
we use `j * ((card α - 1) / 2)` actual repeated slots in the binomial bound. -/
theorem badProbability_scales_le (α : Type*) [Fintype α] {x B : ℕ} (hx : 2 ≤ x)
    (hs : B + 2 * Fintype.card α ≤ 29 * ((Fintype.card α - 1) / 2)) :
    badProbability α (x^10) (x^40) ≤ (((x : ℝ)^B)⁻¹)^(x^10) := by
  let s := Fintype.card α
  let d := (s-1)/2
  let j := x^10
  let R : ℝ := x
  have h2 : 2 ≤ R := by dsimp [R]; exact_mod_cast hx
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hxn : 0 < x := by omega
  have hk : j*d ≤ (j*(s-1)+1)/2 := by
    have h := Nat.mul_le_mul_left j (Nat.div_mul_le_self (s-1) 2)
    change j*(d*2) ≤ j*(s-1) at h
    rw [← Nat.mul_assoc] at h
    omega
  have hq : ((j+j : ℕ) : ℝ) / (x^40 : ℕ) ≤ (R^29)⁻¹ := by
    rw [← one_div]
    apply (div_le_div_iff₀ (by positivity) (pow_pos h0 _)).mpr
    simp only [j, Nat.cast_add, Nat.cast_pow, one_mul]
    change (R^10 + R^10) * R^29 ≤ R^40
    calc
      _ = 2 * R^39 := by ring
      _ ≤ R * R^39 := mul_le_mul_of_nonneg_right h2 (pow_nonneg h0.le _)
      _ = _ := by ring
  have hchoose : (((j+j)*s).choose (j*d) : ℝ) ≤ R^((j+j)*s) := calc
    _ ≤ (2 : ℝ)^((j+j)*s) := by exact_mod_cast Nat.choose_le_two_pow ((j+j)*s) (j*d)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _
  calc
    badProbability α j (x^40) ≤ _ := badProbability_le_choose α j (x^40) (j*d) (by positivity) hk
    _ ≤ R^((j+j)*s) * ((R^29)⁻¹)^(j*d) :=
      mul_le_mul hchoose (pow_le_pow_left₀ (by positivity) hq _) (by positivity) (by positivity)
    _ = (R^(2*s) * ((R^29)⁻¹)^d)^j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show (j+j)*s = 2*s*j by ring, Nat.mul_comm j d]
    _ ≤ ((R^B)⁻¹)^j := by
      apply pow_le_pow_left₀ (by positivity)
      rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, ← one_div]
      apply (div_le_div_iff₀ (pow_pos h0 _) (pow_pos h0 _)).mpr
      rw [← pow_add, one_mul]
      exact pow_le_pow_right₀ h1 ((Nat.add_comm _ _).trans_le hs)

/-- Finite caller, valid already at `x = 2`. For `δ = x⁻ᴷ` the probe tolerance is
`δ² / 10000`; we only require a signal of size `δ / 2`. The hypothesis on axes
is only `K + 6 ≤ card α`; in particular any odd `s ≥ 100*(K+1)` works. -/
theorem grid_of_power_bounds (x K : ℕ) (hx : 2 ≤ x) :
    GridGuarantee.{u,v,w} (K+6) (x^40) ((x : ℝ)^(x^10)) (((x : ℝ)^(5*K+33))⁻¹)
      (((x : ℝ)^K)⁻¹ / 2) ((((x : ℝ)^K)⁻¹)^2 / 10000) := by
  constructor
  intro α _ _ X _ _ Γ _ hs hΓ f g hf hg hp hm
  let R : ℝ := x
  let j := x^10
  let D := (R^(2*K+14))⁻¹
  let P := (R^(5*K+33))⁻¹
  have hx0 : 0 < x := by omega
  have h2 : 2 ≤ R := by dsimp [R]; exact_mod_cast hx
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hj : 1 ≤ j := Nat.one_le_of_lt (pow_pos hx0 10)
  have hD : 0 < D := inv_pos.mpr (pow_pos h0 _)
  have hP : 0 ≤ P := inv_nonneg.mpr (pow_nonneg h0.le _)
  have hP1 : P ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hbad : badProbability α j (x^40) ≤ P^j := badProbability_scales_le α hx (by omega)
  have hscale : R * P / D^2 = (R^(K+4))⁻¹ := by
    have he : R^(5*K+33) = R^(K+4) * R * (R^(2*K+14))^2 := by
      rw [← pow_mul, ← pow_succ, ← pow_add]; congr 1; omega
    dsimp only [P,D]; rw [he]; field_simp
  have h4 : (16 : ℝ) ≤ R^4 := (by norm_num : (16 : ℝ) ≤ 2^4).trans
    (pow_le_pow_left₀ (by norm_num) h2 4)
  have hloss : (Fintype.card Γ : ℝ) * (P^j + badProbability α j (x^40)) / D^(j+j) <
      (R^K)⁻¹ / 4 := calc
    _ ≤ R^j * (P^j + P^j) / D^(j+j) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hD.le _)
      exact (mul_le_mul_of_nonneg_left (add_le_add_right hbad _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hΓ (by positivity))
    _ = 2 * (R * P / D^2)^j := by rw [div_pow, mul_pow, ← pow_mul, two_mul j]; ring
    _ = 2 * ((R^(K+4))⁻¹)^j := by rw [hscale]
    _ ≤ 2 * (R^(K+4))⁻¹ := by
      gcongr
      simpa only [pow_one] using pow_le_pow_of_le_one (by positivity : 0 ≤ (R^(K+4))⁻¹)
        (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) hj
    _ < (R^K)⁻¹ / 4 := by
      rw [pow_add]; field_simp; nlinarith [pow_pos h0 K]
  obtain ⟨draw, hd, hg'⟩ := exists_grid (n := x^40) (by positivity) j f g hf hg hP hP1 hD
    (show 0 ≤ ‖𝔼 y, g y‖ / 2 by positivity) hp (by change (R^K)⁻¹ / 2 ≤ _ at hm; linarith)
  have heps : D ≤ ((R^K)⁻¹)^2 / 10000 := by
    have h14 : (10000 : ℝ) ≤ R^14 := (by norm_num : (10000 : ℝ) ≤ 2^14).trans
      (pow_le_pow_left₀ (by norm_num) h2 14)
    change (R^(2*K+14))⁻¹ ≤ _
    rw [inv_pow, ← one_div, ← one_div, div_div, ← pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_add, Nat.mul_comm 2 K]
    exact mul_le_mul_of_nonneg_left h14 (pow_nonneg h0.le _)
  exact ⟨draw, fun t ↦ (hd t).trans heps, hg'⟩

/-- Explicit conversion of both exponential budgets to power budgets. It is
sufficient that `x ≥ 3`, `x ≥ C`, and `cx ≥ B`. -/
theorem exp_to_power_bounds (x B : ℕ) {C c : ℝ} (hx : 3 ≤ x) (hC : C ≤ x)
    (hc : 0 < c) (hB : (B : ℝ) ≤ c*x) :
    Real.exp (C*(x : ℝ)^8) ≤ (x : ℝ)^(x^10) ∧ Real.exp (-c*(x : ℝ)^3) ≤ ((x : ℝ)^B)⁻¹ := by
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx3)
  constructor
  · apply (Real.le_log_iff_exp_le (pow_pos hx0 _)).mp
    rw [Real.log_pow, Nat.cast_pow]
    calc
      _ ≤ (x : ℝ) * (x : ℝ)^8 := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (x : ℝ)^9 := by ring
      _ ≤ (x : ℝ)^10 := pow_le_pow_right₀ hx1 (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hlog
  · rw [neg_mul, Real.exp_neg]
    apply (inv_le_inv₀ (Real.exp_pos _) (pow_pos hx0 _)).mpr
    apply (Real.log_le_iff_le_exp (pow_pos hx0 _)).mp
    rw [Real.log_pow]
    calc
      _ ≤ (B : ℝ) * x := mul_le_mul_of_nonneg_left (Real.log_le_self hx0.le) (Nat.cast_nonneg _)
      _ ≤ c*x*x := mul_le_mul_of_nonneg_right hB hx0.le
      _ = c*(x : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide : 2 ≤ 3)) hc.le

/-- For fixed constants the exponential budgets eventually imply the finite
power hypotheses. No axis, probe family or observable occurs in the threshold. -/
theorem eventually_exp_to_power_bounds (B : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop, Real.exp (C*(x : ℝ)^8) ≤ (x : ℝ)^(x^10) ∧
      Real.exp (-c*(x : ℝ)^3) ≤ ((x : ℝ)^B)⁻¹ := by
  have ht : Tendsto (fun x : ℕ ↦ (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, ht.eventually_ge_atTop C,
    ht.eventually_ge_atTop ((B : ℝ)/c)] with x hx hC hB
  exact exp_to_power_bounds x B hx hC hc (by simpa only [mul_comm c] using (div_le_iff₀ hc).mp hB)

/-- Finite exponential-budget caller, with an explicit data-independent threshold. -/
theorem grid_of_exp_bounds (x K : ℕ) {C c : ℝ} (hx : 3 ≤ x) (hC : C ≤ x)
    (hc : 0 < c) (hB : (5*(K : ℝ)+33) ≤ c*x) :
    GridGuarantee.{u,v,w} (K+6) (x^40) (Real.exp (C*(x : ℝ)^8)) (Real.exp (-c*(x : ℝ)^3))
      (((x : ℝ)^K)⁻¹ / 2) ((((x : ℝ)^K)⁻¹)^2 / 10000) := by
  have hb := exp_to_power_bounds x (5*K+33) hx hC hc (by exact_mod_cast hB)
  exact (grid_of_power_bounds x K (by omega)).mono le_rfl hb.1 hb.2 le_rfl le_rfl

/-- Integer-scale exponential-budget caller. The threshold can be taken as any
natural `x₀ ≥ max 3 (max C ((5*K+33)/c))` (comparison in `ℝ`). -/
theorem eventually_grid_scales (K : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop, GridGuarantee.{u,v,w} (K+6) (x^40) (Real.exp (C*(x : ℝ)^8))
      (Real.exp (-c*(x : ℝ)^3)) (((x : ℝ)^K)⁻¹ / 2) ((((x : ℝ)^K)⁻¹)^2 / 10000) := by
  filter_upwards [eventually_ge_atTop 2, eventually_exp_to_power_bounds (5*K+33) C hc] with x hx hb
  exact (grid_of_power_bounds x K hx).mono le_rfl hb.1 hb.2 le_rfl le_rfl

/-- An explicit odd number of axes suitable for either scale convention below. -/
def scaleAxes (K : ℕ) : ℕ := 100*(K+1)+1

theorem scaleAxes_spec (K : ℕ) : Odd (scaleAxes K) ∧ 100*(K+1) ≤ scaleAxes K := by
  exact ⟨⟨50*(K+1), by unfold scaleAxes; omega⟩, Nat.le_succ _⟩

/-- Integer root parameter used when the external scale `L` is real. -/
noncomputable def scaleIndex (L : ℝ) : ℕ := ⌊L^(1/100 : ℝ)⌋₊

theorem tendsto_scaleIndex : Tendsto scaleIndex atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/100))

/-- The only rounding loss in comparing `L^(m/100)` with `x^m` is a factor
at most `2^m` once `x = scaleIndex L ≥ 1`. -/
theorem scaleIndex_pow_bounds {L : ℝ} (hL : 0 ≤ L) (hx : 1 ≤ scaleIndex L) (m : ℕ) :
    (scaleIndex L : ℝ)^m ≤ L^((m : ℝ)/100) ∧ L^((m : ℝ)/100) ≤ (2 : ℝ)^m*(scaleIndex L : ℝ)^m := by
  let z := L^(1/100 : ℝ)
  have hz : 0 ≤ z := Real.rpow_nonneg hL _
  have hlow : (scaleIndex L : ℝ) ≤ z := Nat.floor_le hz
  have hx' : (1 : ℝ) ≤ scaleIndex L := by exact_mod_cast hx
  have hhigh : z ≤ 2*(scaleIndex L : ℝ) := by
    have h : z < (scaleIndex L : ℝ) + 1 := Nat.lt_floor_add_one z
    linarith
  have eqp : z^m = L^((m : ℝ)/100) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]; congr 1; ring
  rw [← eqp, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (by positivity) hlow _, pow_le_pow_left₀ hz hhigh _⟩

/-- Real-scale caller for `L = log H` (or any real tending to infinity).
For *any* `s ≥ 100*(K+1)` axes, one may work with `δ = L⁻ᴷ` directly.
A signal of size `δ/2` suffices, with no change to probe accuracy `δ²/10000`.
The number of samples per axis is `⌊L^(1/100)⌋₊ ^ 40`. -/
theorem eventually_grid_real (K : ℕ) (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, GridGuarantee.{u,v,w} (100*(K+1)) ((scaleIndex L)^40)
      (Real.exp (C*L^(8/100 : ℝ))) (Real.exp (-c*L^(3/100 : ℝ)))
      ((L^K)⁻¹ / 2) (((L^K)⁻¹)^2 / 10000) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_scaleIndex.eventually_ge_atTop 1,
    tendsto_scaleIndex.eventually_ge_atTop (2^(100*K)), tendsto_scaleIndex.eventually
      (eventually_grid_scales.{u,v,w} (100*K+1) (max C 0 * 2^8) hc)] with L hL hx hK grid
  let R : ℝ := scaleIndex L
  have hR : 0 < R := by dsimp [R]; exact_mod_cast (by omega : 0 < scaleIndex L)
  have hq := (scaleIndex_pow_bounds hL.le hx 8).2
  have hη := (scaleIndex_pow_bounds hL.le hx 3).1
  have hm := (scaleIndex_pow_bounds hL.le hx (100*K)).2
  simp only [Nat.cast_mul, Nat.cast_ofNat, show 100*(K : ℝ)/100 = K by ring,
    Real.rpow_natCast] at hm
  have hK' : (2 : ℝ)^(100*K) ≤ R := by dsimp [R]; exact_mod_cast hK
  have hσ : (R^(100*K+1))⁻¹ ≤ (L^K)⁻¹ := by
    apply (inv_le_inv₀ (pow_pos hR _) (pow_pos hL _)).mpr
    exact hm.trans ((mul_le_mul_of_nonneg_right hK' (pow_nonneg hR.le _)).trans_eq
      (by rw [pow_succ, mul_comm]))
  apply grid.mono (by omega) _ _ (div_le_div_of_nonneg_right hσ (by norm_num))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hσ 2) (by norm_num))
  · apply Real.exp_le_exp.mpr
    calc
      _ ≤ max C 0 * L^(8/100 : ℝ) := mul_le_mul_of_nonneg_right (le_max_left C 0)
        (Real.rpow_nonneg hL.le _)
      _ ≤ max C 0 * (2^8 * R^8) := mul_le_mul_of_nonneg_left hq (le_max_right _ _)
      _ = _ := mul_assoc .. |>.symm
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hη (by linarith : -c ≤ 0))

/-- Direct mesoscopic caller with the explicit odd axis count and `L = log H`.
Both the mesoscopic scale `Y` and all the grid data can be chosen *after* `H`. -/
theorem eventually_grid_meso (K : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ H : ℝ in atTop, ∀ Y : ℝ, (Real.log H)^(3/100 : ℝ) ≤ Y → Y ≤ (Real.log H)^(8/100 : ℝ) →
      GridGuarantee.{u,v,w} (scaleAxes K) ((scaleIndex (Real.log H))^40)
        (Real.exp (C*Y)) (Real.exp (-c*Y)) (((Real.log H)^K)⁻¹ / 2)
        ((((Real.log H)^K)⁻¹)^2 / 10000) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_grid_real.{u,v,w} K C hc)] with H h
  intro Y hlo hhi
  exact h.mono (scaleAxes_spec K).2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhi hC))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hlo (neg_nonpos.mpr hc.le))) le_rfl le_rfl

end Erdos970.Grid4
