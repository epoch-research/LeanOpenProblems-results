import Submission.E101.Stationary.BoxMean

/-!
# Nonnegative half-open strip observations

`StripCounts` is the interval-only entrance to the strip sampler. In
particular `mass` can be an extended nonnegative tsum; it need not be an
integer, a finite configuration, or the evaluation of a bundled kernel.
The geometric laws are a.e. identities/inequalities **before** `toReal`.
`StripKernel` derives all of them for a sheared kernel on offset × mark.
-/

namespace E101.Stationary
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction (ℤ × ℤ) Ω]
local notation "tx" => (((1, 0) : ℤ × ℤ) +ᵥ · : Ω → Ω)
local notation "ty" => (((0, 1) : ℤ × ℤ) +ᵥ · : Ω → Ω)

/-- One static nonnegative marking. `mass a b` observes `[a,b)`.
The sandwich is just the membership comparison for a horizontal change of
origin with displacement in `[-1,1]`. No asymptotic axiom. -/
structure StripCounts (μ : Measure Ω) where
  mass : ℝ → ℝ → Ω → ℝ≥0∞
  meas : ∀ a b, AEMeasurable (mass a b) μ
  moment : ∀ a b, (∫⁻ x, mass a b x ∂μ) < ∞
  mono : ∀ {a b c d : ℝ}, Ico a b ⊆ Ico c d → ∀ᵐ x ∂μ, mass a b x ≤ mass c d x
  split : ∀ {a b c : ℝ}, a ≤ b → b ≤ c → ∀ᵐ x ∂μ, mass a c x = mass a b x + mass b c x
  vertical : ∀ (k : ℤ) (a b : ℝ), ∀ᵐ x ∂μ,
    mass a b (((0,k) : ℤ × ℤ) +ᵥ x) = mass (k+a) (k+b) x
  sandwich : ∀ a b, ∀ᵐ x ∂μ, mass (a+1) (b-1) x ≤ mass a b (tx x) ∧
    mass a b (tx x) ≤ mass (a-1) (b+1) x

namespace StripCounts
variable {μ : Measure Ω} (C : StripCounts μ)

/-- The count is finite a.e. on each bounded window, including windows which
will later depend on a deterministic scale. -/
theorem ae_lt_top (a b : ℝ) : ∀ᵐ x ∂μ, C.mass a b x < ∞ :=
  ae_lt_top' (C.meas a b) (C.moment a b).ne

def count (a b : ℝ) (x : Ω) : ℝ := (C.mass a b x).toReal

theorem integrable_count (a b : ℝ) : Integrable (C.count a b) μ :=
  integrable_toReal_of_lintegral_ne_top (C.meas a b) (C.moment a b).ne

def mean : ℝ := ∫ x, C.count 0 1 x ∂μ

theorem mean_eq_lintegral : C.mean = (∫⁻ x, C.mass 0 1 x ∂μ).toReal :=
  integral_toReal (C.meas 0 1) (C.ae_lt_top 0 1)

def scaled (a b R : ℝ) (x : Ω) : ℝ := C.count (a*R) (b*R) x / R

theorem integrable_scaled (a b R : ℝ) : Integrable (C.scaled a b R) μ :=
  (C.integrable_count _ _).div_const _

theorem count_mono {a b c d : ℝ} (hs : Ico a b ⊆ Ico c d) :
    ∀ᵐ x ∂μ, C.count a b x ≤ C.count c d x := by
  filter_upwards [C.mono hs, C.ae_lt_top c d] with x hx hfin using ENNReal.toReal_mono hfin.ne hx

theorem count_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∀ᵐ x ∂μ, C.count a c x = C.count a b x + C.count b c x := by
  filter_upwards [C.split hab hbc, C.ae_lt_top a b, C.ae_lt_top b c] with x hx h₁ h₂
  simp only [count, hx, ENNReal.toReal_add h₁.ne h₂.ne]

theorem count_self (a : ℝ) : ∀ᵐ x ∂μ, C.count a a x = 0 := by
  filter_upwards [C.count_split (a := a) le_rfl le_rfl] with x hx using by linarith

theorem count_vertical (k : ℤ) (a b : ℝ) : ∀ᵐ x ∂μ,
    C.count a b (((0,k) : ℤ × ℤ) +ᵥ x) = C.count (k+a) (k+b) x :=
  (C.vertical k a b).mono fun _ h => congrArg ENNReal.toReal h

theorem count_vertical_iter (n : ℕ) (a b : ℝ) : ∀ᵐ x ∂μ,
    C.count a b (ty^[n] x) = C.count (n+a) (n+b) x := by
  simpa [vadd_iterate_apply] using C.count_vertical (n : ℤ) a b

theorem count_sandwich (a b : ℝ) : ∀ᵐ x ∂μ, C.count (a+1) (b-1) x ≤ C.count a b (tx x) ∧
    C.count a b (tx x) ≤ C.count (a-1) (b+1) x := by
  filter_upwards [C.sandwich a b, C.ae_lt_top (a-1) (b+1)] with x hx hfin
  exact ⟨ENNReal.toReal_mono (hx.2.trans_lt hfin).ne hx.1, ENNReal.toReal_mono hfin.ne hx.2⟩

/-- Exact half-open partition, not a comparison up to atoms at integer heights. -/
theorem sum_vertical (n : ℕ) : ∀ᵐ x ∂μ,
    ∑ k ∈ Finset.range n, C.count 0 1 (ty^[k] x) = C.count 0 n x := by
  induction n with
  | zero => simpa using (C.count_self 0).mono (fun _ hx => hx.symm)
  | succ n ih =>
    filter_upwards [ih, C.count_vertical_iter n 0 1,
      C.count_split (a := 0) (b := (n : ℝ)) (c := n+1) n.cast_nonneg (by linarith)] with x hx hv hs
    simpa only [Finset.sum_range_succ, hx, hv, add_zero, Nat.cast_succ] using hs.symm

theorem verticalMean_eq (n : ℕ) : ∀ᵐ x ∂μ,
    birkhoffAverage ℝ ty (C.count 0 1) n x = C.count 0 n x / n := by
  filter_upwards [C.sum_vertical n] with x hx
  change (n : ℝ)⁻¹ * _ = _
  rw [birkhoffSum, hx, div_eq_inv_mul]

/-- The two endpoint strips each have width two. Their *counts* need not be
bounded. This is the unnormalized estimate, with the charges in the old lab. -/
theorem horizontal_endpoints {n : ℕ} (hn : 2 ≤ n) : ∀ᵐ x ∂μ,
    |C.count 0 n (tx x) - C.count 0 n x| ≤ C.count (-1) 1 (ty^[n] x) + C.count (-1) 1 x := by
  have h : (1 : ℝ) ≤ n - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have hs := C.count_sandwich 0 (n : ℝ)
  simp only [zero_add, zero_sub] at hs
  filter_upwards [hs, C.count_mono (Set.Ico_subset_Ico (a₁ := 1) (a₂ := 0) (b₁ := (n:ℝ)-1) (b₂ := n)
      (by norm_num) (by linarith)), C.count_mono (Set.Ico_subset_Ico (a₁ := 0) (a₂ := (-1))
      (b₁ := (n:ℝ)) (b₂ := n+1) (by norm_num) (by linarith)),
    C.count_split (a := -1) (b := 1) (c := (n:ℝ)+1) (by norm_num) (by linarith),
    C.count_split h (c := (n:ℝ)+1) (by linarith), C.count_vertical_iter n (-1) 1] with x hx hlo hhi h₁ h₂ hv
  rw [hv, ← sub_eq_add_neg]
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

/-- Only **joint** ergodicity is needed to identify the vertical mean.
The horizontal endpoint error after division by `n` is `o(1)` in L¹. -/
theorem tendsto_origin [IsProbabilityMeasure μ] (h : PairErgodic tx ty μ) :
    Tendsto (fun n : ℕ => ∫ x, |C.count 0 n x / n - C.mean| ∂μ) atTop (𝓝 0) := by
  have ho := C.verticalMean_eq
  have hm := h.tendsto_verticalMean_of_endpoints (C.integrable_count 0 1) (C.integrable_count (-1) 1) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    filter_upwards [ho n, h.time.quasiMeasurePreserving.tendsto_ae (ho n), C.horizontal_endpoints hn] with x hx ht he
    rw [hx, show birkhoffAverage ℝ ty (C.count 0 1) n (tx x) = _ from ht, ← sub_div, abs_div,
      abs_of_nonneg (show (0 : ℝ) ≤ n from n.cast_nonneg)]
    exact div_le_div_of_nonneg_right (he.trans (add_le_add (le_abs_self _) (le_abs_self _))) n.cast_nonneg)
  exact hm.congr fun n => integral_congr_ae ((ho n).mono fun x hx => by rw [hx]; rfl)

end StripCounts
end
end E101.Stationary
