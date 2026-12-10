import Submission.E66Bands
import Submission.E66Matching

/-! Uniform accuracy for the matching family: a union bound on distinct *key-pair sets*, not
on all the target integers. -/
noncomputable section
open MeasureTheory Filter E66Product Real Finset
open scoped Topology
namespace E66Certificate

lemma eventually_log_nat_pos : ∀ᶠ n : ℕ in atTop, 0 < log n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact log_pos (by exact_mod_cast (show 1 < n by omega))

lemma eventually_good_mass_lower (h : Host) (P : Parts h) {c : ℝ} (hc : 0 < c)
    (hb : Bounds h P c) : ∀ᶠ n : ℕ in atTop, c/2 * log n < h.mass n (P.good n) := by
  filter_upwards [hb.main_mass.eventually_const_lt (half_lt_self hc), eventually_log_nat_pos] with n hm hn
  exact (lt_div_iff₀ hn).mp hm

/-- Almost surely, for this tolerance, all sufficiently large targets have good relative error. -/
lemma ae_good_relative (h : Host) (P : Parts h) {c ε : ℝ} (hc : 0 < c) (hb : Bounds h P c)
    (hε : 0 < ε) (hε' : ε ≤ 1) : ∀ᵐ ω ∂keyLaw h.bias, ∀ᶠ n in atTop,
      |score h n (P.good n) ω - h.mass n (P.good n)| < ε * h.mass n (P.good n) := by
  let mass (s : Finset (ℕ × ℕ)) := ∑ e ∈ s, (h.bias e.1 : ℝ) * (h.bias e.2 : ℝ)
  let run (s : Finset (ℕ × ℕ)) (ω : Coins) := ∑ e ∈ s, keyQuery e.1 e.2 ω
  let prof (n : ℕ) := (P.good n).image (h.edge n)
  let fail (s : Finset (ℕ × ℕ)) := {ω | ε * mass s ≤ |run s ω - mass s|}
  have hmass (n : ℕ) : mass (prof n) = h.mass n (P.good n) :=
    sum_image (f := fun e ↦ (h.bias e.1 : ℝ) * (h.bias e.2 : ℝ)) (edge_injOn_good h P n)
  have hrun (n : ℕ) (ω : Coins) : run (prof n) ω = score h n (P.good n) ω :=
    sum_image (f := fun e ↦ keyQuery e.1 e.2 ω) (edge_injOn_good h P n)
  have hfail (n : ℕ) : fail (prof n) =
      {ω | ε * h.mass n (P.good n) ≤ |score h n (P.good n) ω - h.mass n (P.good n)|} := by
    ext ω; change (ε * mass (prof n) ≤ |run (prof n) ω - mass (prof n)|) ↔ _
    rw [hmass, hrun]; rfl
  let d := ε^2 * (c/2 * log 2) / 3
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hd : 0 < d := by dsimp [d]; positivity
  have hbound : ∀ᶠ t : ℕ in atTop, ∀ s ∈ profiles h P t,
      (keyLaw h.bias).real (fail s) ≤ 2 * exp (-d*t) := by
    filter_upwards [eventually_bands_iff.mpr (eventually_good_mass_lower h P hc hb)] with t ht
    intro s hs
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hs
    change (keyLaw h.bias).real (fail (prof n)) ≤ _
    rw [hfail]
    refine (measure_good_tail h P n hε.le hε').trans ?_
    have h₁ : (c/2 * log 2) * t ≤ h.mass n (P.good n) := calc
      _ = c/2 * (t * log 2) := by ring
      _ ≤ c/2 * log n := mul_le_mul_of_nonneg_left (band_log_le hn) (by positivity)
      _ ≤ _ := (ht n hn).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    dsimp only [d]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg ε)]
  have H := ae_avoid_unions (keyLaw h.bias) (profiles h P) (fun _ ↦ fail)
    (half_lt_self hd) (by norm_num : 0 ≤ (2:ℝ)) (hb.compressed (d/2) (half_pos hd)) hbound
  filter_upwards [H] with ω hω
  apply eventually_bands_iff.mp
  filter_upwards [hω] with t ht
  intro n hn
  have hx := ht (prof n) (mem_image.mpr ⟨n, hn, rfl⟩)
  rw [hfail] at hx
  exact lt_of_not_ge hx

/-- The matching contribution has the certified main mass, normalized by log, on almost every
single outcome of all the key coins. -/
theorem ae_tendsto_good (h : Host) (P : Parts h) {c : ℝ} (hc : 0 < c) (hb : Bounds h P c) :
    ∀ᵐ ω ∂keyLaw h.bias, Tendsto (fun n : ℕ ↦ score h n (P.good n) ω / log n) atTop (𝓝 c) := by
  let M (n : ℕ) := h.mass n (P.good n)
  have hp : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [eventually_good_mass_lower h P hc hb, eventually_log_nat_pos] with n hl hn
    exact lt_trans (mul_pos (half_pos hc) hn) hl
  have H : ∀ᵐ ω ∂keyLaw h.bias, Tendsto (fun n ↦ score h n (P.good n) ω / M n) atTop (𝓝 1) := by
    apply ae_tendsto_real
    intro ε hε hε'
    filter_upwards [ae_good_relative h P hc hb hε hε'] with ω hω
    filter_upwards [hω, hp] with n hn hp'
    rw [div_sub_one hp'.ne', abs_div, abs_of_pos hp']
    exact (div_lt_iff₀ hp').mpr hn
  filter_upwards [H] with ω Hω
  have Hlim := Hω.mul hb.main_mass
  rw [one_mul] at Hlim
  exact Hlim.congr' <| hp.mono fun n hn ↦ by dsimp [M] at *; field_simp

end E66Certificate
