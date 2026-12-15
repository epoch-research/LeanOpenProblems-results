import Submission.PNDef
import Submission.Sieg
import Submission.PNZeroProd

/-!
# A zero-free strip for logarithmic moduli

For the characters not covered by the trigonometric argument (`PNZeroProd`),
we start at `s = 1`. There the lower bound comes from Siegel's theorem for
nonprincipal characters and the residue for the principal one. This handles
all characters of order dividing two at tiny heights.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open Complex DirichletCharacter Filter Topology Finset

namespace Zero
variable {T : ℝ} {k : ℕ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Charge a factor at most four for each missing Euler factor. -/
private lemma pole_lower (q : ℕ) [NeZero q] :
    1 / (4:ℝ)^q.primeFactors.card ≤ ‖pole (1 : DirichletCharacter ℂ q)‖ := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
  push_cast at he
  rw [pole, if_pos rfl, norm_div, norm_natCast, norm_natCast, he, mul_div_cancel_left₀ _ hq.ne',
    ← one_div_pow, ← prod_const]
  refine prod_le_prod (by intros; norm_num) fun p hp ↦ ?_
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hi := one_div_le_one_div_of_le (by norm_num) hp'
  rw [one_div] at hi
  linarith

/-- `RegBound` is stated off the pole; use continuity for a nonprincipal character. -/
private lemma H_one (r : Regular T k χ) (hn : χ ≠ 1) : r.H 1 = χ.LFunction 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (1:ℂ))
    ((r.H_diff 1 (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((χ.differentiableAt_LFunction 1 (.inr hn)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  have hp : ∀ᶠ z in 𝓝 (1:ℂ), 0 < z.re :=
    (continuous_re.tendsto 1).eventually (lt_mem_nhds (by simp : 0 < (1:ℂ).re))
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
  rw [r.H_eq hz hz', D, if_neg hn, one_mul]

/-- Absorb both subpower losses into a single power of `T`. The exponent
`1/(k+1)` leaves room for the constants even when `q` is as large as `T^k`. -/
lemma at_one (k : ℕ) : ∀ᶠ T : ℝ in atTop,
    ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ T^k → ∀ χ : DirichletCharacter ℂ q, χ^2 = 1 →
      ∀ r : Regular T k χ, 1/T ≤ ‖r.H 1‖ := by
  let a : ℝ := ((↑(k+1 : ℕ) : ℝ))⁻¹
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨c, hc, hS⟩ := siegel_bound a ha
  obtain ⟨K, _, hP⟩ := Siegel.prime_factor_loss ha
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop c⁻¹),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop K)] with T hT hc' hK'
  intro q _ hq χ hχ r
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hT₀ := zero_lt_one.trans_le hT
  have loss (B : ℝ) (hB : B ≤ T^a) : B * (q:ℝ)^a ≤ T := by
    calc
      _ ≤ T^a * (q:ℝ)^a := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = (T * (q:ℝ))^a := (Real.mul_rpow hT₀.le hq₀.le).symm
      _ ≤ (T^(k+1))^a := by
        apply Real.rpow_le_rpow (by positivity) _ ha.le
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left hq hT₀.le
      _ = T := by
        rw [← Real.rpow_natCast_mul hT₀.le]
        unfold a
        rw [mul_inv_cancel₀ (by positivity), Real.rpow_one]
  by_cases hn : χ = 1
  · subst χ
    have h : (4:ℝ)^q.primeFactors.card ≤ T := (hP _ (NeZero.pos q)).trans (loss K hK')
    have hh : r.H 1 = pole (1 : DirichletCharacter ℂ q) := by simp [Regular.H, D]
    rw [hh]
    exact (one_div_le_one_div_of_le (by positivity) h).trans (pole_lower q)
  · rw [H_one r hn]
    refine le_trans ?_ (hS q χ hn hχ)
    rw [div_le_div_iff₀ hT₀ (by positivity), one_mul]
    exact (inv_mul_le_iff₀ hc).mp (loss c⁻¹ hc')

lemma tiny_lower (r : Regular T k χ) (hT : 3 ≤ T) {s : ℂ} (hs : s ∈ band T k)
    (ht : |s.im| ≤ 1/T^8) (h₁ : 1/T ≤ ‖r.H 1‖) : weight χ s / T^100 ≤ ‖r.H s‖ := by
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  have hz : (1:ℂ) ∈ box T k := by
    constructor
    · rw [one_re, sub_self, abs_zero]; positivity
    · rw [one_im, abs_zero]; positivity
  have hd : ‖s - 1‖ ≤ 1/T^7 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, one_re, sub_im, one_im, sub_zero]
    have hr := hs.1.trans (inv_antitone hT₁ (show 8 ≤ 100 by decide))
    exact (add_le_add hr ht).trans (double_div (by linarith : 2 ≤ T) 7 zero_le_one)
  have hd₁ := hd.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ hT₁))
  have hw : weight χ s ≤ T := by
    unfold weight D
    split
    · linarith
    · rw [norm_one]; linarith
  apply r.transfer hT (band_box hT₁ hs) hz (n := 2) (by decide) (by rw [norm_sub_rev]; exact hd)
  refine le_trans ?_ h₁
  rw [div_le_div_iff₀ (by positivity) hT₀, one_mul, sq]
  exact mul_le_mul_of_nonneg_right hw hT₀.le

end Zero

/-- Uniform zero-free region and logarithmic derivative bound. -/
theorem zero_bound (hr : RegBound) : ZeroBound := by
  intro k
  filter_upwards [hr (k+1), Zero.at_one k, eventually_ge_atTop (3:ℝ)] with T hreg h₁ hT
  intro q _ hq χ
  have hT₁ : 1 ≤ T := by linarith
  have hq' := hq.trans (pow_le_pow_right₀ hT₁ (Nat.le_succ k))
  have hall : ∀ ψ : DirichletCharacter ℂ q, Nonempty (Zero.Regular T k ψ) := by
    intro ψ
    obtain ⟨F, he, hd, hb⟩ := hreg q hq' ψ
    exact ⟨⟨F, he, hd, fun s hs ↦ hb s hs.1 hs.2⟩⟩
  let r (ψ : DirichletCharacter ℂ q) := Classical.choice (hall ψ)
  refine ⟨(r χ).H, (r χ).H_eq_right, (r χ).H_diff, ?_⟩
  intro s hs
  apply (r χ).bounds hT (Zero.band_box hT₁ hs)
  by_cases h : χ^2 ≠ 1 ∨ 1/T^8 ≤ |s.im|
  · exact Zero.product_lower r hT hs h
  · push Not at h
    exact Zero.tiny_lower (r χ) hT hs h.2.le (h₁ q hq χ h.1 (r χ))

end E970.PN
