import Submission.AuxDef
import Submission.PN

/-!
Prime counts used by the sieve. Specialize SW to the trivial modulus, and
compare prime counts with sums of logarithms. On dyadic blocks all logarithms
can be replaced by the logarithm of the lower endpoint with little relative loss.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

namespace PrEst

/-- Split the primes up to `b` at `a`; a prime at the cut belongs on the left. -/
lemma sum_pr_split (w : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ pr a b, w p) + ∑ p ∈ pr 0 a, w p = ∑ p ∈ pr 0 b, w p := by
  have hsub : pr 0 a ⊆ pr 0 b := by
    intro p hp
    obtain ⟨h, h0, h1⟩ := mem_pr.mp hp
    exact mem_pr.mpr ⟨h, h0, h1.trans hab⟩
  have he : pr a b = pr 0 b \ pr 0 a := by
    ext p
    rw [Finset.mem_sdiff, mem_pr, mem_pr, mem_pr]
    grind
  rw [he, sum_sdiff hsub]

lemma theta_estimate (A : ℕ) : ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ pr 0 x, log p) - x| ≤ x / (log x)^A := by
  filter_upwards [sw A 0] with x hs
  simpa [Nat.modEq_one] using hs 1 1 (by norm_num) (by simp) (Nat.coprime_one_left _)

private lemma theta_coarse : ∀ᶠ x : ℝ in atTop,
    |(∑ p ∈ pr 0 x, log p) - x| ≤ 0.001*x := by
  filter_upwards [theta_estimate 1, eventually_ge_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1000)] with x h hx hl
  rw [pow_one] at h
  apply h.trans
  rw [div_le_iff₀ (by linarith : 0 < log x)]
  nlinarith

private lemma sum_log_le_card {a x : ℝ} (ha : 0 ≤ a) :
    ∑ p ∈ pr a x, log p ≤ ((pr a x).card:ℝ) * log x := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp ↦
    log_le_log (ha.trans_lt (mem_pr.mp hp).2.1) (mem_pr.mp hp).2.2

end PrEst

open PrEst

theorem blocks : Blocks := by
  have h₂ : Tendsto (fun x : ℝ ↦ 2*x) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  filter_upwards [theta_coarse, h₂.eventually theta_coarse, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1000)] with x h1 h2 hx hl
  have he : (∑ p ∈ block x, log p) + ∑ p ∈ pr 0 x, log p = ∑ p ∈ pr 0 (2*x), log p :=
    sum_pr_split (fun p ↦ log p) hx.le (by linarith)
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  obtain ⟨h2l,h2u⟩ := abs_le.mp h2
  constructor
  · have hlog : log (2*x) ≤ 1.001 * log x := by
      rw [log_mul (by norm_num) hx.ne']
      linarith [log_two_lt_d9]
    have hub : ∑ p ∈ block x, log p ≤ ((block x).card:ℝ) * (1.001 * log x) :=
      (sum_log_le_card hx.le).trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    linarith only [hx, hub, he, h2l, h1u]
  · have hlb : ((block x).card:ℝ) * log x ≤ ∑ p ∈ block x, log p := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun p hp ↦ log_le_log hx (mem_pr.mp hp).2.1.le
    linarith only [hx, hlb, he, h2u, h1l]

/-- For the upper bound even the classical Chebyshev estimate suffices. -/
theorem pc : PC := by
  filter_upwards [theta_estimate 1, Chebyshev.eventually_primeCounting_le
    (show (0:ℝ) < 1/2 by norm_num), eventually_gt_atTop 1] with x hθ hub hx
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  constructor
  · rw [pow_one] at hθ
    have h : x - x / log x ≤ ((pr 0 x).card:ℝ) * log x := by
      apply le_trans _ (sum_log_le_card le_rfl)
      linarith [(abs_le.mp hθ).1]
    calc
      _ ≤ (x - x / log x) / log x := by field_simp; linarith
      _ ≤ _ := (div_le_iff₀ hl).mpr h
  · have he : pr 0 x = Nat.primesLE ⌊x⌋₊ := by
      ext p
      simp only [mem_pr, Nat.mem_primesLE, Nat.le_floor_iff hx0.le, Nat.cast_pos]
      exact ⟨fun h ↦ ⟨h.2.2, h.1⟩, fun h ↦ ⟨h.2, h.2.pos, h.1⟩⟩
    have hc : log 4 + 1/2 ≤ 2 := by
      rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
      linarith [log_two_lt_d9]
    rw [he, Nat.primesLE_card_eq_primeCounting]
    exact hub.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hx0.le) hl.le)

end E970
