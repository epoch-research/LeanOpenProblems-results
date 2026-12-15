import Submission.CoreThresholdRouting

/-!
# Numerical bounds for the compact reduction

The port bound is for the entire core. Together with the part count, it bounds both
how many core vertices survive the reduction and how much the crossing lift costs.
-/

namespace Erdos184.Compact

open CoreThreshold CoreThreshold.LocalRouting

variable {q c : ℝ}

lemma degree_budget (h : Budget q c) :
    (endpointCap q c : ℝ) + 2 * (visitCap q c : ℝ) ≤ lossScale q c / 8 := by
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h.degree_le

lemma endpoint_le_host_quarter (hq : 0 ≤ q) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (h : Budget q c) : (endpointCap q c : ℝ) ≤ hostMin q c / 4 := by
  have hp := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hc hc₁ (by decide : 2 ≤ (5 : ℕ))) hq
  have hdeg := degree_budget h
  have hT : 0 ≤ (visitCap q c : ℝ) := Nat.cast_nonneg _
  unfold lossScale at hdeg
  unfold hostMin
  linarith only [hdeg, hp, hT, show 0 ≤ q * c ^ 2 by positivity]

lemma portMass_le_half_host (hq : 0 ≤ q) (hc : 0 ≤ c) (hc₄ : c ≤ 1 / 4) :
    q * c ^ 90 ≤ hostMin q c / 2 := by
  have hc₁ := hc₄.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc
    q * c ^ 90 ≤ q * c ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc hc₁ (by decide : 3 ≤ (90 : ℕ))) hq
    _ = (q * c ^ 2) * c := by ring
    _ ≤ (q * c ^ 2) * (1 / 4) := mul_le_mul_of_nonneg_left hc₄ (by positivity)
    _ = hostMin q c / 2 := by unfold hostMin; ring

/-- The ports and the one retained center per part together use at most half the core. -/
lemma retained_overhead_le_half {m : ℝ} {p r : ℕ} (hq : 0 ≤ q) (hc : 0 < c)
    (hc₄ : c ≤ 1 / 4) (h : Budget q c) (hm : c * q ≤ m)
    (hp : (p : ℝ) ≤ q * c ^ 90) (hr : (r : ℝ) * c ≤ 2) :
    (p : ℝ) + (r : ℝ) ≤ m / 2 := by
  have hc₁ := hc₄.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hp' : (p : ℝ) ≤ m / 4 := calc
    (p : ℝ) ≤ hostMin q c / 2 := hp.trans (portMass_le_half_host hq hc.le hc₄)
    _ = (c * q / 4) * c := by unfold hostMin; ring
    _ ≤ (c * q / 4) * 1 := mul_le_mul_of_nonneg_left hc₁ (by positivity)
    _ ≤ m / 4 := by linarith only [hm]
  have hD : (1 : ℝ) ≤ (endpointCap q c : ℝ) := by
    exact_mod_cast (h.endpoint_pos : 1 ≤ endpointCap q c)
  have hhost := hD.trans (endpoint_le_host_quarter hq hc.le hc₁ h)
  have hr' : (r : ℝ) ≤ m / 4 := by
    apply le_of_mul_le_mul_right _ hc
    calc
      (r : ℝ) * c ≤ 2 := hr
      _ ≤ 2 * (hostMin q c / 4) := by linarith only [hhost]
      _ = (c * q / 4) * c := by unfold hostMin; ring
      _ ≤ (m / 4) * c := mul_le_mul_of_nonneg_right (by linarith only [hm]) hc.le
  linarith only [hp', hr']

/-- The sum of the per-part request charges is at most the core order. -/
lemma crossing_overhead_le {m : ℝ} {r : ℕ} (hq : 0 ≤ q) (hc : 0 ≤ c) (hc₄ : c ≤ 1 / 4)
    (h : Budget q c) (hm : c * q ≤ m) (hr : (r : ℝ) * c ≤ 2) :
    (r : ℝ) * (requestCap q c : ℝ) / (batchCap q c : ℝ) ≤ m := by
  have hM : (requestCap q c : ℝ) ≤ requestMass q c :=
    Nat.floor_le (by unfold requestMass; positivity)
  have hquot : (requestCap q c : ℝ) / (batchCap q c : ℝ) ≤ q * c ^ 90 :=
    (div_le_div_of_nonneg_right hM (Nat.cast_nonneg (batchCap q c))).trans h.port_quotient_le
  calc
    _ = (r : ℝ) * ((requestCap q c : ℝ) / (batchCap q c : ℝ)) := by ring
    _ ≤ (r : ℝ) * (hostMin q c / 2) :=
      mul_le_mul_of_nonneg_left (hquot.trans (portMass_le_half_host hq hc hc₄)) (Nat.cast_nonneg r)
    _ = ((r : ℝ) * c) * (c * q / 4) := by unfold hostMin; ring
    _ ≤ 2 * (c * q / 4) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ m := by linarith only [hm, show 0 ≤ c * q by positivity]

/-- Losing the allowed routing degree still leaves the core at the attachment threshold. -/
lemma attachment_add_loss_le (hq : 0 ≤ q) (hc : 0 ≤ c) (hc₁ : c ≤ 1) :
    attachment q c + lossScale q c / 8 ≤ c * q := by
  have hp (n : ℕ) (hn : 1 ≤ n) : q * c ^ n ≤ c * q := by
    simpa only [pow_one, mul_comm q c] using
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc hc₁ hn) hq
  rw [attachment_eq, lossScale]
  linarith only [hp 100 (by decide), hp 5 (by decide), show 0 ≤ c * q by positivity]

end Erdos184.Compact
