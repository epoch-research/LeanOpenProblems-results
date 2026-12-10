import Submission.PhaseBase

/-! Radius comparison local to a digit prefix. Higher quadratic places in
common must be cancelled before using a geometric bound. -/

namespace Erdos97.Counter.PhaseGapData

private theorem digit_le_one (a : Label) (j : I) : digit a j ≤ 1 := by
  cases a <;> simp only [digit] <;> split <;> decide

private theorem sum_Q (a : Label) : ∑ j, digit a j * (z j)^2 = Q a := by
  cases a with
  | inl i => simp [digit, Q, ite_mul]
  | inr e =>
    have hd (j : I) : digit (.inr e) j = digit (.inl (lo e)) j + digit (.inl (hi e)) j := by
      have hn : lo e ≠ hi e := ne_of_lt e.property
      by_cases hj : j = lo e <;> simp [digit, hj, hn]
    simp_rw [hd, add_mul]
    rw [Finset.sum_add_distrib]
    simp [digit, Q, ite_mul]

private def prefixSq (h : I) : ℕ := ∑ j : I, if j ≤ h then (z j)^2 else 0

private theorem prefix_geom : ∀ h : I, 100 * prefixSq h ≤ 101 * (z h)^2 := by decide

private theorem Q_le {a b : Label} {h : I} (higher : ∀ j, h < j → digit a j = digit b j) :
    Q a ≤ Q b + prefixSq h := by
  rw [← sum_Q a, ← sum_Q b, prefixSq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j ≤ h
  · rw [if_pos hj]
    refine le_trans ?_ (Nat.le_add_left ((z j)^2) _)
    simpa only [one_mul] using Nat.mul_le_mul_right ((z j)^2) (digit_le_one a j)
  · simp [hj, higher j (lt_of_not_ge hj)]

private theorem signature_close {a b : Label} {h : I} (higher : ∀ j, h < j → digit a j = digit b j) :
    |(Q a : ℝ) - Q b| ≤ 101 / 100 * (z h : ℝ)^2 := by
  have h₁ : (Q a : ℝ) ≤ Q b + (prefixSq h : ℝ) := by exact_mod_cast Q_le higher
  have h₂ : (Q b : ℝ) ≤ Q a + (prefixSq h : ℝ) := by
    exact_mod_cast Q_le (fun j hj => (higher j hj).symm)
  have hg : 100 * (prefixSq h : ℝ) ≤ 101 * (z h : ℝ)^2 := by exact_mod_cast prefix_geom h
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, hg]

private theorem same_constants {a b : Label} (hs : rich a = rich b) :
    baseRad a = baseRad b ∧ corr a = corr b := by
  cases a <;> cases b <;> simp [rich, baseRad, corr] at *

private theorem abs_corr (a : Label) : |corr a| = 3 / 32 := by
  cases a <;> norm_num [corr]

/-- The macro-radius and correction coefficient are shared within each bank.
The two seed errors and the differing low places bound the actual norm gap. -/
theorem radius_close (s : Seed) {a b : Label} (hside : rich a = rich b) {h : I}
    (higher : ∀ j, h < j → digit a j = digit b j) :
    |s.rad a - s.rad b| < 1 / 10 * (u * (z h : ℝ))^2 := by
  let δ (l : Label) := (s.rad l - baseRad l) / u^2 - corr l * (Q l : ℝ)
  have hd : |δ a - δ b| < 2 * err := calc
    _ ≤ |δ a| + |δ b| := abs_sub _ _
    _ < _ := by linarith only [show |δ a| < err from s.rad_est a, show |δ b| < err from s.rad_est b]
  obtain ⟨hb, hc⟩ := same_constants hside
  have hid : (s.rad a - s.rad b) / u^2 = (δ a - δ b) + corr b * ((Q a : ℝ) - Q b) := by
    dsimp only [δ]; rw [hb, hc]; ring
  have hcor : |corr b * ((Q a : ℝ) - Q b)| ≤ 3 / 32 * (101 / 100 * (z h : ℝ)^2) := by
    rw [abs_mul, abs_corr]
    exact mul_le_mul_of_nonneg_left (signature_close higher) (by norm_num)
  have hz : (1 : ℝ) ≤ (z h : ℝ)^2 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow h.val 1024 (by decide))
  have he : 2 * err < 1 / 1000 := by norm_num [err]
  have hr : |(s.rad a - s.rad b) / u^2| < 1 / 10 * (z h : ℝ)^2 := calc
    _ = _ := congrArg abs hid
    _ ≤ |δ a - δ b| + |corr b * ((Q a : ℝ) - Q b)| := abs_add_le _ _
    _ < _ := by linarith only [hd, hcor, hz, he]
  have hu : 0 < u^2 := by unfold u; positivity
  rw [abs_div, abs_of_pos hu, div_lt_iff₀ hu] at hr
  calc
    _ < 1 / 10 * (z h : ℝ)^2 * u^2 := hr
    _ = _ := by ring

end Erdos97.Counter.PhaseGapData
