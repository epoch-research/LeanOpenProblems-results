import Submission.HaarDefs

/-! # A lower bound on the density of active leaves -/

namespace HaarCube

private theorem sum_scores_succ (b : ℕ) (f : ℤ → ℤ) :
    (∑ j : Ix (b + 1), f (score (b + 1) j)) =
      ∑ j : Ix b, (f (score b j + 1) + f (score b j - 1)) := by
  rw [Finset.sum_add_distrib]
  exact Fintype.sum_sum_type (fun j : Ix (b + 1) => f (score (b + 1) j))

/-- Reversing every sign preserves the sum of any function of the score. -/
private theorem sum_scores_neg (b : ℕ) (f : ℤ → ℤ) :
    (∑ j : Ix b, f (-score b j)) = ∑ j : Ix b, f (score b j) := by
  induction b generalizing f with
  | zero => simp [score]
  | succ b ih =>
    rw [sum_scores_succ b (fun s => f (-s)), sum_scores_succ b f,
      ← ih (fun s => f (s + 1) + f (s - 1))]
    apply Finset.sum_congr rfl
    intro j _
    simp [sub_eq_add_neg, add_comm]

/-- Pairing the two children cancels the odd powers in each expansion. -/
private theorem score_moments (b : ℕ) :
    (∑ j : Ix b, score b j ^ 2) = (Fintype.card (Ix b) : ℤ) * b ∧
    (∑ j : Ix b, score b j ^ 4) = (Fintype.card (Ix b) : ℤ) * (3 * (b : ℤ) ^ 2 - 2 * b) := by
  induction b with
  | zero => simp [score]
  | succ b ih =>
    have hc : Fintype.card (Ix (b + 1)) = Fintype.card (Ix b) + Fintype.card (Ix b) :=
      Fintype.card_sum
    have step₂ (s : ℤ) : (s + 1) ^ 2 + (s - 1) ^ 2 = 2 * s ^ 2 + 2 := by ring
    have step₄ (s : ℤ) : (s + 1) ^ 4 + (s - 1) ^ 4 = 2 * s ^ 4 + 12 * s ^ 2 + 2 := by ring
    constructor
    · rw [sum_scores_succ b (· ^ 2), hc]
      simp [step₂, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1]
      ring
    · rw [sum_scores_succ b (· ^ 4), hc]
      simp [step₄, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, ih.2]
      ring

private def hit (d : ℕ) (s : ℤ) : ℤ := if s ≤ -(d : ℤ) then 1 else 0

/-- Off the two tails, `s² ≤ k`. On a tail use `0 ≤ (s² - 12k)²`.
This pointwise form of the second/fourth moment bound avoids square roots. -/
private theorem paired_bound (d : ℕ) (s : ℤ) :
    let k := (d : ℤ) ^ 2
    24 * k * s ^ 2 ≤ s ^ 4 + 24 * k ^ 2 + 144 * k ^ 2 * (hit d s + hit d (-s)) := by
  intro k
  by_cases h : s ≤ -(d : ℤ) ∨ -s ≤ -(d : ℤ)
  · have hh : 1 ≤ hit d s + hit d (-s) := by
      unfold hit
      split_ifs <;> omega
    nlinarith only [sq_nonneg (s ^ 2 - 12 * k), sq_nonneg k,
      mul_le_mul_of_nonneg_left hh (sq_nonneg k)]
  · obtain ⟨hl, hr⟩ := not_or.mp h
    have hs : s ^ 2 ≤ k := sq_le_sq' (b := (d : ℤ)) (by omega) (by omega)
    simp only [hit, if_neg hl, if_neg hr, add_zero, mul_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (d : ℤ)), sq_nonneg (s ^ 2)]

/-- At depth `2 * d ^ 2`, at least one leaf out of every 24 has score at most `-d`. -/
theorem active_density (d : ℕ) :
    ∃ b : ℕ, (Fintype.card (Ix b) : ℝ) ≤ 24 * ((active b d).card : ℝ) := by
  by_cases hd : d = 0
  · subst d
    refine ⟨0, ?_⟩
    have hc : Fintype.card (Ix 0) = 1 := Fintype.card_unit
    norm_num [active, score, hc]
  let b := 2 * d ^ 2
  let k := (d : ℤ) ^ 2
  refine ⟨b, ?_⟩
  have hb : (b : ℤ) = 2 * k := by simp [b, k]
  have hk : 0 < k := by
    have : 0 < d := Nat.pos_of_ne_zero hd
    dsimp [k]
    positivity
  have hn : 0 ≤ (Fintype.card (Ix b) : ℤ) := by positivity
  obtain ⟨h₂, h₄⟩ := score_moments b
  have ha : (∑ j : Ix b, hit d (score b j)) = ((active b d).card : ℤ) := by
    simp [hit, active]
  -- Each of the two tail indicators sums to the cardinality of the active set.
  have ha' := (sum_scores_neg b (hit d)).trans ha
  have h : (∑ j : Ix b, 24 * k * score b j ^ 2) ≤
      ∑ j : Ix b, (score b j ^ 4 + 24 * k ^ 2 +
        144 * k ^ 2 * (hit d (score b j) + hit d (-score b j))) :=
    Finset.sum_le_sum fun j _ => paired_bound d (score b j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, h₂, h₄, ha, ha', hb] at h
  -- The second moment contributes `48 k²` per leaf on the left; the fourth
  -- moment and the constant term contribute at most `36 k²` on the right.
  have hfinal : (Fintype.card (Ix b) : ℤ) ≤ 24 * ((active b d).card : ℤ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < 12 * k ^ 2 by positivity)).mp
    nlinarith only [h, mul_nonneg hk.le hn]
  exact_mod_cast hfinal

end HaarCube
