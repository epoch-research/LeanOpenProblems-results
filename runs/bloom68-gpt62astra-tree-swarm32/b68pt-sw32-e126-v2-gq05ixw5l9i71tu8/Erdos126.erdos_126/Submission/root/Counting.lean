import Submission.Base

/-! A covering estimate for points with large normalized sum against a common pivot. -/

namespace Erdos126

/-- A far point must be in a large-exponent class for at least one support prime. -/
private lemma exists_large_weight {S : Finset ℕ} {w : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hsum : L / 4 ≤ ∑ p ∈ S, w p) :
    ∃ p ∈ S, L ≤ 4 * (S.card : ℝ) * w p := by
  have hne : S.Nonempty := by
    by_contra! h
    rw [h] at hsum
    simp at hsum
    linarith
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image w hne
  refine ⟨p, hp, ?_⟩
  have h := Finset.sum_le_sum hmax
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  linarith

/-- A bound on the number of far points from the prime-power cluster estimate. -/
theorem count_far {B S : Finset ℕ} {M x : ℕ} (hM : 16 ≤ M)
    (hprime : ∀ p ∈ S, Nat.Prime p)
    (hlog : ∀ y ∈ B, Real.log (rs x y) =
      ∑ p ∈ S, ((rs x y).factorization p : ℝ) * Real.log p)
    (hfar : ∀ y ∈ B, Real.log M / 2 ≤ Real.log (rs x y))
    (hcluster : ∀ p ∈ S, ∀ k : ℕ, skip p < k →
      ((B.filter (fun y => p ^ k ∣ rs x y)).card : ℝ) * (↑(k - skip p) : ℝ) * Real.log p ≤
        (S.card : ℝ) * Real.log (2 * (M : ℝ))) : B.card ≤ 8 * S.card ^ 3 := by
  classical
  have hM' : 16 ≤ (M : ℝ) := by exact_mod_cast hM
  have hL : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog2 : 4 * Real.log 2 ≤ Real.log (M : ℝ) := by
    calc
      4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log M := Real.log_le_log (by norm_num) (by norm_num; exact hM)
  have htop : Real.log (2 * (M : ℝ)) ≤ 2 * Real.log M := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  let w (p y : ℕ) : ℝ := (↑((rs x y).factorization p - skip p) : ℝ) * Real.log p
  let C (p : ℕ) := B.filter (fun y => Real.log M ≤ 4 * (S.card : ℝ) * w p y)
  have hcovers : B ⊆ S.biUnion C := by
    intro y hy
    rw [Finset.mem_biUnion]
    have hval (p : ℕ) (hp : p ∈ S) :
        ((rs x y).factorization p : ℝ) * Real.log p ≤ w p y +
          (if p = 2 then Real.log 2 else 0) := by
      by_cases hp2 : p = 2
      · subst p
        have h : (rs x y).factorization 2 ≤ ((rs x y).factorization 2 - 1) + 1 := by omega
        have hv : ((rs x y).factorization 2 : ℝ) ≤ (↑((rs x y).factorization 2 - 1) : ℝ) + 1 := by
          exact_mod_cast h
        have := mul_le_mul_of_nonneg_right hv (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
        simpa [w, skip, add_mul] using this
      · simp [w, skip, hp2]
    have hsum := Finset.sum_le_sum hval
    rw [← hlog y hy, Finset.sum_add_distrib] at hsum
    have hbase : (∑ p ∈ S, if p = 2 then Real.log (2:ℝ) else 0) ≤ Real.log 2 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> simp [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    have hs : Real.log M / 4 ≤ ∑ p ∈ S, w p y := by linarith [hfar y hy]
    obtain ⟨p, hp, hw⟩ := exists_large_weight hL hs
    exact ⟨p, hp, Finset.mem_filter.mpr ⟨hy, hw⟩⟩
  have hsize (p : ℕ) (hp : p ∈ S) : (C p).card ≤ 8 * S.card ^ 2 := by
    rcases (C p).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨y, hy, hmin⟩ := (C p).exists_min_image (fun z => (rs x z).factorization p) h
    let k := (rs x y).factorization p
    have hw := (Finset.mem_filter.mp hy).2
    have hks : skip p < k := by
      by_contra! hks
      have hzero : w p y = 0 := by simp [w, show (rs x y).factorization p - skip p = 0 from Nat.sub_eq_zero_of_le hks]
      rw [hzero, mul_zero] at hw
      linarith
    have hsub : C p ⊆ B.filter (fun z => p^k ∣ rs x z) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
        Nat.pow_dvd_of_le_of_pow_dvd (hmin z hz) (Nat.ordProj_dvd _ _)⟩
    have hcast : ((C p).card : ℝ) ≤ ((B.filter (fun z => p ^ k ∣ rs x z)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hwp : 0 ≤ w p y := by
      have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hprime p hp).one_le)
      exact mul_nonneg (Nat.cast_nonneg _) hlogp
    have hc : ((C p).card : ℝ) * w p y ≤ (S.card : ℝ) * Real.log (2 * (M : ℝ)) := by
      refine (mul_le_mul_of_nonneg_right hcast hwp).trans ?_
      simpa only [w, k, mul_assoc] using hcluster p hp k hks
    have hbound : ((C p).card : ℝ) * Real.log M ≤ (8 * (S.card : ℝ)^2) * Real.log M := by
      calc
        ((C p).card : ℝ) * Real.log M ≤ (C p).card * (4 * S.card * w p y) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
        _ = (4 * S.card) * ((C p).card * w p y) := by ring
        _ ≤ (4 * S.card) * (S.card * Real.log (2 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ ≤ (4 * S.card) * (S.card * (2 * Real.log M)) := by gcongr
        _ = (8 * (S.card : ℝ)^2) * Real.log M := by ring
    exact_mod_cast le_of_mul_le_mul_right hbound hL
  calc
    B.card ≤ (S.biUnion C).card := Finset.card_le_card hcovers
    _ ≤ S.card * (8 * S.card ^ 2) := Finset.card_biUnion_le_card_mul S C _ hsize
    _ = 8 * S.card ^ 3 := by ring

end Erdos126
