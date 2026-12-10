import Submission.Triangular
import Submission.UniformGuard
import Submission.WeightLimit
import Submission.Digits
import Submission.SmallPack

/-! Transfer from a guarded rational section to an integer row and then to
a subset-sum set. The dyadic radix may be chosen separately for each pack. -/
namespace DSS

open Matrix Filter

private theorem set_from_pack {n : ℕ} (P : Pack (Fin (n+1))) (hp : P.p = Fin.last n) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧
      (N : ℝ) < (2 * (P.cost : ℝ)) * 2 ^ A.card := by
  obtain ⟨h, U, V, H, hh, hUV, hVU, heq, hH⟩ := triangular_frame P hp
  obtain ⟨c, hc⟩ := perturbed_guard P hp h hh V H heq
  obtain ⟨k, hk, hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (weight_bound P hp h hh V H heq c)).exists
  obtain ⟨w, hw, hker⟩ := perturb_decoder V U hVU hUV H hH (factor h c k)
  have guard (z : Fin (n+1) → ℤ) (hs : ∀ i, |z i| < (2:ℤ)^k) (hz : (∑ i, w i * z i) = 0) :
      z = 0 := by
    obtain ⟨v, rfl⟩ := hker z hz
    simp [hc k v hs]
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => (w i).natAbs)
  let N := 2^k * (w i).natAbs
  have hN (j) : 2^(k-1) * (w j).natAbs ≤ N := by
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1)) (hi j)
  obtain ⟨A, hcard, hsub, hinj⟩ := digit_set hk w guard N hN
  have hne : N ≠ 0 := by
    have hpos : 0 < A.card := by rw [hcard]; exact Nat.mul_pos (Nat.succ_pos _) hk
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (hsub ha)
    omega
  refine ⟨N, A, hne, hsub, hinj, ?_⟩
  have hwi : w i = minorWeight V H (factor h c k) i := hw i
  calc
    (N : ℝ) = (2 : ℝ)^k * |(w i : ℝ)| := by simp [N]
    _ < (2 : ℝ)^k * ((2 * (P.cost : ℝ)) * ((2 : ℝ)^k)^n) :=
      mul_lt_mul_of_pos_left (hwi.symm ▸ hb i) (by positivity)
    _ = (2 * (P.cost : ℝ)) * 2^A.card := by
      rw [hcard, Nat.mul_comm (n+1) k, pow_mul, pow_succ]
      ring

/-- There is no positive lower bound on `N / 2 ^ A.card` for sum-distinct sets. -/
theorem small_sets (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ (N : ℝ) < C * 2 ^ A.card := by
  obtain ⟨n, P, hp, hsmall⟩ := small_pack (C/2) (by positivity)
  obtain ⟨N, A, hn, ha, hi, h⟩ := set_from_pack P hp
  exact ⟨N, A, hn, ha, hi, h.trans (mul_lt_mul_of_pos_right (by linarith) (by positivity))⟩

end DSS
