import Submission.Heavy
import Submission.Height

/-! # Covering the far neighbors by heavy-prime classes -/

namespace Erdos126

/-- The reduced sum of each far neighbor has at least one prime whose weight,
scaled by `4 * S.card`, is at least the logarithmic diameter. -/
private theorem exists_heavy_prime {S : Finset ℕ} {a b M : ℕ}
    (hM : 16 ≤ M) (hfar : M ≤ (redPlus a b)^2)
    (hsupp : (redPlus a b).primeFactors ⊆ S) :
    ∃ p ∈ S, Real.log M ≤ (4 * (S.card : ℝ)) * weight p a b := by
  have hM' : (2 : ℝ) ^ 4 ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4) hM'
  rw [Real.log_pow] at hlog₂
  have hMpos : 0 < M := by omega
  have hlogFar := Real.log_le_log (Nat.cast_pos.mpr hMpos)
    (show (M : ℝ) ≤ (redPlus a b : ℝ)^2 by exact_mod_cast hfar)
  rw [Real.log_pow] at hlogFar
  have htotal := log_redPlus_sub_log_two_le_sum_weight hsupp
  have hscaled : Real.log M ≤ 4 * ∑ q ∈ S, weight q a b := by
    norm_num at hlog₂ hlogFar
    linarith
  have hlogpos : 0 < Real.log M := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hne : S.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hscaled
    linarith
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun q => weight q a b) hne
  have hsum : ∑ q ∈ S, weight q a b ≤ (S.card : ℝ) * weight p a b := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hmax
  exact ⟨p, hp, by linarith⟩

/-- A polynomial bound for any set (including a possible zero). Here `s` is
the number of distinct primes in the off-diagonal sum product. -/
theorem card_le_eleven_cube (A : Finset ℕ) (hA : 257 ≤ A.card) :
    A.card ≤ 11 * (sumPrimes A).card ^ 3 := by
  classical
  let P := A.erase 0
  let S := sumPrimes A
  have hPA : P ⊆ A := Finset.erase_subset ..
  have hcard : A.card ≤ P.card + 1 := by
    change A.card ≤ (A.erase 0).card + 1
    rw [Finset.card_erase_eq_ite]
    split <;> omega
  have hpos (x : ℕ) (hx : x ∈ P) : 0 < x := Nat.pos_of_ne_zero (Finset.mem_erase.mp hx).1
  obtain ⟨M, a, ha, B, hM, hBP, hne, hbig, hmax, hfar⟩ :=
    exists_far_anchor P hpos (by omega)
  let C (q : ℕ) := B.filter fun b => Real.log M ≤ (4 * (S.card : ℝ)) * weight q a b
  have hcover : B ⊆ S.biUnion C := by
    intro b hb
    obtain ⟨q, hq, hheavy⟩ := exists_heavy_prime hM (hfar b hb)
      (redPlus_primeFactors_subset_sumPrimes (hPA ha) (hPA (hBP hb)) (hne b hb).symm)
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hb, hheavy⟩⟩
  have hclass (q : ℕ) (hq : q ∈ S) : (C q).card ≤ 1 + 4 * S.card ^ 2 := by
    have hsub : C q ⊆ P := (Finset.filter_subset ..).trans hBP
    refine card_heavy_le (fun x hx => hpos x (hsub hx)) (hpos a ha)
      (fun _ => prime_of_mem_sumPrimes) ?_ ?_ hq (show 1 < M by omega) ?_
    · intro x hx y hy hxy
      exact redPlus_primeFactors_subset_sumPrimes (hPA (hsub hx)) (hPA (hsub hy)) hxy
    · exact fun x hx y hy => hmax x (hsub hx) y (hsub hy)
    · exact fun b hb => (Finset.mem_filter.mp hb).2
  have hB := (Finset.card_le_card hcover).trans
    (Finset.card_biUnion_le_card_mul S C (1 + 4 * S.card ^ 2) hclass)
  change A.card ≤ 11 * S.card ^ 3
  have hN : A.card ≤ 1 + 2 * (S.card * (1 + 4 * S.card ^ 2)) := by omega
  have hs : 1 ≤ S.card := by
    by_contra! hh
    have hz : S.card = 0 := by omega
    simp [hz] at hN
    omega
  have hs3 : S.card ≤ S.card ^ 3 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < S.card) (show 1 ≤ 3 by decide))
  exact hN.trans (by nlinarith)

end Erdos126
