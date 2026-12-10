import Submission.Local
import Submission.Height

/-!
# Large contributions at a prime have few neighbors

On pairs of neighbors giving a large valuation in their sums with `x`, the
same prime instead gives a large valuation in the *difference*. This negative
contribution has to be compensated by the local budgets at the other primes.
-/

namespace Erdos126

private noncomputable def score (p a b : ℕ) : ℝ :=
  ((E p a b : ℝ) - (D p a b : ℝ)) * Real.log p

/-- On every off-diagonal pair, the total score is nonnegative: the entire
reduced sum is supported on `S`, and exceeds the reduced difference. -/
private theorem total_nonneg (B S : Finset ℕ) (hB : ∀ a ∈ B, 0 < a)
    (hs : ∀ z ∈ B.offDiag, (ht z.1 z.2).primeFactors ⊆ S) :
    0 ≤ ∑ p ∈ S, ∑ z ∈ B.offDiag, score p z.1 z.2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro z hz
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
  have h := dt_pos (hB _ ha) (hB _ hb) hab
  simp only [score, sub_mul, Finset.sum_sub_distrib, E, D]
  rw [log_fac_eq _ (ht_pos (hB _ ha) (hB _ hb)) (hs _ hz), sub_nonneg]
  exact (log_fac_le S h).trans (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast dt_le_ht z.1 z.2))

private noncomputable def largeAt (A : Finset ℕ) (K s x p : ℕ) : Finset ℕ :=
  A.filter fun b ↦ Real.log K < (4 * (s : ℝ)) *
    (((E p x b : ℝ) - ((2 : ℕ).factorization p : ℝ)) * Real.log p)

private theorem prime_neighbors (A S : Finset ℕ) {K x p : ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q) (hp : p ∈ S)
    (hA : ∀ a ∈ A, 0 < a) (hx : x ∈ A)
    (hs : ∀ a ∈ A, ∀ b ∈ A, (ht a b).primeFactors ⊆ S)
    (hK : 1 < K) (hht : ∀ a ∈ A, ∀ b ∈ A, ht a b ≤ K) :
    (largeAt A K S.card x p).card ≤ 4 * S.card ^ 2 + 1 := by
  classical
  let B := largeAt A K S.card x p
  change B.card ≤ _
  have hsub : B ⊆ A := Finset.filter_subset _ _
  have hB (b) (hb : b ∈ B) : 0 < b := hA _ (hsub hb)
  let L := Real.log K
  let T := 4 * (S.card : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hK)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hlp := Real.log_natCast_nonneg p
  let v := (2 : ℕ).factorization p
  -- Every two members of B have the same code at the minimum of their large levels.
  have neg_score (z : ℕ × ℕ) (hz : z ∈ B.offDiag) : T * score p z.1 z.2 ≤ -L := by
    obtain ⟨hb, hc, hbc⟩ := Finset.mem_offDiag.mp hz
    let m := min (E p x z.1) (E p x z.2)
    have hm : L < T * (((m : ℝ) - v) * Real.log p) := by
      rcases le_total (E p x z.1) (E p x z.2) with h | h
      · dsimp only [m]; rw [min_eq_left h]; exact (Finset.mem_filter.mp hb).2
      · dsimp only [m]; rw [min_eq_right h]; exact (Finset.mem_filter.mp hc).2
    have hvm : v < m := by
      by_contra! hle
      have hh : (m : ℝ) ≤ v := by exact_mod_cast hle
      have hn := mul_nonpos_of_nonneg_of_nonpos hT
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hlp)
      linarith only [hn, hL, hm]
    obtain ⟨hd, he⟩ := three_val (hS p hp) (hA x hx) (hB _ hb) (hB _ hc) hbc hvm
    have h1 : (E p z.1 z.2 : ℝ) ≤ v := by exact_mod_cast he
    have h2 : (m : ℝ) ≤ D p z.1 z.2 := by exact_mod_cast hd
    have h3 : score p z.1 z.2 ≤ -(((m : ℝ) - v) * Real.log p) := by
      dsimp only [score]
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [h1,h2]) hlp
    have HH := mul_le_mul_of_nonneg_left h3 hT
    rw [mul_neg] at HH
    linarith only [hm, HH]
  let tot (q : ℕ) := ∑ z ∈ B.offDiag, score q z.1 z.2
  have hneg : T * tot p ≤ -((B.offDiag.card : ℝ) * L) := calc
    _ = ∑ z ∈ B.offDiag, T * score p z.1 z.2 := Finset.mul_sum ..
    _ ≤ ∑ _z ∈ B.offDiag, -L := Finset.sum_le_sum neg_score
    _ = _ := by simp
  -- The other primes have total positive budget at most |S||B| log K.
  have hrest : (∑ q ∈ S.erase p, tot q) ≤ (S.card : ℝ) * (B.card * L) := calc
    _ ≤ ∑ _q ∈ S.erase p, (B.card : ℝ) * L := by
      apply Finset.sum_le_sum
      intro q hq
      apply local_budget B (hS q (Finset.mem_of_mem_erase hq)) (by omega : 0 < K) hB
      intro z hz
      obtain ⟨ha, hb, _⟩ := Finset.mem_offDiag.mp hz
      exact hht _ (hsub ha) _ (hsub hb)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le (s := S) (a := p))
        (mul_nonneg (Nat.cast_nonneg _) hL.le)
  have hzero : 0 ≤ ∑ q ∈ S, tot q := by
    apply total_nonneg B S hB
    intro z hz
    obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hz
    exact hs _ (hsub ha) _ (hsub hb)
  rw [← S.sum_erase_add tot hp] at hzero
  have htot : -tot p ≤ (S.card : ℝ) * (B.card * L) := by linarith only [hzero, hrest]
  have htotal := mul_le_mul_of_nonneg_left htot hT
  rw [mul_neg] at htotal
  have hoff : (B.offDiag.card : ℝ) * L ≤ ((B.card : ℝ) * (4 * S.card ^ 2)) * L := calc
    _ ≤ -(T * tot p) := by linarith only [hneg]
    _ ≤ T * ((S.card : ℝ) * (B.card * L)) := htotal
    _ = _ := by dsimp [T]; ring
  have hh : B.offDiag.card ≤ B.card * (4 * S.card ^ 2) := by
    exact_mod_cast le_of_mul_le_mul_right hoff hL
  have heq : B.offDiag.card = B.card * (B.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub, mul_one]
  rw [heq] at hh
  by_cases h : B.card = 0
  · omega
  · have := Nat.le_of_mul_le_mul_left hh (Nat.pos_of_ne_zero h)
    omega

/-- All but polynomially many points have small log-height relative to a fixed point. -/
theorem far_bound (A S : Finset ℕ) {K x : ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hs0 : S.Nonempty) (hA : ∀ a ∈ A, 0 < a) (hx : x ∈ A)
    (hs : ∀ a ∈ A, ∀ b ∈ A, (ht a b).primeFactors ⊆ S)
    (hK : 1 < K) (hht : ∀ a ∈ A, ∀ b ∈ A, ht a b ≤ K) :
    (A.filter fun b ↦ Real.log K < 4 * (Real.log (ht x b) - Real.log 2)).card ≤
      S.card * (4 * S.card ^ 2 + 1) := by
  classical
  let B := largeAt A K S.card x
  refine (Finset.card_le_card (t := S.biUnion B) ?_).trans
    (Finset.card_biUnion_le_card_mul S B _ fun p hp ↦
      prime_neighbors A S hS hp hA hx hs hK hht)
  intro b hb
  obtain ⟨hb, hfar⟩ := Finset.mem_filter.mp hb
  by_contra hn
  have hall (p) (hp : p ∈ S) :
      (4 * (S.card : ℝ)) * (((E p x b : ℝ) - ((2 : ℕ).factorization p : ℝ)) * Real.log p) ≤
      Real.log K := by
    by_contra! hgt
    exact hn (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hb, hgt⟩⟩)
  have hsum := Finset.sum_le_sum hall
  simp only [← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, E] at hsum
  rw [log_fac_eq _ (ht_pos (hA x hx) (hA b hb)) (hs x hx b hb)] at hsum
  have hv := log_fac_le S (u := 2) (by decide)
  have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs0
  have hle : (S.card : ℝ) * (4 * (Real.log (ht x b) - Real.log 2)) ≤ S.card * Real.log K := calc
    _ ≤ (S.card : ℝ) * (4 * (Real.log (ht x b) -
        ∑ p ∈ S, ((2 : ℕ).factorization p : ℝ) * Real.log p)) := by
      gcongr
      simpa only [Nat.cast_ofNat] using hv
    _ = (4 * (S.card : ℝ)) * (Real.log (ht x b) -
        ∑ p ∈ S, ((2 : ℕ).factorization p : ℝ) * Real.log p) := by ring
    _ ≤ _ := hsum
  exact hfar.not_ge (le_of_mul_le_mul_left hle hcard)

end Erdos126
