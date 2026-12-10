import Submission.Anchors
import Submission.Cancellation
import Submission.Collision
import Submission.Normalize

/-!
# Polynomial bound in terms of the number of primes

Choose a point `x` far (in logarithmic height) from many of the normalized points.
Every such point has a large weight at some allowed prime. On the largest cluster
with one common witness prime, all pair differences gain more valuation than the
corresponding sums. The prime-power collision bound limits the size of that cluster.
-/

namespace Erdos126

private lemma large_part (Y S : Finset ℕ) (sne : S.Nonempty) (parts : ℕ → Finset ℕ)
    (h : ∀ z ∈ Y, ∃ p ∈ S, z ∈ parts p) : ∃ p ∈ S, Y.card ≤ S.card * (parts p).card := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image S (fun q => (parts q).card) sne
  refine ⟨p, hp, ?_⟩
  calc
    Y.card ≤ (S.biUnion parts).card := Finset.card_le_card fun z hz => Finset.mem_biUnion.mpr (h z hz)
    _ ≤ ∑ q ∈ S, (parts q).card := Finset.card_biUnion_le
    _ ≤ _ := S.sum_le_card_nsmul _ _ hmax

/-- Cancel the height in the collision bound: one cluster has cubic size at most. -/
private lemma cluster_card_bound {m k H : ℕ} (hk : 0 < k) (hH : 2 ≤ H)
    (h : ((m : ℝ) - 1) * (Real.log H / (4 * k * ((k : ℝ) + 1))) ≤
      k * Real.log (2 * (H : ℝ))) : m ≤ 17 * k ^ 3 := by
  let D : ℝ := 4 * k * ((k : ℝ) + 1)
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hD : 0 < D := by dsimp [D]; positivity
  have hH' : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hl : 0 < Real.log H := Real.log_pos (by linarith)
  have hlog : Real.log (2 * (H : ℝ)) ≤ 2 * Real.log H := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hH']
  have hcancel : ((m : ℝ) - 1) ≤ 2 * k * D := by
    apply (mul_le_mul_iff_left₀ hl).mp
    calc
      ((m : ℝ) - 1) * Real.log H = (((m : ℝ) - 1) * (Real.log H / D)) * D := by field_simp
      _ ≤ (k * (2 * Real.log H)) * D :=
        mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) hD.le
      _ = _ := by ring
  have hpoly : 2 * k * D ≤ 16 * (k : ℝ)^3 := calc
    _ = (8 * (k : ℝ)^2) * ((k : ℝ) + 1) := by dsimp [D]; ring
    _ ≤ (8 * (k : ℝ)^2) * (2 * k) := mul_le_mul_of_nonneg_left (by linarith only [hk']) (by positivity)
    _ = _ := by ring
  have hk3 : (1 : ℝ) ≤ (k : ℝ)^3 := one_le_pow₀ hk'
  have : (m : ℝ) ≤ 17 * (k : ℝ)^3 := by linarith only [hcancel.trans hpoly, hk3]
  exact_mod_cast this

private lemma primitive_bound (T S : Finset ℕ) (hm : 2 ≤ T.card) (hpos : ∀ z ∈ T, 0 < z)
    (hS : ∀ p ∈ S, Nat.Prime p) (hs : Supported T S) (hprim : ∀ p ∈ S, ∃ a ∈ T, ¬ p ∣ a) :
    T.card ≤ 34 * S.card ^ 4 := by
  classical
  obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hm
  have ha0 := hpos _ ha
  have hb0 := hpos _ hb
  have hSne : S.Nonempty := by
    obtain ⟨p, hpr, hdiv⟩ := Nat.exists_prime_and_dvd (by omega : a + b ≠ 1)
    exact ⟨p, hs _ ha _ hb hne (hpr.mem_primeFactors hdiv (by omega))⟩
  have hk := Finset.card_pos.mpr hSne
  let H := T.max' ⟨a, ha⟩
  have hle : ∀ z ∈ T, z ≤ H := fun z hz => T.le_max' z hz
  have hH : 2 ≤ H := by have := hle a ha; have := hle b hb; omega
  have hLH : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H from hH))
  obtain ⟨x, hx, Y, hYT, hY, hfar⟩ := far_anchors T S H hm (T.max'_mem _) hH
    (fun z hz => ⟨hpos _ hz, hle _ hz⟩) hS hs hprim
  let D : ℝ := 4 * S.card * ((S.card : ℝ) + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  let t := Real.log H / D
  have ht : 0 < t := div_pos hLH hD
  let parts (p : ℕ) := Y.filter fun z => t ≤ weight p x z
  have hcover (z : ℕ) (hz : z ∈ Y) : ∃ p ∈ S, z ∈ parts p := by
    obtain ⟨hne', hsep⟩ := hfar z hz
    obtain ⟨p, hp, hw⟩ := exists_weight S (hpos _ hx) (hpos _ (hYT hz)) hSne hS
      (hs x hx z (hYT hz) hne')
    refine ⟨p, hp, Finset.mem_filter.mpr ⟨hz, (div_le_iff₀ hD).mpr ?_⟩⟩
    calc
      Real.log H ≤ 2 * ((S.card : ℝ) + 1) * sep x z := hsep
      _ ≤ 2 * ((S.card : ℝ) + 1) * (2 * S.card * weight p x z) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = weight p x z * D := by dsimp [D]; ring
  obtain ⟨p, hp, hbig⟩ := large_part Y S hSne parts hcover
  let B := parts p
  have hBT : B ⊆ T := (Finset.filter_subset ..).trans hYT
  have hmB : 0 < B.card := by
    by_contra! hzero
    have he : (parts p).card = 0 := Nat.eq_zero_of_le_zero hzero
    rw [he, mul_zero] at hbig
    omega
  have hwB (b : ℕ) (hb : b ∈ B) : t ≤ weight p x b := (Finset.mem_filter.mp hb).2
  have hbudget := collision_budget B S H p t hmB (fun b hb => ⟨hpos _ (hBT hb), hle _ (hBT hb)⟩)
    hS (fun b hb c hc => hs b (hBT hb) c (hBT hc)) hp (fun b hb c hc hbc =>
      cluster_defect (hS p hp) (hpos _ hx) (hpos _ (hBT hb)) (hpos _ (hBT hc)) hbc ht (hwB _ hb) (hwB _ hc))
  have hB : B.card ≤ 17 * S.card ^ 3 := cluster_card_bound hk hH hbudget
  calc
    T.card ≤ 2 * Y.card := hY
    _ ≤ 2 * (S.card * B.card) := Nat.mul_le_mul_left 2 hbig
    _ ≤ 2 * (S.card * (17 * S.card ^ 3)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hB)
    _ = _ := by ring

/-- In particular, no `n`-point set with `n ≥ 3` can have fewer than `(n/35)^(1/4)`
primes in its pair-sum product. -/
theorem card_le_pairPrimes_pow (A : Finset ℕ) (hn : 3 ≤ A.card) : A.card ≤ 35 * (pairPrimes A).card ^ 4 := by
  obtain ⟨T, hm, hcard, hpos, hs, hprim⟩ := normalize_set A hn
  have hb := primitive_bound T (pairPrimes A) hm hpos (fun _ hp => Nat.prime_of_mem_primeFactors hp) hs hprim
  omega

end Erdos126
