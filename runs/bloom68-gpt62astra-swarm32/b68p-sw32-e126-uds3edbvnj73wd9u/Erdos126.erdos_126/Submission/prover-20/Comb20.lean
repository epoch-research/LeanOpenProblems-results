import FormalConjecturesUtil

/-! Opposite residue clusters and their cardinality. -/

namespace Erdos126

theorem bucket_boost31 {p k a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) (hk : (2*a).factorization p < k)
    (h₁ : p^k ∣ a + b) (h₂ : p^k ∣ a + c) :
    k ≤ (Nat.dist b c).factorization p ∧ (b+c).factorization p = (2*a).factorization p := by
  constructor
  · apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
    rcases le_total b c with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
    · rw [Nat.dist_eq_sub_of_le_right h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₁ h₂
  · have ha' : 2*a ≠ 0 := by positivity
    have hbc' : b+c ≠ 0 := by positivity
    have hsum : p^k ∣ 2*a + (b+c) := by
      simpa only [show 2*a + (b+c) = (a+b)+(a+c) by ring] using dvd_add h₁ h₂
    have hiff (j : ℕ) (hj : j ≤ k) : j ≤ (b+c).factorization p ↔ j ≤ (2*a).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hbc', ← hp.pow_dvd_iff_le_factorization ha']
      have hd := (pow_dvd_pow p hj).trans hsum
      exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd, fun h => (Nat.dvd_add_iff_right h).mpr hd⟩
    have hlo := (hiff _ hk.le).2 le_rfl
    have hhi := (hiff ((2*a).factorization p + 1) hk).not.mpr (Nat.not_succ_le_self _)
    omega

theorem opp_trans31 {p a b c : ℕ} {T : ℝ}
    (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ c)
    (hT : 0 < T)
    (h₁ : T ≤ ((a+b).factorization p - (2*a).factorization p : ℕ) * Real.log p)
    (h₂ : T ≤ ((a+c).factorization p - (2*a).factorization p : ℕ) * Real.log p) :
    T ≤ (((Nat.dist b c).factorization p : ℝ) - (b+c).factorization p) * Real.log p := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  have hk' : T ≤ (k - (2*a).factorization p : ℕ) * Real.log p := by
    dsimp only [k]
    rcases le_total ((a+b).factorization p) ((a+c).factorization p) with h|h
    · simpa only [min_eq_left h] using h₁
    · simpa only [min_eq_right h] using h₂
  have hk : (2*a).factorization p < k := by
    by_contra! h
    simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul] at hk'
    exact (not_lt_of_ge hk') hT
  obtain ⟨hd, hs⟩ := bucket_boost31 hp ha hb hne hk
    ((hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _))
    ((hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _))
  rw [hs]
  rw [Nat.cast_sub hk.le] at hk'
  exact hk'.trans <| mul_le_mul_of_nonneg_right (sub_le_sub_right (Nat.cast_le.mpr hd) _) (Real.log_natCast_nonneg _)

theorem aggregate_bucket6 {B S : Finset ℕ} {p : ℕ} {L T : ℝ} (K : ℕ × ℕ → ℕ → ℝ)
    (hp : p ∈ S) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hedge : ∀ z ∈ B.offDiag, ∑ q ∈ S, K z q ≤ 0)
    (hpedge : ∀ z ∈ B.offDiag, T ≤ K z p)
    (henergy : ∀ q ∈ S, q ≠ p → -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag, K z q) :
    (B.card : ℝ) * T ≤ T + S.card * L := by
  classical
  have hall : ∑ q ∈ S, ∑ z ∈ B.offDiag, K z q ≤ 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_nonpos hedge
  have hrem := Finset.sum_le_sum (s := S.erase p) (f := fun _ ↦ -(B.card : ℝ) * L)
    (g := fun q ↦ ∑ z ∈ B.offDiag, K z q)
    (fun q hq ↦ henergy q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1)
  have hkey := Finset.sum_le_sum hpedge
  simp only [Finset.sum_const, nsmul_eq_mul] at hrem hkey
  rw [← Finset.add_sum_erase S (fun q ↦ ∑ z ∈ B.offDiag, K z q) hp] at hall
  have hbr : (S.erase p).card ≤ S.card := Finset.card_le_card (Finset.erase_subset p S)
  have hneg : -(B.card : ℝ) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hL
  have hrem' := mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hbr : ((S.erase p).card:ℝ) ≤ S.card) hneg
  by_cases hz : B.card = 0
  · rw [hz]; simp only [Nat.cast_zero, zero_mul]; exact add_nonneg hT (mul_nonneg (Nat.cast_nonneg _) hL)
  have hB : (1:ℕ) ≤ B.card := Nat.one_le_iff_ne_zero.mpr hz
  have hcard := Nat.mul_le_mul_left B.card hB
  simp only [Nat.mul_one] at hcard
  rw [Finset.offDiag_card, Nat.cast_sub hcard, Nat.cast_mul] at hkey
  have hpos : 0 < (B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  nlinarith only [hall, hrem, hkey, hrem']

end Erdos126
