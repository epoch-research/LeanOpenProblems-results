import FormalConjecturesUtil
import Submission.Residue

/-!
# Residue energy for distinct sums

The total energy may be summed over pairs, for an upper bound, or over prime
powers, for a lower bound on a single residue class.
-/

namespace Erdos126

open Finset

private noncomputable def pairLevel (m a b : ℕ) : ℝ :=
  (if a % m = b % m then 1 else 0) - (if m ∣ a + b then 1 else 0)

private noncomputable def pairEnergy (S : Finset ℕ) (L : ℕ → ℕ) (a b : ℕ) : ℝ :=
  ∑ q ∈ S, (∑ j ∈ Ioc 0 (L q), pairLevel (q ^ j) a b) * Real.log q

/-- Levels up to `k` count the valuation truncated at `k`. -/
private theorem count_dvd_levels {q n : ℕ} (hq : Nat.Prime q) (hn : n ≠ 0) (k : ℕ) :
    (∑ j ∈ Ioc 0 k, if q ^ j ∣ n then (1 : ℝ) else 0) = ↑(min k (n.factorization q)) := by
  have h : (Ioc 0 k).filter (· ≤ n.factorization q) = Ioc 0 (min k (n.factorization q)) := by
    ext j
    simp [and_assoc]
  simp_rw [hq.pow_dvd_iff_le_factorization hn]
  rw [sum_boole, h, Nat.card_Ioc, Nat.sub_zero]

private theorem sum_factorization_log_eq {n : ℕ} {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    (∑ q ∈ S, (n.factorization q : ℝ) * Real.log q) = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  refine (sum_subset hs ?_).symm
  intro q _ hq
  have hzero : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
  rw [hzero, Nat.cast_zero, zero_mul]

private theorem sum_factorization_log_le (n : ℕ) (S : Finset ℕ) :
    (∑ q ∈ S, (n.factorization q : ℝ) * Real.log q) ≤ Real.log n := calc
  _ ≤ ∑ q ∈ S ∪ n.primeFactors, (n.factorization q : ℝ) * Real.log q :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun q _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q))
  _ = _ := sum_factorization_log_eq subset_union_right

/-- Off the diagonal the match term is at most `log |a-b|`, while the sum
term, with the given support and exponent bounds, is exactly `log (a+b)`. -/
private theorem pairEnergy_offDiag {S : Finset ℕ} {L : ℕ → ℕ} {a b : ℕ}
    (hab : a ≠ b) (hprime : ∀ q ∈ S, Nat.Prime q) (hs : (a+b).primeFactors ⊆ S)
    (hL : ∀ q ∈ S, (a+b).factorization q ≤ L q) : pairEnergy S L a b ≤ 0 := by
  obtain ⟨t, ht, hts, hmod⟩ : ∃ t : ℕ, 0 < t ∧ t ≤ a + b ∧
      ∀ m : ℕ, a % m = b % m ↔ m ∣ t := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨b-a, by omega, by omega, fun _ ↦ Nat.modEq_iff_dvd' h.le⟩
    · exact ⟨a-b, by omega, by omega, fun _ ↦ eq_comm.trans (Nat.modEq_iff_dvd' h.le)⟩
  have hspos : a + b ≠ 0 := (ht.trans_le hts).ne'
  calc
    pairEnergy S L a b ≤ ∑ q ∈ S,
        ((t.factorization q : ℝ) * Real.log q - ((a+b).factorization q : ℝ) * Real.log q) := by
      unfold pairEnergy
      refine sum_le_sum fun q hq ↦ ?_
      simp_rw [pairLevel, hmod, sum_sub_distrib]
      rw [count_dvd_levels (hprime q hq) ht.ne', count_dvd_levels (hprime q hq) hspos,
        min_eq_right (hL q hq), sub_mul]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (min_le_right _ _)) (Real.log_natCast_nonneg q)) _
    _ = (∑ q ∈ S, (t.factorization q : ℝ) * Real.log q) - Real.log (a+b : ℕ) := by
      rw [sum_sub_distrib, sum_factorization_log_eq hs]
    _ ≤ Real.log t - Real.log (a+b : ℕ) := sub_le_sub_right (sum_factorization_log_le t S) _
    _ ≤ 0 := sub_nonpos.mpr (Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast hts))

private theorem pairEnergy_diag {S : Finset ℕ} {L : ℕ → ℕ} {D : ℝ} {a : ℕ}
    (ha : 0 < a) (hprime : ∀ q ∈ S, Nat.Prime q)
    (hdiag : ∀ q ∈ S, ((L q - (2*a).factorization q : ℕ) : ℝ) * Real.log q ≤ D) :
    pairEnergy S L a a ≤ (S.card : ℝ) * D := by
  calc
    pairEnergy S L a a ≤ ∑ _q ∈ S, D := by
      unfold pairEnergy
      refine sum_le_sum fun q hq ↦ ?_
      simp only [pairLevel, if_true, sum_sub_distrib, ← two_mul, sum_const, Nat.card_Ioc,
        Nat.sub_zero, nsmul_eq_mul, mul_one]
      rw [count_dvd_levels (hprime q hq) (by omega : 2*a ≠ 0), ← Nat.cast_sub (min_le_left _ _)]
      have h : L q - min (L q) ((2*a).factorization q) = L q - (2*a).factorization q := by omega
      simpa only [h] using hdiag q hq
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private noncomputable def totalEnergy (B S : Finset ℕ) (L : ℕ → ℕ) : ℝ :=
  ∑ q ∈ S, (∑ j ∈ Ioc 0 (L q), levelEnergy B (q ^ j)) * Real.log q

private theorem sum_levels_comm {B S : Finset ℕ} {L : ℕ → ℕ} (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ q ∈ S, ∑ j ∈ Ioc 0 (L q), ∑ a ∈ B, f q j a) =
      ∑ a ∈ B, ∑ q ∈ S, ∑ j ∈ Ioc 0 (L q), f q j a := calc
  _ = ∑ q ∈ S, ∑ a ∈ B, ∑ j ∈ Ioc 0 (L q), f q j a := sum_congr rfl fun _ _ ↦ sum_comm
  _ = _ := sum_comm

private theorem totalEnergy_eq_sum_pairs (B S : Finset ℕ) (L : ℕ → ℕ) :
    totalEnergy B S L = ∑ a ∈ B, ∑ b ∈ B, pairEnergy S L a b := by
  unfold totalEnergy pairEnergy
  change (∑ q ∈ S, (∑ j ∈ Ioc 0 (L q), ∑ a ∈ B, ∑ b ∈ B, pairLevel (q ^ j) a b) * Real.log q) = _
  simp_rw [sum_mul]
  rw [sum_levels_comm (fun q j a ↦ ∑ b ∈ B, pairLevel (q ^ j) a b * Real.log q)]
  exact sum_congr rfl fun a _ ↦ sum_levels_comm (fun q j b ↦ pairLevel (q ^ j) a b * Real.log q)

private theorem totalEnergy_upper (B S : Finset ℕ) (L : ℕ → ℕ) (D : ℝ)
    (hprime : ∀ q ∈ S, Nat.Prime q) (hpos : ∀ a ∈ B, 0 < a)
    (hsupp : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ S)
    (hL : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ q ∈ S, (a+b).factorization q ≤ L q)
    (hdiag : ∀ a ∈ B, ∀ q ∈ S, ((L q - (2*a).factorization q : ℕ) : ℝ) * Real.log q ≤ D) :
    totalEnergy B S L ≤ (B.card : ℝ) * ((S.card : ℝ) * D) := by
  rw [totalEnergy_eq_sum_pairs]
  calc
    _ ≤ ∑ _a ∈ B, (S.card : ℝ) * D := by
      refine sum_le_sum fun a ha ↦ ?_
      calc
        _ ≤ ∑ b ∈ B, if a = b then (S.card : ℝ) * D else 0 := by
          refine sum_le_sum fun b hb ↦ ?_
          split_ifs with hab
          · subst b
            exact pairEnergy_diag (hpos a ha) hprime (hdiag a ha)
          · exact pairEnergy_offDiag hab hprime (hsupp a ha b hb hab) (hL a ha b hb hab)
        _ = _ := by simp [ha]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- At every level strictly above the valuation of `2*x` and at most `d`,
all pairs match and none sum to zero modulo `p^j`. -/
private theorem totalEnergy_lower (B S : Finset ℕ) (L : ℕ → ℕ) (p d x : ℕ)
    (hp : p ∈ S) (hprime : ∀ q ∈ S, Nat.Prime q) (hx : 0 < x) (hdL : d ≤ L p)
    (hB : ∀ b ∈ B, p^d ∣ x+b) :
    (B.card : ℝ)^2 * ((d - (2*x).factorization p : ℕ) : ℝ) * Real.log p ≤ totalEnergy B S L := by
  let J := Ioc ((2*x).factorization p) d
  have full (j : ℕ) (hj : j ∈ J) : levelEnergy B (p^j) = (B.card : ℝ)^2 := by
    obtain ⟨hlt, hle⟩ := mem_Ioc.mp hj
    refine levelEnergy_ball B (p^j) x (pow_pos (hprime p hp).pos j) ?_ ?_
    · exact fun b hb ↦ (pow_dvd_pow p hle).trans (hB b hb)
    · exact fun h ↦ hlt.not_ge (((hprime p hp).pow_dvd_iff_le_factorization (by omega : 2*x ≠ 0)).mp h)
  have hlevels : (B.card : ℝ)^2 * ((d - (2*x).factorization p : ℕ) : ℝ) ≤
      ∑ j ∈ Ioc 0 (L p), levelEnergy B (p^j) := calc
    _ = ∑ _j ∈ J, (B.card : ℝ)^2 := by simp [J, nsmul_eq_mul, mul_comm]
    _ = ∑ j ∈ J, levelEnergy B (p^j) := sum_congr rfl fun j hj ↦ (full j hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le _) hdL)
      fun j _ _ ↦ levelEnergy_nonneg B (p^j) (pow_pos (hprime p hp).pos j)
  calc
    _ ≤ (∑ j ∈ Ioc 0 (L p), levelEnergy B (p^j)) * Real.log p :=
      mul_le_mul_of_nonneg_right hlevels (Real.log_natCast_nonneg p)
    _ ≤ totalEnergy B S L := by
      unfold totalEnergy
      apply single_le_sum _ hp
      exact fun q hq ↦ mul_nonneg (sum_nonneg fun j _ ↦
        levelEnergy_nonneg B (q^j) (pow_pos (hprime q hq).pos j)) (Real.log_natCast_nonneg q)

/-- A residue class on which all the sums `x+b` are divisible by `p^d` is
bounded in size by the diagonal energy budget. -/
theorem residue_bound (B S : Finset ℕ) (L : ℕ → ℕ) (D : ℝ) (p d x : ℕ)
    (hp : p ∈ S) (hprime : ∀ q ∈ S, Nat.Prime q)
    (hpos : ∀ a ∈ B, 0 < a)
    (hsupp : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a+b).primeFactors ⊆ S)
    (hL : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ q ∈ S, (a+b).factorization q ≤ L q)
    (hdiag : ∀ a ∈ B, ∀ q ∈ S, (((L q - (2*a).factorization q : ℕ) : ℝ) * Real.log q) ≤ D)
    (hx : 0 < x) (hdL : d ≤ L p)
    (hB : ∀ b ∈ B, p^d ∣ x+b) (hD : 0 ≤ D) :
    (B.card : ℝ) * ((d - (2*x).factorization p : ℕ) : ℝ) * Real.log p ≤ (S.card : ℝ) * D := by
  by_cases hcard : B.card = 0
  · simp only [hcard, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) hD
  have hcard_pos : 0 < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
  apply le_of_mul_le_mul_left _ hcard_pos
  calc
    _ = (B.card : ℝ)^2 * ((d - (2*x).factorization p : ℕ) : ℝ) * Real.log p := by ring
    _ ≤ totalEnergy B S L := totalEnergy_lower B S L p d x hp hprime hx hdL hB
    _ ≤ _ := totalEnergy_upper B S L D hprime hpos hsupp hL hdiag

end Erdos126
