import Submission.Base

/-! # A cardinality bound from deep prime-power divisibility -/

namespace Erdos126

/-- Summing over a set containing all prime factors recovers the full logarithm. -/
private theorem factor_sum_eq_log {S : Finset ℕ} {n : ℕ} (hs : n.primeFactors ⊆ S) :
    (∑ q ∈ S, (n.factorization q : ℝ) * Real.log (q : ℝ)) = Real.log (n : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (Finsupp.sum_of_support_subset n.factorization hs
    (fun q t : ℕ ↦ (t : ℝ) * Real.log (q : ℝ)) (by simp)).symm

private theorem factor_sum_le_log (S : Finset ℕ) (n : ℕ) :
    (∑ q ∈ S, (n.factorization q : ℝ) * Real.log (q : ℝ)) ≤ Real.log (n : ℝ) := by
  calc
    _ ≤ ∑ q ∈ S ∪ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun q _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
    _ = _ := factor_sum_eq_log Finset.subset_union_right

/-- Each ordered pair contributes at least the log of its sum minus the log of its distance. -/
private theorem total_mass_nonneg {B S : Finset ℕ} (hsupp : Supported B S) :
    0 ≤ ∑ q ∈ S, mass B q := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro z hz
  obtain ⟨hx, hy, hxy⟩ := Finset.mem_offDiag.mp hz
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [factor_sum_eq_log (hsupp z.1 hx z.2 hy hxy)]
  apply sub_nonneg.mpr
  refine (factor_sum_le_log S (Nat.dist z.1 z.2)).trans (Real.log_le_log ?_ ?_)
  · exact_mod_cast Nat.dist_pos_of_ne hxy
  · exact_mod_cast (show Nat.dist z.1 z.2 ≤ z.1 + z.2 by unfold Nat.dist; omega)

/-- The distance is divisible by the full prime power. The sum has exactly the valuation
of `2 * a`, since adding the two divisible quantities gives `2 * a + (x + y)`. -/
private theorem deep_pair_valuations {a p d x y : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hd : 0 < d) (hxpos : 0 < x) (hne : x ≠ y)
    (hx : p ^ ((2 * a).factorization p + d) ∣ a + x)
    (hy : p ^ ((2 * a).factorization p + d) ∣ a + y) :
    (x + y).factorization p = (2 * a).factorization p ∧
      (2 * a).factorization p + d ≤ (Nat.dist x y).factorization p := by
  let t := (2 * a).factorization p
  change (x + y).factorization p = t ∧ t + d ≤ (Nat.dist x y).factorization p
  have hbase : 2 * a ≠ 0 := by positivity
  have hsum : x + y ≠ 0 := by omega
  have hboth : p ^ (t + d) ∣ 2 * a + (x + y) := by
    rw [show 2 * a + (x + y) = (a + x) + (a + y) by omega]
    exact Nat.dvd_add hx hy
  constructor
  · apply le_antisymm
    · by_contra! h
      have hm : p ^ (t + 1) ∣ x + y :=
        (hp.pow_dvd_iff_le_factorization hsum).2 (Nat.succ_le_of_lt h)
      apply Nat.pow_succ_factorization_not_dvd hbase hp
      exact (Nat.dvd_add_iff_left hm).2 ((pow_dvd_pow p (by omega : t + 1 ≤ t + d)).trans hboth)
    · have ht : p ^ t ∣ 2 * a := (hp.pow_dvd_iff_le_factorization hbase).2 le_rfl
      apply (hp.pow_dvd_iff_le_factorization hsum).1
      exact (Nat.dvd_add_iff_right ht).2 ((pow_dvd_pow p (by omega : t ≤ t + d)).trans hboth)
  · apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').1
    rw [← Nat.dist_add_add_left a x y, Nat.dist]
    exact Nat.dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx)

private theorem deep_prime_mass {B : Finset ℕ} {a p d : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hd : 0 < d) (hpos : ∀ x ∈ B, 0 < x)
    (hdiv : ∀ x ∈ B, p ^ ((2 * a).factorization p + d) ∣ a + x) :
    mass B p ≤ -((B.offDiag.card : ℝ) * ((d : ℝ) * Real.log (p : ℝ))) := by
  unfold mass
  calc
    _ ≤ ∑ _z ∈ B.offDiag, -((d : ℝ) * Real.log (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hz
      obtain ⟨hs, hD⟩ := deep_pair_valuations hp ha hd (hpos _ hx) hne (hdiv _ hx) (hdiv _ hy)
      rw [hs, ← neg_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
      have hv : ((2 * a).factorization p : ℝ) + (d : ℝ) ≤ ((Nat.dist z.1 z.2).factorization p : ℝ) :=
        by exact_mod_cast hD
      linarith only [hv]
    _ = _ := by simp

/-- A residue class deeper than the valuation of twice the anchor cannot contain too many
entries: the negative mass at `p` must be paid for by all the other primes. -/
theorem deep_bound {B S : Finset ℕ} {a p H d K : ℕ} (hp : p.Prime) (hpS : p ∈ S)
    (hH : 2 ≤ H) (ha : 0 < a) (hd : 0 < d) (hpos : ∀ x ∈ B, 0 < x)
    (hdiv : ∀ x ∈ B, p ^ ((2*a).factorization p + d) ∣ a + x) (hsupp : Supported B S)
    (hmass : ∀ q ∈ S, mass B q ≤ (B.card : ℝ) * Real.log (2 * (H : ℝ)))
    (hK : Real.log (2 * (H : ℝ)) ≤ (K : ℝ) * (d : ℝ) * Real.log (p : ℝ)) :
    B.card ≤ 1 + K * S.card := by
  rcases le_or_gt B.card 1 with hsmall | hlarge
  · omega
  let n : ℝ := B.card
  let L := Real.log (2 * (H : ℝ))
  let D := (d : ℝ) * Real.log (p : ℝ)
  have hn : 0 < n := by
    change 0 < (B.card : ℝ)
    exact_mod_cast (show 0 < B.card by omega)
  have hL : 0 < L := by
    apply Real.log_pos
    have hHR : 2 ≤ (H : ℝ) := by exact_mod_cast hH
    linarith only [hHR]
  have hD : 0 < D := mul_pos (by exact_mod_cast hd) (Real.log_pos (by exact_mod_cast hp.one_lt))
  have hcard : (B.offDiag.card : ℝ) = n * (n - 1) := by
    simp only [n, Finset.offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul,
      Nat.cast_sub (show 1 ≤ B.card by omega), Nat.cast_one]
  have hpbound : mass B p ≤ -(n * (n - 1) * D) := by
    simpa only [hcard] using deep_prime_mass hp ha hd hpos hdiv
  have hrest : ∑ q ∈ S.erase p, mass B q ≤ (S.card : ℝ) * (n * L) := by
    calc
      _ ≤ ∑ _q ∈ S.erase p, n * L :=
        Finset.sum_le_sum fun q hq ↦ hmass q (Finset.mem_of_mem_erase hq)
      _ = ((S.erase p).card : ℝ) * (n * L) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.erase_subset p S)) (mul_nonneg hn.le hL.le)
  have htot := total_mass_nonneg hsupp
  rw [← Finset.sum_erase_add S (mass B) hpS] at htot
  have hK' : L ≤ (K : ℝ) * D := by simpa only [L, D, mul_assoc] using hK
  have hb : n - 1 ≤ (K : ℝ) * S.card := by
    apply (mul_le_mul_iff_right₀ (mul_pos hn hD)).mp
    calc
      n * D * (n - 1) = n * (n - 1) * D := by ring
      _ ≤ (S.card : ℝ) * (n * L) := by linarith only [hrest, hpbound, htot]
      _ ≤ (S.card : ℝ) * (n * ((K : ℝ) * D)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK' hn.le) (Nat.cast_nonneg _)
      _ = _ := by ring
  have h : (B.card : ℝ) ≤ 1 + (K : ℝ) * S.card := by change n ≤ _; linarith only [hb]
  exact_mod_cast h

end Erdos126
