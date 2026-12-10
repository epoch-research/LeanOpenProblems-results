import Mathlib

/-! # A weighted energy bound for a prime-power ball -/

namespace Erdos126

open Finset

/-- Agreement minus opposition at a single modulus. -/
private noncomputable def raw (m y z : ℕ) : ℝ :=
  (if m ∣ y.dist z then 1 else 0) - (if m ∣ y + z then 1 else 0)

private noncomputable def kernel (S : Finset ℕ) (cap : ℕ → ℕ) (y z : ℕ) : ℝ :=
  ∑ q ∈ S, (∑ j ∈ range (cap q), raw (q ^ (j + 1)) y z) * Real.log q

/-- For a nonzero number, the successful levels form an initial segment. -/
private theorem sum_levels_dvd {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) (c : ℕ) :
    (∑ j ∈ range c, if q ^ (j + 1) ∣ n then (1 : ℝ) else 0) =
      (min c (n.factorization q) : ℕ) := by
  have hf : (range c).filter (fun j ↦ q ^ (j + 1) ∣ n) = range (min c (n.factorization q)) := by
    ext j
    simp only [mem_filter, mem_range, hq.pow_dvd_iff_le_factorization hn, lt_min_iff]
    omega
  rw [sum_boole, hf, card_range]

private theorem sum_raw_diag {q y : ℕ} (hq : q.Prime) (hy : 0 < y) (c : ℕ) :
    (∑ j ∈ range c, raw (q ^ (j + 1)) y y) = ((c - (2 * y).factorization q : ℕ) : ℝ) := by
  have hn : 2 * y ≠ 0 := by omega
  simp only [raw, Nat.dist_self, dvd_zero, if_true, ← two_mul y, sum_sub_distrib,
    sum_levels_dvd hq hn, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sub (min_le_left c ((2 * y).factorization q))]
  congr 1
  omega

/-- If the prime set contains the support, the valuation sum is the full logarithm. -/
private theorem factor_log_eq {S : Finset ℕ} {n : ℕ} (hs : n.primeFactors ⊆ S) :
    ∑ q ∈ S, (n.factorization q : ℝ) * Real.log q = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  exact (Finsupp.sum_of_support_subset n.factorization (s := S) (by rwa [Nat.support_factorization])
    (fun q a ↦ (a : ℝ) * Real.log q) (by simp)).symm

private theorem factor_log_le (S : Finset ℕ) (n : ℕ) :
    ∑ q ∈ S, (n.factorization q : ℝ) * Real.log q ≤ Real.log n := by
  calc
    _ ≤ ∑ q ∈ S ∪ n.primeFactors, (n.factorization q : ℝ) * Real.log q :=
      sum_le_sum_of_subset_of_nonneg subset_union_left fun q _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)
    _ = _ := factor_log_eq subset_union_right

/-- Off the diagonal, difference levels can be missing, but no sum level is missing. -/
private theorem kernel_offDiag {S : Finset ℕ} {cap : ℕ → ℕ} {y z : ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (hyz : y ≠ z) (hs : (y + z).primeFactors ⊆ S)
    (hc : ∀ q ∈ S, (y + z).factorization q ≤ cap q) : kernel S cap y z ≤ 0 := by
  have hdiff := Nat.dist_pos_of_ne hyz
  have hsum : y + z ≠ 0 := by omega
  calc
    _ ≤ ∑ q ∈ S, (((y.dist z).factorization q : ℝ) * Real.log q -
          ((y + z).factorization q : ℝ) * Real.log q) := by
      apply sum_le_sum
      intro q hq
      rw [← sub_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg q)
      simp only [raw, sum_sub_distrib, sum_levels_dvd (hprime q hq) hdiff.ne',
        sum_levels_dvd (hprime q hq) hsum, min_eq_right (hc q hq)]
      exact sub_le_sub_right (by exact_mod_cast min_le_right (cap q) ((y.dist z).factorization q)) _
    _ ≤ Real.log (y.dist z) - Real.log (y + z : ℕ) := by
      rw [sum_sub_distrib, factor_log_eq hs]
      exact sub_le_sub_right (factor_log_le S (y.dist z)) _
    _ ≤ 0 := sub_nonpos.mpr (Real.log_le_log (by exact_mod_cast hdiff)
      (by exact_mod_cast (show y.dist z ≤ y + z by unfold Nat.dist; omega)))

private theorem kernel_diag {S : Finset ℕ} {cap : ℕ → ℕ} {L : ℝ} {y : ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (hy : 0 < y)
    (hd : ∀ q ∈ S, ((cap q - (2 * y).factorization q : ℕ) : ℝ) * Real.log q ≤ L) :
    kernel S cap y y ≤ S.card * L := by
  calc
    _ ≤ ∑ _q ∈ S, L := by
      apply sum_le_sum
      intro q hq
      rw [sum_raw_diag (hprime q hq) hy]
      exact hd q hq
    _ = _ := by simp [nsmul_eq_mul]

private theorem sum_kernel_le {S B : Finset ℕ} {cap : ℕ → ℕ} {L : ℝ}
    (hprime : ∀ q ∈ S, q.Prime) (hpos : ∀ y ∈ B, 0 < y)
    (hs : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → (y + z).primeFactors ⊆ S)
    (hc : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → ∀ q ∈ S, (y + z).factorization q ≤ cap q)
    (hd : ∀ y ∈ B, ∀ q ∈ S, ((cap q - (2 * y).factorization q : ℕ) : ℝ) * Real.log q ≤ L) :
    ∑ yz ∈ B ×ˢ B, kernel S cap yz.1 yz.2 ≤ B.card * (S.card * L) := by
  rw [sum_product']
  calc
    _ ≤ ∑ y ∈ B, ∑ z ∈ B, if y = z then (S.card : ℝ) * L else 0 := by
      apply sum_le_sum; intro y hy
      apply sum_le_sum; intro z hz
      split_ifs with h
      · subst z
        exact kernel_diag hprime (hpos y hy) (hd y hy)
      · exact kernel_offDiag hprime h (hs y hy z hz h) (hc y hy z hz h)
    _ = _ := by simp +contextual [sum_ite_eq, nsmul_eq_mul]

-- Regrouping by residue classes shows that each modulus has nonnegative total energy.
private theorem pairing_le_squares {R : Type*} [Fintype R] (c : R → ℕ) (e : R ≃ R) :
    ∑ r, c r * c (e r) ≤ ∑ r, (c r)^2 := by
  have h (r : R) : 2 * (c r * c (e r)) ≤ (c r)^2 + (c (e r))^2 := by
    zify; nlinarith [sq_nonneg ((c r : ℤ) - (c (e r) : ℤ))]
  have hs := sum_le_sum (s := univ) (fun r _ ↦ h r)
  rw [← mul_sum, sum_add_distrib, e.sum_comp (fun r ↦ (c r)^2)] at hs
  omega

private theorem countPairs {α R : Type*} [Fintype R] [DecidableEq R] (A : Finset α) (f : α → R)
    (e : R → R) :
    ((A ×ˢ A).filter (fun z ↦ f z.2 = e (f z.1))).card =
      ∑ r, (A.filter (fun a ↦ f a = r)).card * (A.filter (fun b ↦ f b = e r)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun z : α × α ↦ f z.1) (t := univ) (by simp)]
  apply sum_congr rfl; intro r _
  rw [← card_product, ← filter_product]
  congr 1
  ext ⟨a,b⟩
  simp only [mem_filter, mem_product]
  grind

private theorem reflected_le_same {α R : Type*} [Fintype R] [DecidableEq R]
    (A : Finset α) (f : α → R) (e : R ≃ R) :
    ((A ×ˢ A).filter (fun z ↦ f z.2 = e (f z.1))).card ≤
      ((A ×ˢ A).filter (fun z ↦ f z.2 = f z.1)).card := by
  have hid := countPairs A f id
  simp only [id_eq] at hid
  rw [countPairs A f e, hid]
  simpa [sq] using pairing_le_squares (fun r ↦ (A.filter (fun a ↦ f a = r)).card) e

private theorem dvd_dist_iff (m y z : ℕ) :
    m ∣ y.dist z ↔ (z : ZMod m) = (y : ZMod m) := by
  rcases le_total y z with h | h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff]
    exact eq_comm
  · rw [Nat.dist_eq_sub_of_le_right h, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' h]

private theorem dvd_sum_iff (m y z : ℕ) :
    m ∣ y + z ↔ (z : ZMod m) = -(y : ZMod m) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, eq_neg_iff_add_eq_zero, add_comm]

private noncomputable def mass (B : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ yz ∈ B ×ˢ B, raw m yz.1 yz.2

private theorem mass_nonneg (B : Finset ℕ) {m : ℕ} (hm : m ≠ 0) : 0 ≤ mass B m := by
  let : NeZero m := ⟨hm⟩
  simp only [mass, raw, dvd_dist_iff, dvd_sum_iff, sum_sub_distrib, sum_boole, sub_nonneg]
  exact_mod_cast reflected_le_same B (fun y : ℕ ↦ (y : ZMod m)) (Equiv.neg _)

/-- If every residue is `-x` and `x ≠ -x`, every ordered pair agrees and none is opposite. -/
private theorem mass_ball {B : Finset ℕ} {m x : ℕ}
    (h : ∀ y ∈ B, m ∣ x + y) (h2 : ¬ m ∣ 2 * x) : mass B m = (B.card : ℝ)^2 := by
  have hr (y : ℕ) (hy : y ∈ B) := (dvd_sum_iff m x y).mp (h y hy)
  have hx : (x : ZMod m) ≠ -(x : ZMod m) := by
    intro he
    apply h2
    simpa only [two_mul] using (dvd_sum_iff m x x).mpr he
  unfold mass
  rw [sum_eq_card_nsmul (b := (1 : ℝ)) ?_]
  · simp [nsmul_eq_mul, sq]
  · intro yz hyz
    obtain ⟨hy, hz⟩ := mem_product.mp hyz
    simp only [raw, dvd_dist_iff, dvd_sum_iff, hr yz.1 hy, hr yz.2 hz, neg_neg, if_true,
      if_neg hx.symm, sub_zero]

private theorem ball_levels {B : Finset ℕ} {p x t c : ℕ} (hp : p.Prime) (ht : t ≤ c)
    (hx : 0 < x) (hball : ∀ y ∈ B, p^t ∣ x + y) :
    ((t - (2*x).factorization p : ℕ) : ℝ) * (B.card : ℝ)^2 ≤
      ∑ j ∈ range c, mass B (p ^ (j + 1)) := by
  have hn : 2 * x ≠ 0 := by omega
  calc
    _ = ∑ _j ∈ Ico ((2*x).factorization p) t, (B.card : ℝ)^2 := by simp [nsmul_eq_mul]
    _ = ∑ j ∈ Ico ((2*x).factorization p) t, mass B (p ^ (j + 1)) := by
      apply sum_congr rfl; intro j hj
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      symm
      apply mass_ball (x := x)
      · intro y hy
        exact (pow_dvd_pow p (show j + 1 ≤ t by omega)).trans (hball y hy)
      · rw [hp.pow_dvd_iff_le_factorization hn]
        omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hj).2 ht))
      (fun j _ _ ↦ mass_nonneg B (pow_ne_zero _ hp.ne_zero))

private theorem sum_kernel_eq (S B : Finset ℕ) (cap : ℕ → ℕ) :
    ∑ yz ∈ B ×ˢ B, kernel S cap yz.1 yz.2 =
      ∑ q ∈ S, (∑ j ∈ range (cap q), mass B (q ^ (j + 1))) * Real.log q := by
  unfold kernel
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  unfold mass
  rw [← sum_mul, sum_comm]

/-- A ball modulo `p^t` can only be large if the weighted defect above `v_p(2x)` is small. -/
theorem energy_ball {S B : Finset ℕ} {cap : ℕ → ℕ} {L : ℝ} {p x t : ℕ}
    (hprime : ∀ q ∈ S, q.Prime) (hpos : ∀ y ∈ B, 0 < y)
    (hs : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → (y+z).primeFactors ⊆ S)
    (hcap : ∀ y ∈ B, ∀ z ∈ B, y ≠ z → ∀ q ∈ S, (y+z).factorization q ≤ cap q)
    (hd : ∀ y ∈ B, ∀ q ∈ S, (((cap q - (2*y).factorization q : ℕ) : ℝ) * Real.log q ≤ L))
    (hL : 0 ≤ L) (hp : p ∈ S) (ht : t ≤ cap p) (hx : 0 < x)
    (hball : ∀ y ∈ B, p^t ∣ x+y) :
    (B.card : ℝ) * (((t - (2*x).factorization p : ℕ) : ℝ) * Real.log p) ≤ S.card * L := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simpa using mul_nonneg (Nat.cast_nonneg S.card) hL
  have hu := sum_kernel_le hprime hpos hs hcap hd
  rw [sum_kernel_eq] at hu
  have hm (q : ℕ) (hq : q ∈ S) :
      0 ≤ (∑ j ∈ range (cap q), mass B (q ^ (j + 1))) * Real.log q :=
    mul_nonneg (sum_nonneg fun j _ ↦ mass_nonneg B (pow_ne_zero _ (hprime q hq).ne_zero))
      (Real.log_natCast_nonneg _)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hB.card_pos : (0 : ℝ) < B.card)
  calc
    _ = (((t - (2*x).factorization p : ℕ) : ℝ) * (B.card : ℝ)^2) * Real.log p := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (ball_levels (hprime p hp) ht hx hball)
      (Real.log_natCast_nonneg p)).trans ((single_le_sum hm hp).trans hu)

end Erdos126
