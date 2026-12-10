import FormalConjecturesUtil

/-! An estimate for the size of a cluster modulo a prime power. -/

namespace Erdos126
open Finset

private lemma pair_count {G : Type*} [Fintype G] [DecidableEq G] (C : Finset ℕ)
    (f : ℕ → G) (g : G → G) :
    (∑ e ∈ C ×ˢ C, if f e.2 = g (f e.1) then (1 : ℝ) else 0) =
      ∑ z : G, ((C.filter fun i ↦ f i = z).card : ℝ) * (C.filter fun i ↦ f i = g z).card := by
  rw [sum_product]
  simp_rw [sum_boole]
  rw [← sum_fiberwise C f]
  refine sum_congr rfl fun z _ ↦ ?_
  calc
    _ = ∑ _i ∈ C.filter (fun i ↦ f i = z), ((C.filter fun j ↦ f j = g z).card : ℝ) :=
      sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]
    _ = _ := by simp

lemma dvd_dist_iff_zmod (x y m : ℕ) : m ∣ Nat.dist x y ↔ (y : ZMod m) = x := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff, eq_comm]
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff]

private lemma count_dvd_sum_le (C : Finset ℕ) (m : ℕ) [NeZero m] :
    (∑ e ∈ C.offDiag, if m ∣ e.1 + e.2 then (1 : ℝ) else 0) ≤
    C.card + ∑ e ∈ C.offDiag, if m ∣ Nat.dist e.1 e.2 then (1 : ℝ) else 0 := by
  let f : ℕ → ZMod m := Nat.cast
  let c (z : ZMod m) : ℝ := (C.filter fun j ↦ f j = z).card
  have hadd (x y : ℕ) : m ∣ x+y ↔ f y = -(f x) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_comm, add_eq_zero_iff_eq_neg]
  have hineq : (∑ z : ZMod m, c z * c (-z)) ≤ ∑ z : ZMod m, c z * c z := by
    have htwo : (∑ z, 2 * (c z * c (-z))) ≤ ∑ z, (c z * c z + c (-z) * c (-z)) :=
      sum_le_sum fun z _ ↦ by nlinarith only [sq_nonneg (c z - c (-z))]
    rw [← mul_sum, sum_add_distrib] at htwo
    have heq : (∑ z : ZMod m, c (-z) * c (-z)) = ∑ z : ZMod m, c z * c z :=
      Equiv.sum_comp (Equiv.neg (ZMod m)) (fun z ↦ c z * c z)
    linarith
  have hfull : (∑ e ∈ C ×ˢ C, if m ∣ e.1 + e.2 then (1 : ℝ) else 0) ≤
      (∑ e ∈ C ×ˢ C, if m ∣ Nat.dist e.1 e.2 then (1 : ℝ) else 0) := by
    simp_rw [hadd, dvd_dist_iff_zmod]
    exact (pair_count C f Neg.neg) ▸ ((pair_count C f id) ▸ hineq)
  rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag _),
    sum_union (disjoint_diag_offDiag _)] at hfull
  have hdiag : (∑ e ∈ C.diag, if m ∣ Nat.dist e.1 e.2 then (1 : ℝ) else 0) = C.card := by
    simp [Finset.diag, Nat.dist]
  have hpos : 0 ≤ ∑ e ∈ C.diag, if m ∣ e.1 + e.2 then (1 : ℝ) else 0 := by positivity
  linarith

/-- The cost, at one prime, of counting sums instead of distances. -/
lemma prime_deficit (C : Finset ℕ) {q H : ℕ} (hq : q.Prime) (hH : ∀ x ∈ C, x+x ≤ H) :
    (∑ e ∈ C.offDiag, (((e.1+e.2).factorization q : ℕ) : ℝ)) ≤
    C.card * (Nat.log q H : ℝ) + ∑ e ∈ C.offDiag, (((Nat.dist e.1 e.2).factorization q : ℕ) : ℝ) := by
  let K := Ico 1 ((Nat.log q H).succ)
  have hval (n : ℕ) (hn : n ≠ 0) (hnH : n ≤ H) :
      ((n.factorization q : ℕ) : ℝ) = ∑ i ∈ K, if q^i ∣ n then (1 : ℝ) else 0 := by
    rw [sum_boole, Nat.factorization_eq_card_pow_dvd_of_lt hq hn.bot_lt
      (hnH.trans_lt (Nat.lt_pow_succ_log_self hq.one_lt _))]
  have hsum (e : ℕ × ℕ) (he : e ∈ C.offDiag) := mem_offDiag.mp he
  have ha (e : ℕ × ℕ) (he : e ∈ C.offDiag) : e.1+e.2 ≤ H := by
    obtain ⟨hx,hy,_⟩ := hsum e he
    have := hH _ hx; have := hH _ hy; omega
  have hd (e : ℕ × ℕ) (he : e ∈ C.offDiag) : Nat.dist e.1 e.2 ≤ H := by
    have := ha e he; dsimp [Nat.dist]; omega
  calc
    _ = ∑ i ∈ K, ∑ e ∈ C.offDiag, if q^i ∣ e.1+e.2 then (1 : ℝ) else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro e he
      exact hval _ (by have := (hsum e he).2.2; omega) (ha e he)
    _ ≤ ∑ i ∈ K, ((C.card : ℝ) + ∑ e ∈ C.offDiag, if q^i ∣ Nat.dist e.1 e.2 then (1:ℝ) else 0) := by
      apply sum_le_sum; intro i _
      have : NeZero (q^i) := ⟨pow_ne_zero _ hq.ne_zero⟩
      exact count_dvd_sum_le C _
    _ = _ := by
      rw [sum_add_distrib, sum_comm (s := K) (t := C.offDiag)]
      congr 1
      · simp [K, mul_comm]
      · exact sum_congr rfl fun e he ↦ (hval _ (Nat.dist_pos_of_ne (hsum e he).2.2).ne' (hd e he)).symm

/-- Product formula over the primes supporting an integer. -/
lemma logNat_eq_factorSum (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (h : n.primeFactors ⊆ S) :
    Real.log n = ∑ q ∈ S, (n.factorization q : ℝ) * Real.log q := by
  have hh := Nat.prod_primeFactors_pow_factorization hn
  have hr : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ)^(n.factorization q) := by exact_mod_cast hh
  calc
    _ = ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log q := by
      conv_lhs => rw [hr, Real.log_prod (fun q hq ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero))]
      simp_rw [Real.log_pow]
    _ = _ := sum_subset h fun q _ hq ↦ by
      have hz : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      simp [hz]

lemma factorSum_le_logNat (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) :
    (∑ q ∈ S, (n.factorization q : ℝ) * Real.log q) ≤ Real.log n := by
  rw [logNat_eq_factorSum n hn (S ∪ n.primeFactors) (subset_union_right)]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun q _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q)

private lemma log_logBound (q H : ℕ) (hq : q.Prime) :
    (Nat.log q H : ℝ) * Real.log q ≤ Real.log H := by
  rcases eq_or_ne H 0 with rfl | h
  · simp
  · rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hq.pos) _) (by exact_mod_cast Nat.pow_log_le_self q h)

/-- If all pairs in `C` have an extra `k` factors of `p` in their difference compared
with their sum, then `C` is small. -/
theorem clusterBound (C S : Finset ℕ) (H p k : ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hpS : p ∈ S) (hsm : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x + y).primeFactors ⊆ S)
    (hH : ∀ x ∈ C, x + x ≤ H)
    (hgap : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x+y).factorization p + k ≤ (Nat.dist x y).factorization p) :
    ((C.card : ℝ) - 1) * (k : ℝ) * Real.log p ≤ (S.card : ℝ) * Real.log H := by
  have lp := Real.log_natCast_nonneg p
  have lH := Real.log_natCast_nonneg H
  obtain hC | hC := C.eq_empty_or_nonempty
  · subst C; simp only [card_empty, Nat.cast_zero, zero_sub, neg_mul, one_mul]
    exact (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) lp)).trans (mul_nonneg (Nat.cast_nonneg _) lH)
  have hN : (0:ℝ) < C.card := by exact_mod_cast hC.card_pos
  let u (e : ℕ × ℕ) (q : ℕ) : ℝ := (e.1+e.2).factorization q
  let v (e : ℕ × ℕ) (q : ℕ) : ℝ := (Nat.dist e.1 e.2).factorization q
  let F (q : ℕ) : ℝ := ((∑ e ∈ C.offDiag, u e q) - ∑ e ∈ C.offDiag, v e q) * Real.log q
  have hpos : 0 ≤ ∑ q ∈ S, F q := by
    simp_rw [F, ← sum_sub_distrib, sum_mul]; rw [sum_comm]
    apply sum_nonneg; intro e he
    obtain ⟨hx,hy,hneq⟩ := mem_offDiag.mp he
    have hd := Nat.dist_pos_of_ne hneq
    have hle : Nat.dist e.1 e.2 ≤ e.1+e.2 := by dsimp [Nat.dist]; omega
    simp_rw [sub_mul, sum_sub_distrib]
    change 0 ≤ (∑ q ∈ S, ((e.1+e.2).factorization q : ℝ) * Real.log q) - _
    rw [← logNat_eq_factorSum _ (by omega) S (hsm _ hx _ hy hneq)]
    apply sub_nonneg.mpr
    exact (factorSum_le_logNat _ hd.ne' _).trans (Real.log_le_log (Nat.cast_pos.mpr hd) (by exact_mod_cast hle))
  have hbase (q : ℕ) (hq : q ∈ S) : F q ≤ (C.card : ℝ) * Real.log H := by
    have hdef := prime_deficit C (hS q hq) hH
    change ((∑ e ∈ C.offDiag, u e q) - _) * _ ≤ _
    calc
      _ ≤ (C.card * (Nat.log q H : ℝ)) * Real.log q := mul_le_mul_of_nonneg_right (by dsimp [u,v]; linarith only [hdef]) (Real.log_natCast_nonneg _)
      _ = (C.card : ℝ) * ((Nat.log q H : ℝ) * Real.log q) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_logBound q H (hS q hq)) hN.le
  have hspec : F p ≤ -((C.offDiag.card : ℝ) * k * Real.log p) := by
    have hpairs : (∑ e ∈ C.offDiag, (u e p + (k:ℝ))) ≤ ∑ e ∈ C.offDiag, v e p := by
      apply sum_le_sum; intro e he
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp he
      dsimp only [u, v]; exact_mod_cast hgap _ hx _ hy hne
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hpairs
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hpairs]) lp
  have hrem : (∑ q ∈ S.erase p, F q) ≤ (C.card : ℝ) * (S.card * Real.log H) := by
    calc
      _ ≤ ∑ _q ∈ S.erase p, ((C.card : ℝ) * Real.log H) := sum_le_sum fun q hq ↦ hbase q (mem_of_mem_erase hq)
      _ = ((S.erase p).card : ℝ) * (C.card * Real.log H) := by simp
      _ ≤ (S.card : ℝ) * (C.card * Real.log H) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset p S)) (mul_nonneg hN.le lH)
      _ = _ := by ring
  have := sum_erase_add S F hpS
  have hlast : (C.offDiag.card : ℝ) * k * Real.log p ≤ (C.card : ℝ) * (S.card * Real.log H) := by linarith only [hpos, this, hspec, hrem]
  apply (mul_le_mul_iff_right₀ hN).mp
  rw [offDiag_card, Nat.cast_sub (by have := hC.card_pos; nlinarith), Nat.cast_mul] at hlast
  linarith only [hlast]

end Erdos126
