import Submission.SelDef

/-!
A weighted Buchstab identity, and its specialization to the Liouville parity model.
The partition uses the *first* offending prime, so the child at `p` still allows
multiples of `p`. In particular the reindexing below must account for prime powers.
-/

set_option autoImplicit false

namespace E970
open Real Finset Filter
noncomputable section

namespace ColAux

lemma card_seg (x : ℝ) : (seg x).card = ⌊x⌋₊ := by
  simp [seg]

/-- Removing a factor free of primes below `z` preserves the sieve conditions. -/
lemma clean_cancel {a b : ℤ} {n j d z : ℕ}
    (hrough : ∀ p ∈ Nat.primesBelow z, ¬ p ∣ d)
    (he : (n:ℤ) - a = (d:ℤ) * ((j:ℤ) - b)) : clean a z n ↔ clean b z j := by
  unfold clean
  refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
  simp only [he, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast,
    (Nat.prime_of_mem_primesBelow hp).dvd_mul, hrough p hp, false_or]

/-- Add the sieving primes in increasing order. At each prime the new exclusions
are exactly the multiples in the previously clean set. This works also for `n = a`. -/
lemma sift_sum (s : Finset ℕ) (f : ℕ → ℝ) (a : ℤ) (z : ℕ) :
    (∑ n ∈ s.filter (clean a z), f n) +
      ∑ p ∈ Nat.primesBelow z,
        ∑ n ∈ (s.filter (clean a p)).filter (fun n : ℕ ↦ (p:ℤ) ∣ (n:ℤ) - a), f n =
    ∑ n ∈ s, f n := by
  induction z with
  | zero =>
    have hs : s.filter (clean a 0) = s := by ext; simp [clean]
    simp [hs]
  | succ z ih =>
    rw [Nat.primesBelow_succ]
    by_cases hz : z.Prime
    · have hs : s.filter (clean a (z+1)) =
          (s.filter (clean a z)).filter (fun n : ℕ ↦ ¬ (z:ℤ) ∣ (n:ℤ) - a) := by
        ext n
        simp [clean, Nat.primesBelow_succ, hz, and_left_comm, and_comm]
      rw [if_pos hz, sum_insert (Nat.notMem_primesBelow z), ← add_assoc, hs, ← ih]
      congr 1
      rw [add_comm, sum_filter_add_sum_filter_not]
    · have hs : s.filter (clean a (z+1)) = s.filter (clean a z) := by
        ext n
        simp [clean, Nat.primesBelow_succ, hz]
      rw [if_neg hz, hs]
      exact ih

end ColAux

/-- Reference sum for the parity model for even (true) and odd (false) nodes. -/
def ref (y : ℝ) (b : Bool) (z : ℕ) : ℝ :=
  ∑ n ∈ (seg y).filter (clean 0 z),
    (1 + (if b then 1 else -1) * (ArithmeticFunction.liouville n : ℝ))

open ArithmeticFunction

private def refWeight (b : Bool) (n : ℕ) : ℝ :=
  1 + (if b then 1 else -1) * (liouville n : ℝ)

private lemma refWeight_bounds (b : Bool) (n : ℕ) :
    0 ≤ refWeight b n ∧ refWeight b n ≤ 2 := by
  by_cases hn : n = 0
  · cases b <;> norm_num [refWeight, hn]
  rcases neg_one_pow_eq_or ℤ (cardFactors n) with h|h <;>
    cases b <;> norm_num [refWeight, liouville_apply hn, h]

private lemma lio_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

private lemma prime_rough {n z : ℕ} (hn : n.Prime) (hz : z ≤ n) :
    ∀ q ∈ Nat.primesBelow z, ¬ q ∣ n := by
  intro q hq hdvd
  exact ((Nat.lt_of_mem_primesBelow hq).trans_le hz).ne
    ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primesBelow hq) hn).mp hdvd)

/-- The map `j ↦ p*j` restores the removed prime and flips Liouville's sign,
including when `p ∣ j` by complete multiplicativity. -/
private lemma ref_child (y : ℝ) (b : Bool) {p : ℕ} (hp : p.Prime) :
    ref (y/p) (!b) p =
      ∑ n ∈ ((seg y).filter (clean 0 p)).filter (fun n : ℕ ↦ (p:ℤ) ∣ (n:ℤ) - 0), refWeight b n := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hmul (j : ℕ) :
      p*j ∈ ((seg y).filter (clean 0 p)).filter (fun n : ℕ ↦ (p:ℤ) ∣ (n:ℤ) - 0) ↔
      j ∈ (seg (y/p)).filter (clean 0 p) := by
    have hclean : clean 0 p (p*j) ↔ clean 0 p j :=
      ColAux.clean_cancel (prime_rough hp le_rfl) (by simp)
    have hdvd : (p:ℤ) ∣ ↑(p*j) - (0:ℤ) := by simp
    simp only [mem_filter, hdvd, and_true]
    simp only [mem_seg, Nat.mul_pos_iff_of_pos_left hp.pos,
      Nat.cast_mul, le_div_iff₀' hpR, hclean]
  refine sum_bij (fun j _ ↦ p*j) (fun j hj ↦ (hmul j).mpr hj)
    (fun _ _ _ _ he ↦ Nat.mul_left_cancel hp.pos he) ?_ ?_
  · intro n hn
    have hdvd := (mem_filter.mp hn).2
    rw [sub_zero, Int.natCast_dvd_natCast] at hdvd
    obtain ⟨j, rfl⟩ := hdvd
    exact ⟨j, (hmul j).mp hn, rfl⟩
  · intro j _
    change refWeight (!b) j = refWeight b (p*j)
    cases b <;> simp [refWeight, liouville_apply_mul, lio_prime hp]

lemma ref_buchstab (y : ℝ) (b : Bool) (z : ℕ) :
    ref y b z + ∑ p ∈ Nat.primesBelow z, ref (y/p) (!b) p =
    ⌊y⌋₊ + (if b then 1 else -1) * ∑ n ∈ seg y, (ArithmeticFunction.liouville n : ℝ) := by
  rw [sum_congr (s₁ := Nat.primesBelow z) rfl
    (fun _ hp ↦ ref_child y b (Nat.prime_of_mem_primesBelow hp))]
  change (∑ n ∈ (seg y).filter (clean 0 z), refWeight b n) + _ = _
  rw [ColAux.sift_sum]
  simp only [refWeight, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    ColAux.card_seg]

lemma ref_nonneg (y : ℝ) (b : Bool) (z : ℕ) : 0 ≤ ref y b z :=
  sum_nonneg fun n _ ↦ (refWeight_bounds b n).1

lemma ref_le {y : ℝ} (hy : 0 ≤ y) (b : Bool) (z : ℕ) : ref y b z ≤ 2*y := by
  have hc : (((seg y).filter (clean 0 z)).card : ℝ) ≤ y := by
    apply le_trans _ (Nat.floor_le hy)
    exact_mod_cast (card_filter_le (seg y) (clean 0 z)).trans_eq (ColAux.card_seg y)
  calc
    ref y b z ≤ ((seg y).filter (clean 0 z)).card • (2:ℝ) :=
      sum_le_card_nsmul _ (refWeight b) _ fun n _ ↦ (refWeight_bounds b n).2
    _ ≤ 2*y := by rw [nsmul_eq_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hc (by norm_num)

/-- Below `z²` a positive sifted integer is either one or prime. Otherwise
its least prime divisor is strictly below `z`, contradicting `clean`. -/
private lemma terminal_weights {y : ℝ} {z n : ℕ} (h : y < (z:ℝ)^2)
    (hn : n ∈ (seg y).filter (clean 0 z)) :
    refWeight true n = (if n = 1 then 2 else 0) ∧
    refWeight false n = (if n = 1 then 0 else 2) := by
  by_cases h1 : n = 1
  · norm_num [refWeight, h1, liouville_apply_one]
  obtain ⟨hs, hc⟩ := mem_filter.mp hn
  obtain ⟨hn0, hny⟩ := mem_seg.mp hs
  have hp : n.Prime := by
    by_contra hnp
    have hlt : n < z^2 := by exact_mod_cast hny.trans_lt h
    have hm : n.minFac < z := by
      by_contra! hge
      exact hlt.not_ge ((Nat.pow_le_pow_left hge 2).trans (Nat.minFac_sq_le_self hn0 hnp))
    apply hc n.minFac (Nat.mem_primesBelow.mpr ⟨hm, Nat.minFac_prime h1⟩)
    rw [sub_zero, Int.natCast_dvd_natCast]
    exact Nat.minFac_dvd n
  norm_num [refWeight, h1, lio_prime hp]

lemma ref_true {y : ℝ} {z : ℕ} (h : y < (z:ℝ)^2) : ref y true z ≤ 2 := by
  calc
    ref y true z = ∑ n ∈ (seg y).filter (clean 0 z), if n = 1 then (2:ℝ) else 0 :=
      sum_congr rfl fun _ hn ↦ (terminal_weights h hn).1
    _ ≤ 2 := by rw [sum_ite_eq']; split <;> norm_num

lemma ref_false {y : ℝ} {z : ℕ} (h : y < (z:ℝ)^2) :
    2 * ((pr z y).card:ℝ) ≤ ref y false z := by
  -- Only primes strictly above the cutoff are required on the left.
  have hsub : pr z y ⊆ (seg y).filter (clean 0 z) := by
    intro n hn
    obtain ⟨hp, hzn, hny⟩ := mem_pr.mp hn
    have hzn' : z < n := by exact_mod_cast hzn
    refine mem_filter.mpr ⟨mem_seg.mpr ⟨hp.pos, hny⟩, ?_⟩
    simpa only [clean, sub_zero, Int.natCast_dvd_natCast] using prime_rough hp hzn'.le
  calc
    2 * ((pr z y).card:ℝ) = ∑ _ ∈ pr z y, (2:ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ n ∈ pr z y, refWeight false n := by
      refine sum_congr rfl fun n hn ↦ ?_
      rw [(terminal_weights h (hsub hn)).2, if_neg (mem_pr.mp hn).1.ne_one]
    _ ≤ ref y false z := sum_le_sum_of_subset_of_nonneg hsub
      fun n _ _ ↦ (refWeight_bounds false n).1

end
end E970
