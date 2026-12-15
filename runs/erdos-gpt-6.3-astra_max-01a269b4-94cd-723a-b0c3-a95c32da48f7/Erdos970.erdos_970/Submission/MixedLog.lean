import Submission.MixedEuler

/-!
# Removing a prime power from the mixed weight

In the von Mangoldt expansion of `log n`, replacing `H(n)` by `H(n/m)`
for `m = p^k` costs at most a factor `1 + δ` when `p` is large. Even at
a small `p`, the weights agree if `p` still divides `n/m`. Thus at most
*one* divisor per small prime needs to be charged back to `H(n)` itself.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Mixed
open Real Finset
open ArithmeticFunction hiding log
open scoped Chebyshev

private lemma fac_pow {δ : ℝ} (hδ : 0 < δ) {p k d : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hg : p ∣ d ∨ 1/δ + 2 ≤ (p:ℝ)) (D : Finset ℕ) :
    mixFac D p (p^k * d) ≤ (1+δ) * mixFac D p d := by
  have hpd : p ∣ p^k * d := dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
  by_cases hd : p ∣ d
  · simp only [mixFac, hpd, hd, if_true]
    split <;> linarith
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : 1 ≤ ((p:ℝ) - 2)*δ := by
    rw [← div_le_iff₀ hδ]
    linarith [hg.resolve_left hd]
  have hu : (1+δ)/((p:ℝ)-1) ≤ δ := by
    rw [div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    linarith
  simp only [mixFac, hpd, if_true, hd, if_false]
  split
  · linarith
  · rw [mul_sub, mul_one, mul_one_div]
    linarith

/-- Away from the exceptional divisors there is at most one changed local factor. -/
private lemma wt_pow {δ : ℝ} (hδ : 0 < δ) {p k d : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hg : p ∣ d ∨ 1/δ + 2 ≤ (p:ℝ)) (z : ℕ) (D : Finset ℕ) :
    mixWt z D (p^k * d) ≤ (1+δ) * mixWt z D d := by
  calc
    _ ≤ ∏ q ∈ Nat.primesBelow z, (if q = p then 1+δ else 1) * mixFac D q d := by
      refine prod_le_prod (fun _ h ↦ (fac_bounds D (Nat.prime_of_mem_primesBelow h) _).1) ?_
      intro q hq
      have hq' := Nat.prime_of_mem_primesBelow hq
      by_cases hqp : q = p
      · subst q
        rw [if_pos rfl]
        exact fac_pow hδ hp hk hg D
      · have hnd : ¬q ∣ p^k := fun h ↦ hqp
          ((Nat.prime_dvd_prime_iff_eq hq' hp).mp (hq'.dvd_of_dvd_pow h))
        simp [hqp, mixFac, hq'.dvd_mul, hnd]
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_ite_eq' _ p (fun _ ↦ 1+δ)]
      apply mul_le_mul_of_nonneg_right _ (wt_nonneg z D d)
      split <;> linarith

/-- The (possibly redundant) list of maximal powers for primes below `Q`. -/
private def exceptional (Q n : ℕ) : Finset ℕ :=
  (range Q).image (fun p ↦ p ^ n.factorization p)

private lemma exceptional_mem {p Q k n : ℕ} (hp : p.Prime) (hpQ : p < Q)
    (hn : n ≠ 0) (hm : p^k ∣ n) (hd : ¬p ∣ n / p^k) : p^k ∈ exceptional Q n := by
  have hd0 : n / p^k ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hm) (Nat.pos_of_ne_zero hn)).ne'
  have he : n.factorization p = k := by
    calc
      _ = (p^k * (n / p^k)).factorization p := by rw [Nat.mul_div_cancel' hm]
      _ = k := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hd0, Finsupp.add_apply,
          Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  exact mem_image.mpr ⟨p, mem_range.mpr hpQ, by rw [he]⟩

private lemma wt_div {δ : ℝ} (hδ : 0 < δ) {Q : ℕ} (hQ : 1/δ + 2 ≤ (Q:ℝ))
    (z : ℕ) (D : Finset ℕ) {n m : ℕ} (hm : m ∈ n.divisors) :
    mixWt z D n * Λ m ≤ (1+δ) * (mixWt z D (n/m) * Λ m) +
      if m ∈ exceptional Q n then (Q:ℝ) * mixWt z D n else 0 := by
  have hw := wt_nonneg z D n
  have hw' := wt_nonneg z D (n/m)
  have hv : 0 ≤ Λ m := vonMangoldt_nonneg
  have he : 0 ≤ if m ∈ exceptional Q n then (Q:ℝ) * mixWt z D n else 0 := by
    split <;> positivity
  by_cases hpm : IsPrimePow m
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpm
    obtain ⟨hpn, hn⟩ := Nat.mem_divisors.mp hm
    by_cases hg : p ∣ n / p^k ∨ 1/δ + 2 ≤ (p:ℝ)
    · apply le_add_of_le_of_nonneg _ he
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hv
      have h := wt_pow hδ hp hk hg z D
      rwa [Nat.mul_div_cancel' hpn] at h
    · have hlt : p < Q := by
        by_contra! hge
        exact hg (Or.inr (hQ.trans (Nat.cast_le.mpr hge)))
      rw [if_pos (exceptional_mem hp hlt hn hpn (fun h ↦ hg (.inl h)))]
      have hΛ : Λ (p^k) ≤ (Q:ℝ) := by
        rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp]
        exact (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hlt.le)
      rw [mul_comm (mixWt z D n)]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right hΛ hw)
  · rw [vonMangoldt_eq_zero_iff.mpr hpm, mul_zero, mul_zero, mul_zero, zero_add]
    exact he

/-- The total exceptional charge is bounded by a constant times the weight. -/
private lemma log_pointwise {δ : ℝ} (hδ : 0 < δ) {Q : ℕ} (hQ : 1/δ + 2 ≤ (Q:ℝ))
    (z : ℕ) (D : Finset ℕ) (n : ℕ) :
    mixWt z D n * log n ≤ (1+δ) * (∑ m ∈ n.divisors, mixWt z D (n/m) * Λ m)
      + (Q:ℝ)^2 * mixWt z D n := by
  rw [← vonMangoldt_sum, Finset.mul_sum]
  refine le_trans (sum_le_sum fun m hm ↦ wt_div hδ hQ z D hm) ?_
  rw [sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add_right
  have hcard : #(n.divisors ∩ exceptional Q n) ≤ Q := by
    refine (card_le_card inter_subset_right).trans ?_
    exact card_image_le.trans (card_range Q).le
  rw [sum_ite_mem _ _ (fun _ ↦ (Q:ℝ)*mixWt z D n), sum_const, nsmul_eq_mul,
    ← mul_assoc, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)) (wt_nonneg z D n)

lemma seg_subset {u v : ℝ} (h : u ≤ v) : seg u ⊆ seg v := by
  intro n hn
  obtain ⟨hn0, hnu⟩ := mem_seg.mp hn
  exact mem_seg.mpr ⟨hn0, hnu.trans h⟩

private lemma mem_subseg {n : ℕ} {a b : ℝ} :
    n ∈ seg b \ seg a ↔ 0 < n ∧ a < (n:ℝ) ∧ (n:ℝ) ≤ b := by
  rw [mem_sdiff, mem_seg, mem_seg]
  simp only [lt_iff_not_ge]
  tauto

private lemma mem_div_subseg {a b : ℝ} {m d : ℕ} (hd : 0 < d) :
    m ∈ seg (b/d) \ seg (a/d) ↔ d*m ∈ seg b \ seg a := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [mem_subseg, mem_subseg, div_lt_iff₀ hd', le_div_iff₀ hd',
    Nat.mul_pos_iff_of_pos_left hd, Nat.cast_mul, mul_comm (d:ℝ)]

/-- Interchange `n ∈ (a,b]`, `m ∣ n` with `d ≤ x`, `m ∈ (a/d,b/d]`, where `n = d*m`. -/
private lemma sum_div_swap (f : ℕ → ℕ → ℝ) {x a b : ℝ} (hx : b ≤ x) :
    (∑ n ∈ seg b \ seg a, ∑ m ∈ n.divisors, f (n/m) m) =
      ∑ d ∈ seg x, ∑ m ∈ seg (b/d) \ seg (a/d), f d m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun i _ ↦ ⟨i.1 / i.2, i.2⟩) (fun j _ ↦ ⟨j.1 * j.2, j.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, m⟩ hi
    obtain ⟨hn, hm⟩ := mem_sigma.mp hi
    have hmn := (Nat.mem_divisors.mp hm).1
    obtain ⟨hn0, _, hb⟩ := mem_subseg.mp hn
    have hd := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hmn) hn0
    exact mem_sigma.mpr ⟨mem_seg.mpr ⟨hd,
      (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (hb.trans hx)⟩,
      (mem_div_subseg hd).mpr (by rw [Nat.div_mul_cancel hmn]; exact hn)⟩
  · rintro ⟨d, m⟩ hj
    obtain ⟨hd, hm⟩ := mem_sigma.mp hj
    have h := (mem_div_subseg (mem_seg.mp hd).1).mp hm
    exact mem_sigma.mpr ⟨h, Nat.mem_divisors.mpr ⟨dvd_mul_left _ _, (mem_subseg.mp h).1.ne'⟩⟩
  · rintro ⟨n, m⟩ hi
    have h := (Nat.mem_divisors.mp (mem_sigma.mp hi).2).1
    simp only [Nat.div_mul_cancel h]
  · rintro ⟨d, m⟩ hj
    have h := (mem_subseg.mp (mem_sigma.mp hj).2).1
    simp only [Nat.mul_div_cancel _ h]
  · exact fun _ _ ↦ rfl

private lemma sum_psi (z : ℕ) (D : Finset ℕ) {x a b : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    (∑ n ∈ seg b \ seg a, ∑ m ∈ n.divisors, mixWt z D (n/m) * Λ m) =
      ∑ d ∈ seg x, mixWt z D d * (ψ (b/d) - ψ (a/d)) := by
  rw [sum_div_swap (fun d m ↦ mixWt z D d * Λ m) hx]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.mul_sum, sum_sdiff_eq_sub (seg_subset (div_le_div_of_nonneg_right hab (Nat.cast_nonneg d)))]
  rfl

/-- A logarithmically weighted subinterval sum in terms of `ψ` on the quotient
intervals, with the small-prime error proportional to the unweighted sum. -/
lemma log_majorant {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℕ) (D : Finset ℕ) (x a b : ℝ), a ≤ b → b ≤ x →
      ∑ n ∈ seg b \ seg a, mixWt z D n * log n ≤
        (1+δ) * (∑ d ∈ seg x, mixWt z D d * (ψ (b/d) - ψ (a/d)))
          + C * ∑ n ∈ seg b \ seg a, mixWt z D n := by
  obtain ⟨Q, hQ⟩ := exists_nat_ge (1/δ + 2)
  refine ⟨(Q:ℝ)^2, by positivity, ?_⟩
  intro z D x a b hab hbx
  refine (sum_le_sum (fun n _ ↦ log_pointwise hδ hQ z D n)).trans_eq ?_
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_psi z D hab hbx]

end E970.Mixed
