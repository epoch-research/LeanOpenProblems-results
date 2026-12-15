import Submission.Constructive1057

/-!
Elementary large-prime-factor upper bound for Carmichael counting.
No assertion here uses either admission in the specification.
-/
open Nat Real Filter Set Finset
open scoped Topology BigOperators

namespace Erdos1057UpperIndep

/-- Numbers with a prime factor at least `y`, which are Carmichael and at most `N`. -/
def largePrimeSet (N y : ℕ) : Set ℕ :=
  {n | IsCarmichael n ∧ n ≤ N ∧ ∃ p, y ≤ p ∧ p.Prime ∧ p ∣ n}

/-- Superset obtained by parametrizing `n = p + k*p*(p-1)`. -/
def cofactorCandidates (N y : ℕ) : Finset ℕ :=
  (Finset.Icc y N).biUnion fun p ↦
    (Finset.Icc 1 (N / (p * (p - 1)))).image (fun k ↦ p + k * (p * (p - 1)))

theorem largePrimeSet_subset_candidates (N y : ℕ) :
    largePrimeSet N y ⊆ cofactorCandidates N y := by
  intro n hn
  rcases hn with ⟨hnc, hnN, p, hyp, hp, hpn⟩
  have hn1 := (Erdos1057Audit.carmichael_composite hnc).1
  obtain ⟨m, hnm⟩ := hpn
  have hnform : n = m * p := by simpa [mul_comm] using hnm
  have hm : 1 < m := by
    have hcomp := (Erdos1057Audit.carmichael_composite hnc).2
    by_cases hm0 : m = 0
    · simp [hnform, hm0] at hn1
    by_cases hm1 : m = 1
    · have hn_eq_p : n = p := by simpa [hm1] using hnform
      exact False.elim (hcomp (hn_eq_p ▸ hp))
    omega
  have hmp : IsCarmichael (m * p) := by simpa [hnform] using hnc
  obtain ⟨k, hkpos, hkm⟩ := Erdos1057Constructive.cofactor_form hm hp hmp
  have hnk : n = p + k * (p * (p - 1)) := by rw [hnform, hkm]; ring
  have hpN : p ≤ N := (Nat.le_of_dvd (by omega : 0 < n) (⟨m, hnm⟩ : p ∣ n)).trans hnN
  have hdpos : 0 < p * (p - 1) := Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)
  have hkN : k ≤ N / (p * (p - 1)) := by
    apply (Nat.le_div_iff_mul_le hdpos).mpr
    rw [hnk] at hnN
    omega
  change n ∈ cofactorCandidates N y
  simp only [cofactorCandidates, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  exact ⟨p, ⟨hyp, hpN⟩, k, ⟨hkpos, hkN⟩, hnk.symm⟩

/-- Exact finite union bound; telescoping its real relaxation yields `N/(y-1)`. -/
theorem largePrimeSet_ncard_le_sum (N y : ℕ) :
    (largePrimeSet N y).ncard ≤ ∑ p ∈ Finset.Icc y N, N / (p * (p - 1)) := by
  calc
    (largePrimeSet N y).ncard ≤ (cofactorCandidates N y).card := by
      simpa using Set.ncard_le_ncard (largePrimeSet_subset_candidates N y)
        (Finset.finite_toSet (cofactorCandidates N y))
    _ ≤ ∑ p ∈ Finset.Icc y N, N / (p * (p - 1)) := by
      unfold cofactorCandidates
      apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro p hp
      exact Finset.card_image_le.trans (by simp)

/-- Telescoping reciprocal sum, valid even when the interval is empty. -/
theorem reciprocal_telescoping (N y : ℕ) (hy : 2 ≤ y) :
    (∑ p ∈ Finset.Icc y N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
      1 / ((y : ℝ) - 1) := by
  classical
  by_cases h : y ≤ N
  · let f : ℕ → ℝ := fun i ↦ -1 / ((i : ℝ) - 1)
    have hsum := Finset.sum_Ico_sub f (m := y) (n := N + 1) (by omega)
    rw [Finset.Ico_add_one_right_eq_Icc] at hsum
    calc
      (∑ p ∈ Finset.Icc y N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) =
          ∑ p ∈ Finset.Icc y N, (f (p + 1) - f p) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp2 : 2 ≤ p := hy.trans (Finset.mem_Icc.mp hp).1
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
        have hp1 : (p : ℝ) - 1 ≠ 0 := by
          have hpp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        dsimp [f]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        field_simp [hp0, hp1]
        ring
      _ = f (N + 1) - f y := hsum
      _ ≤ 1 / ((y : ℝ) - 1) := by
        dsimp [f]
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, neg_div]
        have : 0 ≤ (1 : ℝ) / N := by positivity
        linarith
  · have he : Finset.Icc y N = ∅ := Finset.Icc_eq_empty h
    simp only [he, Finset.sum_empty]
    have hy' : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
    exact div_nonneg (by norm_num) (by linarith)

/-- Large prime factors contribute at most `N / (y-1)` Carmichael numbers. -/
theorem largePrimeSet_ncard_le (N y : ℕ) (hy : 2 ≤ y) :
    ((largePrimeSet N y).ncard : ℝ) ≤ (N : ℝ) / ((y : ℝ) - 1) := by
  have hN : ((largePrimeSet N y).ncard : ℝ) ≤
      ((∑ p ∈ Finset.Icc y N, N / (p * (p - 1)) : ℕ) : ℝ) := by
    exact_mod_cast largePrimeSet_ncard_le_sum N y
  calc
    ((largePrimeSet N y).ncard : ℝ) ≤
        ∑ p ∈ Finset.Icc y N, ((N / (p * (p - 1)) : ℕ) : ℝ) := by
      simpa only [Nat.cast_sum] using hN
    _ ≤ (N : ℝ) * ∑ p ∈ Finset.Icc y N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hp1 : 1 ≤ p := by have := (Finset.mem_Icc.mp hp).1; omega
      calc
        ((N / (p * (p - 1)) : ℕ) : ℝ) ≤
            (N : ℝ) / (((p * (p - 1)) : ℕ) : ℝ) := Nat.cast_div_le
        _ = (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Nat.cast_mul, Nat.cast_sub hp1]
          ring
    _ ≤ (N : ℝ) * (1 / ((y : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (reciprocal_telescoping N y hy) (Nat.cast_nonneg _)
    _ = (N : ℝ) / ((y : ℝ) - 1) := by ring

/-- All squarefree numbers whose prime factors are below `y` occur among these `2^π(y)`
prime-subset products. -/
def smallPrimeProducts (y : ℕ) : Finset ℕ :=
  (Nat.primesBelow y).powerset.image (fun s ↦ ∏ p ∈ s, p)

theorem smallPrimeProducts_card_le (y : ℕ) :
    (smallPrimeProducts y).card ≤ 2 ^ (Nat.primesBelow y).card := by
  unfold smallPrimeProducts
  exact Finset.card_image_le.trans_eq (Finset.card_powerset _)

/-- Elementary uniform upper bound, splitting Carmichael numbers by their largest prime factor. -/
theorem counting_le_two_pow_add_div (N y : ℕ) (hy : 2 ≤ y) :
    Erdos1057.carmichaelCounting (N : ℝ) ≤
      (2 : ℝ) ^ (Nat.primesBelow y).card + (N : ℝ) / ((y : ℝ) - 1) := by
  let S : Set ℕ := {n | IsCarmichael n ∧ (n : ℝ) ≤ (N : ℝ)}
  let T : Set ℕ := (smallPrimeProducts y : Set ℕ)
  let U : Set ℕ := largePrimeSet N y
  have hUfin : U.Finite :=
    (Finset.finite_toSet (cofactorCandidates N y)).subset (largePrimeSet_subset_candidates N y)
  have hTfin : T.Finite := Finset.finite_toSet (smallPrimeProducts y)
  have hsub : S ⊆ T ∪ U := by
    intro n hn
    have hnN : n ≤ N := by exact_mod_cast hn.2
    by_cases hlarge : ∃ p, y ≤ p ∧ p.Prime ∧ p ∣ n
    · exact Or.inr ⟨hn.1, hnN, hlarge⟩
    · apply Or.inl
      change n ∈ smallPrimeProducts y
      simp only [smallPrimeProducts, Finset.mem_image, Finset.mem_powerset]
      refine ⟨n.primeFactors, ?_, ?_⟩
      · intro p hp
        have ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
        apply Nat.mem_primesBelow.mpr
        refine ⟨?_, hpp⟩
        by_contra hpy
        exact hlarge ⟨p, Nat.le_of_not_gt hpy, hpp, hpn⟩
      · have hs : Squarefree n := ((Erdos1057Audit.carmichael_iff_korselt n).mp hn.1).2.2.1
        exact Nat.prod_primeFactors_of_squarefree hs
  have hbound : S.ncard ≤ T.ncard + U.ncard :=
    (Set.ncard_le_ncard hsub (hTfin.union hUfin)).trans (Set.ncard_union_le T U)
  have hsmall : (T.ncard : ℝ) ≤ (2 : ℝ) ^ (Nat.primesBelow y).card := by
    have ht : T.ncard ≤ 2 ^ (Nat.primesBelow y).card := by
      change ((smallPrimeProducts y : Finset ℕ) : Set ℕ).ncard ≤ _
      rw [Set.ncard_coe_finset]
      exact smallPrimeProducts_card_le y
    exact_mod_cast ht
  have hlarge : (U.ncard : ℝ) ≤ (N : ℝ) / ((y : ℝ) - 1) :=
    largePrimeSet_ncard_le N y hy
  change (S.ncard : ℝ) ≤ _
  have hb : (S.ncard : ℝ) ≤ (T.ncard : ℝ) + (U.ncard : ℝ) := by exact_mod_cast hbound
  exact hb.trans (add_le_add hsmall hlarge)

/-- Carmichael numbers have natural density zero; this does not refute the conjectured
logarithmic exponent, because `x^{1-o(1)}` may still be `o(x)`. -/
theorem counting_div_self_tendsto_zero :
    Tendsto (fun x : ℝ ↦ Erdos1057.carmichaelCounting x / x) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    have hn : 0 ≤ Erdos1057.carmichaelCounting x / x :=
      div_nonneg (Erdos1057Audit.counting_nonneg x) hx.le
    exact lt_of_lt_of_le ha hn
  · intro b hb
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (show 0 < b / 4 by linarith)
    let y : ℕ := q + 2
    have hy : 2 ≤ y := by dsimp [y]; omega
    have hden : (y : ℝ) - 1 = (q : ℝ) + 1 := by dsimp [y]; push_cast; ring
    have hr : (1 : ℝ) / ((y : ℝ) - 1) < b / 4 := by rw [hden]; exact hq
    have hdpos : 0 < (y : ℝ) - 1 := by rw [hden]; positivity
    let k : ℝ := (2 : ℝ) ^ (Nat.primesBelow y).card
    have hk : 0 ≤ k := by dsimp [k]; positivity
    filter_upwards [Filter.eventually_gt_atTop (max (1 : ℝ) (2 * k / b + 1))] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxpos : 0 < x := by linarith
    have hxk : 2 * k / b + 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hsmall : k < b * x / 2 := by
      have hdiv : 2 * k / b < x := by linarith
      have := (div_lt_iff₀ hb).mp hdiv
      linarith
    have hsecond : (x + 1) / ((y : ℝ) - 1) < b * x / 2 := by
      have hq' : (2 * x) * ((1 : ℝ) / ((y : ℝ) - 1)) < (2 * x) * (b / 4) :=
        mul_lt_mul_of_pos_left hr (by linarith)
      calc
        (x + 1) / ((y : ℝ) - 1) ≤ (2 * x) / ((y : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) hdpos.le
        _ = (2 * x) * (1 / ((y : ℝ) - 1)) := by ring
        _ < b * x / 2 := by nlinarith
    have hmono := Erdos1057Audit.counting_monotone (Nat.le_ceil x)
    have hbound := counting_le_two_pow_add_div ⌈x⌉₊ y hy
    have hceil : ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one hxpos.le
    have hC : Erdos1057.carmichaelCounting x ≤ k + (x + 1) / ((y : ℝ) - 1) := by
      calc
        Erdos1057.carmichaelCounting x ≤ Erdos1057.carmichaelCounting (⌈x⌉₊ : ℝ) := hmono
        _ ≤ k + ((⌈x⌉₊ : ℕ) : ℝ) / ((y : ℝ) - 1) := hbound
        _ ≤ k + (x + 1) / ((y : ℝ) - 1) := by
          simpa only [add_comm] using
            (add_le_add_left (div_le_div_of_nonneg_right hceil.le hdpos.le) k)
    apply (div_lt_iff₀ hxpos).mpr
    linarith

#print axioms counting_div_self_tendsto_zero

#print axioms smallPrimeProducts_card_le
#print axioms counting_le_two_pow_add_div

#print axioms reciprocal_telescoping
#print axioms largePrimeSet_ncard_le

#print axioms largePrimeSet_subset_candidates
#print axioms largePrimeSet_ncard_le_sum

end Erdos1057UpperIndep
