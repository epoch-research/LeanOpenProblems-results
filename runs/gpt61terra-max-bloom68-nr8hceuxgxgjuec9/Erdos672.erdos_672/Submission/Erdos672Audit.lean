import Submission.Erdos672KernelBounds

/-! Additional unconditional reductions: common kernels and index gaps. -/

open scoped BigOperators

namespace Erdos672Audit
open Erdos672HeightPartial

/-- In a primitive AP, any common divisor of two terms divides their index
    difference. No square-product hypothesis is needed. -/
theorem common_divisor_dvd_index_gap {n d i j a : ℕ}
    (hcop : n.gcd d = 1) (hi : a ∣ n+i*d) (hj : a ∣ n+j*d) : a ∣ j-i := by
  have ht : (n+i*d).Coprime d :=
    (Nat.coprime_add_mul_right_left n d i).2 hcop
  have ha : a.Coprime d := Nat.Coprime.coprime_dvd_left hi ht
  have hdif : a ∣ (j-i)*d := by
    have h := Nat.dvd_sub hj hi
    simpa only [Nat.add_sub_add_left, Nat.sub_mul] using h
  exact ha.dvd_of_dvd_mul_right hdif

/-- In particular a repeated squarefree core divides the index gap. -/
theorem repeated_core_dvd_index_gap {n d i j : ℕ} (hcop : n.gcd d = 1)
    (heq : squarefreeCore (n+i*d) = squarefreeCore (n+j*d)) :
    squarefreeCore (n+i*d) ∣ j-i := by
  apply common_divisor_dvd_index_gap hcop (squarefreeCore_dvd _)
  rw [heq]
  exact squarefreeCore_dvd _

/-- If a contiguous block has fewer cores than terms, its repeated pair
    supplies a bound for the first term of that block. -/
theorem height_of_core_collision_in_block {n d a L i j : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hij : i < j) (hai : a ≤ i)
    (hjb : j < a+L)
    (heq : squarefreeCore (n+i*d) = squarefreeCore (n+j*d)) :
    4*(n+a*d) < (L-1)^2*d^2 := by
  have hs : 4*(n+i*d) < ((j-i)*d)^2 :=
    earlier_term_height_of_same_squareclass hn hd hij
      (squarefreeCore_mul_squarePart (n+i*d))
      (by simpa only [← heq] using squarefreeCore_mul_squarePart (n+j*d))
  have hdist : j-i ≤ L-1 := by omega
  have hle : ((j-i)*d)^2 ≤ ((L-1)*d)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right d hdist) 2
  calc
    4*(n+a*d) ≤ 4*(n+i*d) := by nlinarith
    _ < ((j-i)*d)^2 := hs
    _ ≤ ((L-1)*d)^2 := hle
    _ = (L-1)^2*d^2 := by ring


/-- A squarefree number is either supported on the primes up to `b`, or
    it has a prime divisor exceeding `b`. -/
theorem squarefree_dvd_primorial_or_large_prime {a b : ℕ} (ha : Squarefree a) :
    a ∣ primorial b ∨ ∃ p, p.Prime ∧ p ∣ a ∧ b < p := by
  by_cases h : ∃ p, p.Prime ∧ p ∣ a ∧ b < p
  · exact Or.inr h
  · left
    have hsubset : a.primeFactors ⊆ (primorial b).primeFactors := by
      intro p hp
      obtain ⟨hpp, hpa, _⟩ := Nat.mem_primeFactors.mp hp
      have hle : p ≤ b := by
        by_contra hh
        exact h ⟨p, hpp, hpa, by omega⟩
      exact Nat.mem_primeFactors.mpr
        ⟨hpp, hpp.dvd_primorial_iff.mpr hle, primorial_ne_zero _⟩
    calc
      a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha).symm
      _ ∣ primorial b := (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _)).mpr hsubset

/-- Maximal number of distinct cores in a consecutive block: primes are
    counted both by the local block length and by their even total frequency. -/
def windowBudget (b k L : ℕ) : ℕ := (primorial b).divisors.card +
  ∑ p ∈ (Finset.range k).filter (fun p => p.Prime ∧ b < p),
    min (L ⌈/⌉ p) (2*((k ⌈/⌉ p)/2))

/-- Abstract set-cover form of the window incidence estimate. -/
theorem card_squarefree_set_le_windowBudget (s : Finset ℕ) (b k L : ℕ)
    (hsq : ∀ a ∈ s, Squarefree a)
    (hsupport : ∀ a ∈ s, ∀ p, p.Prime → p ∣ a → p < k)
    (hfreq : ∀ p, p.Prime → p < k → b < p →
      (s.filter fun a => p ∣ a).card ≤ min (L ⌈/⌉ p) (2*((k ⌈/⌉ p)/2))) :
    s.card ≤ windowBudget b k L := by
  classical
  let ps := (Finset.range k).filter (fun p => p.Prime ∧ b < p)
  let cover : ℕ → Finset ℕ := fun p => s.filter (fun a => p ∣ a)
  have hsubset : s ⊆ (primorial b).divisors ∪ ps.biUnion cover := by
    intro a ha
    rcases squarefree_dvd_primorial_or_large_prime (b := b) (hsq a ha) with
      hsmall | ⟨p, hp, hpa, hpbig⟩
    · exact Finset.mem_union.mpr
        (Or.inl (Nat.mem_divisors.mpr ⟨hsmall, primorial_ne_zero _⟩))
    · have hpk := hsupport a ha p hp hpa
      have hpmem : p ∈ ps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp, hpbig⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨p, hpmem, Finset.mem_filter.mpr ⟨ha, hpa⟩⟩))
  have hsum : (∑ p ∈ ps, (cover p).card) ≤
      ∑ p ∈ ps, min (L ⌈/⌉ p) (2*((k ⌈/⌉ p)/2)) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpk, hprime, hpbig⟩ := Finset.mem_filter.mp hp
    exact hfreq p hprime (Finset.mem_range.mp hpk) hpbig
  calc
    s.card ≤ ((primorial b).divisors ∪ ps.biUnion cover).card := Finset.card_le_card hsubset
    _ ≤ (primorial b).divisors.card + (ps.biUnion cover).card := Finset.card_union_le _ _
    _ ≤ (primorial b).divisors.card + ∑ p ∈ ps, (cover p).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ windowBudget b k L := Nat.add_le_add_left hsum _

/-- If the incidence budget of a block is smaller than its length, that
    block contains a repeated core. -/
theorem repeated_core_in_window {n d k q a L : ℕ} (b : ℕ)
    (hn : 0 < n) (hcop : n.gcd d = 1) (hbound : a+L ≤ k)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2)
    (hbudget : windowBudget b k L < L) :
    ∃ i j, a ≤ i ∧ i < j ∧ j < a+L ∧
      squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  classical
  let f : ℕ → ℕ := fun i => squarefreeCore (n+(a+i)*d)
  have hnotinj : ¬ Set.InjOn f (Finset.range L : Set ℕ) := by
    intro hinj
    let s := (Finset.range L).image f
    have hcard : s.card = L := by
      dsimp [s]
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsq : ∀ x ∈ s, Squarefree x := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact squarefreeCore_squarefree _
    have hsupport : ∀ x ∈ s, ∀ p, p.Prime → p ∣ x → p < k := by
      intro x hx p hp hpa
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : a+i < k := by have := Finset.mem_range.mp hi; omega
      exact (squarefreeCore_prime_support hn hcop hi' hp hprod hpa).1
    have hfreq : ∀ p, p.Prime → p < k → b < p →
        (s.filter fun x => p ∣ x).card ≤
          min (L ⌈/⌉ p) (2*((k ⌈/⌉ p)/2)) := by
      intro p hp _ _
      have himage : (s.filter fun x => p ∣ x).card =
          ((Finset.range L).filter fun i => p ∣ f i).card := by
        dsimp [s]
        rw [Finset.filter_image]
        apply Finset.card_image_of_injOn
        intro i hi j hj heq
        exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 heq
      rw [himage]
      apply le_min
      · have hlocal : (n+a*d).gcd d = 1 :=
          (Nat.coprime_add_mul_right_left n d a).2 hcop
        have hs : (Finset.range L).filter (fun i => p ∣ f i) ⊆
            (Finset.range L).filter (fun i => p ∣ (n+a*d)+i*d) := by
          intro i hi
          obtain ⟨hiL, hpfi⟩ := Finset.mem_filter.mp hi
          apply Finset.mem_filter.mpr
          refine ⟨hiL, ?_⟩
          have hh := hpfi.trans (squarefreeCore_dvd (n+(a+i)*d))
          simpa only [add_mul, Nat.add_assoc] using hh
        exact (Finset.card_le_card hs).trans (ap_prime_term_frequency_le_ceil hlocal hp)
      · let src := (Finset.range L).filter (fun i => p ∣ f i)
        let dst := (Finset.range k).filter (fun j => p ∣ squarefreeCore (n+j*d))
        have hmap : Set.MapsTo (fun i : ℕ => a+i) (src : Set ℕ) (dst : Set ℕ) := by
          intro i hi
          obtain ⟨hiL, hpf⟩ := Finset.mem_filter.mp hi
          change a+i ∈ dst
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hiL; omega), hpf⟩
        have hinj' : Set.InjOn (fun i : ℕ => a+i) (src : Set ℕ) := by
          intro i _ j _ h
          change a+i = a+j at h
          omega
        have hle := Finset.card_le_card_of_injOn (fun i : ℕ => a+i) hmap hinj'
        exact hle.trans (ap_squarefreeCore_frequency_le hn hcop hp hprod)
    have hle := card_squarefree_set_le_windowBudget s b k L hsq hsupport hfreq
    omega
  simp only [Set.InjOn] at hnotinj
  push Not at hnotinj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hnotinj
  have hi' : i < L := Finset.mem_range.mp hi
  have hj' : j < L := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨a+i, a+j, by omega, by omega, by omega, heq⟩
  · exact ⟨a+j, a+i, by omega, by omega, by omega, heq.symm⟩

/-- The number of *distinct* cores satisfies the global prime incidence
    bound, even when the core map is not injective. -/
theorem distinct_core_count_le_incidence {n d k q : ℕ} (b : ℕ)
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    ((Finset.range k).image fun i => squarefreeCore (n+i*d)).card ≤
      primeIncidenceBudget b k := by
  classical
  let f : ℕ → ℕ := fun i => squarefreeCore (n+i*d)
  let s := (Finset.range k).image f
  have hsq : ∀ a ∈ s, Squarefree a := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact squarefreeCore_squarefree _
  have hsupport : ∀ a ∈ s, ∀ p, p.Prime → p ∣ a → p < k := by
    intro a ha p hp hpa
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact (squarefreeCore_prime_support hn hcop (Finset.mem_range.mp hi) hp hprod hpa).1
  have hfreq : ∀ p, p.Prime → p < k → b < p →
      (s.filter fun a => p ∣ a).card ≤ 2*((k ⌈/⌉ p)/2) := by
    intro p hp _ _
    have himage : (s.filter fun a => p ∣ a).card ≤
        ((Finset.range k).filter fun i => p ∣ f i).card := by
      dsimp [s]
      rw [Finset.filter_image]
      exact Finset.card_image_le
    exact himage.trans (ap_squarefreeCore_frequency_le hn hcop hp hprod)
  exact card_squarefree_set_le_primeIncidenceBudget s b k hsq hsupport hfreq

set_option maxRecDepth 8192 in
/-- The global core count at length 110 is at most 94. -/
theorem incidence_budget_110 : primeIncidenceBudget 7 110 = 94 := by decide

/-- A square-product counterexample at length 110 has at most 94 distinct
    squarefree cores. -/
theorem distinct_core_count_110 {n d q : ℕ} (hn : 0 < n)
    (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range 110, (n+j*d)) = q^2) :
    ((Finset.range 110).image fun i => squarefreeCore (n+i*d)).card ≤ 94 := by
  have h := distinct_core_count_le_incidence 7 hn hcop hprod
  simpa only [incidence_budget_110] using h

set_option maxRecDepth 8192 in
/-- Exact small-prime counting certificate for the first open square length. -/
theorem window_budget_110 : windowBudget 7 110 81 = 80 := by decide

/-- Sharpened height for the first square length not settled by the published
    k<110 theorem. This is conditional only on a hypothetical square product. -/
theorem height_110 {n d q : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range 110, (n+j*d)) = q^2) :
    4*(n+29*d) < 6400*d^2 := by
  obtain ⟨i,j,hai,hij,hjb,heq⟩ := repeated_core_in_window (a := 29) (L := 81) 7
    hn hcop (by decide) hprod (by rw [window_budget_110]; decide)
  have h := height_of_core_collision_in_block hn hd hij hai hjb heq
  norm_num at h ⊢
  exact h

#print axioms common_divisor_dvd_index_gap
#print axioms repeated_core_dvd_index_gap
#print axioms distinct_core_count_110
#print axioms repeated_core_in_window
#print axioms window_budget_110
#print axioms height_110
end Erdos672Audit
