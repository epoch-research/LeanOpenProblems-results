import Submission.TailResidues138
import Submission.ExactTail138
import Submission.TailGaps138
import Submission.TailPrimeCount138

/-!
# Large-prime subset sums and a van der Waerden lower bound

For every prime cutoff, all sufficiently large integers are a sum of distinct
primes above that cutoff and an offset at most two. Together with the checked
prime-product construction, this yields the eventual lower bound
`W(k) > (1 - ε) (k - 1) 2^(k - 1)` for every `ε > 0`.
This remains an exponential bound and does not settle Erdős Problem 138.
-/

open Finset Filter
open scoped BigOperators Topology

namespace TailComplete138

noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma p_strict : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma p_prime (i : ℕ) : (p i).Prime := Nat.prime_nth_prime i

lemma p_index_lower (i : ℕ) : i + 2 ≤ p i := Nat.add_two_le_nth_prime i

lemma primeCounting_le_succ (n : ℕ) : Nat.primeCounting n ≤ n + 1 := by
  have h := Finset.card_filter_le (Finset.range (n + 1)) Nat.Prime
  simpa only [← Nat.primesLE_eq_filter_range, Nat.primesLE_card_eq_primeCounting,
    Finset.card_range] using h

lemma primeCounting_sub_le (a b : ℕ) :
    Nat.primeCounting a ≤ (a.primesLE \ b.primesLE).card + Nat.primeCounting b := by
  have h := Finset.card_sdiff_add_card_inter a.primesLE b.primesLE
  have hle : (a.primesLE ∩ b.primesLE).card ≤ b.primesLE.card :=
    Finset.card_le_card Finset.inter_subset_right
  simp only [Nat.primesLE_card_eq_primeCounting] at *
  omega

/-- A large collection of disjoint prime pairs with a common short gap. -/
theorem large_prime_pair_family (t : ℕ) (ht : 100 ≤ t)
    (hcount : t ^ 11 ≤ 4 * Nat.primeCounting (t ^ 12)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ t ^ 2 ∧ ∃ I : Finset ℕ,
      I ⊆ Finset.Ico (t ^ 8) ((Nat.primeCounting (t ^ 12) - 1) / 2) ∧
      4 * t ^ 8 + t ^ 6 ≤ I.card ∧ ∀ i ∈ I, TailGaps.gap p i = d := by
  let X := t ^ 12
  let D := t ^ 2
  let L := t ^ 8
  let M := 4 * t ^ 8 + t ^ 6
  let U := (Nat.primeCounting X - 1) / 2
  have ht0 : 0 < t := by omega
  have hD : 0 < D := by dsimp [D]; positivity
  have hp8 : 0 < t ^ 8 := by positivity
  have hp10 : 0 < t ^ 10 := by positivity
  have h8le10 : t ^ 8 ≤ t ^ 10 := Nat.pow_le_pow_right ht0 (by omega)
  have h100 : 100 * t ^ 10 ≤ t ^ 11 := by
    have hh := Nat.mul_le_mul_right (t ^ 10) ht
    simpa [Nat.pow_succ, Nat.mul_comm] using hh
  have hmp : 0 < Nat.primeCounting X := by
    dsimp [X]
    have : 0 < t ^ 11 := by positivity
    omega
  have hUbound : p (2 * U) ≤ X := by
    have hu : 2 * U < Nat.primeCounting X := by
      dsimp [U]
      omega
    have hlt := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := X + 1)
      (by simpa [Nat.primeCounting, Nat.primeCounting'] using hu)
    change p (2 * U) < X + 1 at hlt
    omega
  have hdiv : X / D = t ^ 10 := by
    dsimp [X, D]
    have heq : t ^ 12 = t ^ 10 * t ^ 2 := by rw [← pow_add]
    rw [heq, Nat.mul_div_cancel _ (by positivity)]
  have hdm : D * M = 4 * t ^ 10 + t ^ 8 := by
    dsimp [D, M]
    have h1 : t ^ 2 * t ^ 8 = t ^ 10 := by rw [← pow_add]
    have h2 : t ^ 2 * t ^ 6 = t ^ 8 := by rw [← pow_add]
    nlinarith only [h1, h2]
  have hUl : L ≤ U := by
    dsimp [L, U, X] at *
    omega
  have hsize : X / D + D * M ≤ U - L := by
    rw [hdiv, hdm]
    dsimp [L, M, U, X] at *
    omega
  obtain ⟨d, hdpos, hdle, I, hI, hcard, hgap⟩ :=
    TailGaps.many_equal_gaps p p_strict L U X D M hD hUl hUbound hsize
  exact ⟨d, hdpos, hdle, I, hI, hcard, hgap⟩

/-- There are enough prime residue generators in the small reserve. -/
theorem reserve_primes (t d : ℕ) (ht : 100 ≤ t) (hd : 0 < d) (hdle : d ≤ t ^ 2)
    (hcount : t ^ 5 ≤ 4 * Nat.primeCounting (t ^ 6)) :
    ∃ S : Finset ℕ, S.card = d - 1 ∧
      (∀ q ∈ S, q.Prime ∧ t ^ 2 < q ∧ q ≤ t ^ 6) := by
  classical
  let R := (t ^ 6).primesLE \ (t ^ 2).primesLE
  have hgap : Nat.primeCounting (t ^ 6) ≤ R.card + Nat.primeCounting (t ^ 2) :=
    primeCounting_sub_le _ _
  have hsmall : Nat.primeCounting (t ^ 2) ≤ t ^ 2 + 1 := primeCounting_le_succ _
  have htpos : 0 < t := by omega
  have h2pos : 0 < t ^ 2 := by positivity
  have hpow : 100 * t ^ 2 ≤ t ^ 5 := by
    have hmul := Nat.mul_le_mul_right (t ^ 2) ht
    have heq : t * t ^ 2 = t ^ 3 := by rw [pow_succ]; ring
    rw [heq] at hmul
    exact hmul.trans (Nat.pow_le_pow_right htpos (by omega))
  have hRcard : d - 1 ≤ R.card := by omega
  obtain ⟨S, hSR, hScard⟩ := Finset.exists_subset_card_eq hRcard
  refine ⟨S, hScard, ?_⟩
  intro q hq
  have hqR := hSR hq
  obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hqR
  have hup' := Nat.mem_primesLE.mp hup
  have hqlo : t ^ 2 < q := by
    by_contra hh
    apply hnot
    exact Nat.mem_primesLE.mpr ⟨by omega, hup'.2⟩
  exact ⟨hup'.2, hqlo, hup'.1⟩

/-- The primes in the middle range have enough total mass to double the
    largest scale. -/
theorem middle_prime_mass (t : ℕ) (ht : 100 ≤ t)
    (hcount : t ^ 7 ≤ 4 * Nat.primeCounting (t ^ 8)) :
    2 * t ^ 12 ≤ ((t ^ 8).primesLE \ (t ^ 6).primesLE).sum id := by
  classical
  let C := (t ^ 8).primesLE \ (t ^ 6).primesLE
  have hgap : Nat.primeCounting (t ^ 8) ≤ C.card + Nat.primeCounting (t ^ 6) :=
    primeCounting_sub_le _ _
  have hsmall : Nat.primeCounting (t ^ 6) ≤ t ^ 6 + 1 := primeCounting_le_succ _
  have h6pos : 0 < t ^ 6 := by positivity
  have hpow : 100 * t ^ 6 ≤ t ^ 7 := by
    have hh := Nat.mul_le_mul_right (t ^ 6) ht
    simpa [Nat.pow_succ, Nat.mul_comm] using hh
  have hcard : 2 * t ^ 6 ≤ C.card := by omega
  have heach : ∀ q ∈ C, t ^ 6 ≤ q := by
    intro q hq
    obtain ⟨hq8, hqnot⟩ := Finset.mem_sdiff.mp hq
    have hp := (Nat.mem_primesLE.mp hq8).2
    by_contra hh
    apply hqnot
    exact Nat.mem_primesLE.mpr ⟨by omega, hp⟩
  have hsum : C.card * t ^ 6 ≤ C.sum id := by
    have hh : (∑ _q ∈ C, t ^ 6) ≤ C.sum id := by
      apply Finset.sum_le_sum
      intro q hq
      exact heach q hq
    simpa using hh
  have hmul := Nat.mul_le_mul_right (t ^ 6) hcard
  have hpow12 : t ^ 6 * t ^ 6 = t ^ 12 := by rw [← pow_add]
  change 2 * t ^ 12 ≤ C.sum id
  nlinarith only [hmul, hsum, hpow12]

/-- The prime window at a good scale extends to exact subset sums, and its
    starting point is bounded by a fixed polynomial in the scale. -/
theorem prime_tail_for_good_scale_exact (lo t : ℕ) (ht : 100 ≤ t) (hlo : lo ≤ t)
    (hc6 : t ^ 5 ≤ 4 * Nat.primeCounting (t ^ 6))
    (hc8 : t ^ 7 ≤ 4 * Nat.primeCounting (t ^ 8))
    (hc12 : t ^ 11 ≤ 4 * Nat.primeCounting (t ^ 12)) :
    ∃ a : ℕ, a ≤ t ^ 25 ∧ ∀ n, a ≤ n → ∃ P : Finset ℕ,
      (∀ q ∈ P, q.Prime ∧ lo ≤ q) ∧ n = ∑ q ∈ P, q := by
  classical
  obtain ⟨d, hd, hdle, I, hI, hIcard, hgap⟩ := large_prime_pair_family t ht hc12
  obtain ⟨S, hScard, hS⟩ := reserve_primes t d ht hd hdle hc6
  let l : ℕ → ℕ := fun i => p (2*i)
  let r : ℕ → ℕ := fun i => p (2*i+1)
  let Pair := I.image l ∪ I.image r
  let A := S ∪ Pair
  let C := (t ^ 8).primesLE \ (t ^ 6).primesLE
  let a := I.sum l + d * t ^ 6
  let b := I.sum l + d * I.card
  have ht0 : 0 < t := by omega
  have ht2 : t ≤ t ^ 2 := by
    simpa using Nat.pow_le_pow_right ht0 (show 1 ≤ 2 by omega)
  have ht6 : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right ht0 (by omega)
  have ht8 : t ^ 6 ≤ t ^ 8 := Nat.pow_le_pow_right ht0 (by omega)
  have ht12 : t ^ 8 ≤ t ^ 12 := Nat.pow_le_pow_right ht0 (by omega)
  have hSprime : ∀ q ∈ S, q.Prime ∧ lo ≤ q ∧ q ≤ t ^ 12 := by
    intro q hq
    obtain ⟨hprime, hqlo, hqhi⟩ := hS q hq
    exact ⟨hprime, by omega, by omega⟩
  have hSlow : ∀ q ∈ S, q ≤ t ^ 6 := fun q hq => (hS q hq).2.2
  have hunit : ∀ q ∈ S, IsUnit (q : ZMod d) := by
    intro q hq
    have hqprime := (hS q hq).1
    have hqbig := (hS q hq).2.1
    apply (ZMod.isUnit_iff_coprime q d).2
    apply (hqprime.coprime_iff_not_dvd).2
    exact Nat.not_dvd_of_pos_of_lt hd (by omega)
  have hscard : d ≤ S.card + 1 := by omega
  have hssum : S.sum id ≤ d * t ^ 6 := by
    have hbound : S.sum id ≤ S.card * t ^ 6 := by
      have hh : S.sum id ≤ ∑ _q ∈ S, t ^ 6 := by
        apply Finset.sum_le_sum
        intro q hq
        exact hSlow q hq
      simpa using hh
    exact hbound.trans (Nat.mul_le_mul_right _ (by omega))
  have hlinj : Set.InjOn l I := by
    intro i hi j hj hij
    have hij' : 2*i = 2*j := p_strict.injective hij
    omega
  have hrinj : Set.InjOn r I := by
    intro i hi j hj hij
    have hij' : 2*i+1 = 2*j+1 := p_strict.injective hij
    omega
  have hcross : Disjoint (I.image l) (I.image r) := by
    apply Finset.disjoint_left.mpr
    intro q hql hqr
    obtain ⟨i, hi, hli⟩ := Finset.mem_image.mp hql
    obtain ⟨j, hj, hrj⟩ := Finset.mem_image.mp hqr
    have hh : 2*i = 2*j+1 := p_strict.injective (hli.trans hrj.symm)
    omega
  have hgap' : ∀ i ∈ I, r i = l i + d := by
    intro i hi
    have hlt : l i < r i := p_strict (by omega)
    have hg := hgap i hi
    dsimp [TailGaps.gap, l, r] at *
    omega
  have hUbound : p (2 * ((Nat.primeCounting (t ^ 12) - 1) / 2)) ≤ t ^ 12 := by
    have hmp : 0 < Nat.primeCounting (t ^ 12) := by
      have : 0 < t ^ 11 := by positivity
      omega
    have hu : 2 * ((Nat.primeCounting (t ^ 12) - 1) / 2) < Nat.primeCounting (t ^ 12) := by omega
    have hlt :
        p (2 * ((Nat.primeCounting (t ^ 12) - 1) / 2)) < t ^ 12 + 1 := by
      apply Nat.nth_lt_of_lt_count
      simpa [Nat.primeCounting, Nat.primeCounting'] using hu
    omega
  have hlower : ∀ i ∈ I, t ^ 8 < l i ∧ t ^ 8 < r i := by
    intro i hi
    have hiL := (Finset.mem_Ico.mp (hI hi)).1
    have hh := p_index_lower (2*i)
    have hlt : l i < r i := p_strict (by omega)
    dsimp [l] at *
    omega
  have hupper : ∀ i ∈ I, l i ≤ t ^ 12 ∧ r i ≤ t ^ 12 := by
    intro i hi
    have hiU := (Finset.mem_Ico.mp (hI hi)).2
    have hl := p_strict.monotone (show 2*i ≤ 2 * ((Nat.primeCounting (t ^ 12) - 1) / 2) by omega)
    have hr := p_strict.monotone (show 2*i+1 ≤ 2 * ((Nat.primeCounting (t ^ 12) - 1) / 2) by omega)
    exact ⟨hl.trans hUbound, hr.trans hUbound⟩
  have hpairprime : ∀ q ∈ Pair, q.Prime ∧ lo ≤ q ∧ q ≤ t ^ 12 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p_prime _, by have hh := (hlower i hi).1; omega, (hupper i hi).1⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨p_prime _, by have hh := (hlower i hi).2; omega, (hupper i hi).2⟩
  have hpairlow : ∀ q ∈ Pair, t ^ 8 < q := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact (hlower i hi).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact (hlower i hi).2
  have hdis : Disjoint S Pair := by
    apply Finset.disjoint_left.mpr
    intro q hqS hqP
    have hs := hSlow q hqS
    have hp := hpairlow q hqP
    omega
  have hcover : TailResidues.Covers A a b := by
    exact TailResidues.pair_residue_window I S l r d (t ^ 6) hd hlinj hrinj hcross
      hgap' hdis hunit hscard hssum
  have hwidth : a + 4 * t ^ 8 ≤ b := by
    have hm := Nat.mul_le_mul_left d hIcard
    have hd4 : 4 * t ^ 8 ≤ d * (4 * t ^ 8) := by
      simpa using Nat.mul_le_mul_right (4 * t ^ 8) (show 1 ≤ d by omega)
    dsimp [a, b]
    nlinarith only [hm, hd4]
  have hCprop : ∀ q ∈ C, q.Prime ∧ lo ≤ q ∧ q ≤ t ^ 12 := by
    intro q hq
    obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hq
    have hup' := Nat.mem_primesLE.mp hup
    have hqlo : t ^ 6 < q := by
      by_contra hh
      exact hnot (Nat.mem_primesLE.mpr ⟨by omega, hup'.2⟩)
    exact ⟨hup'.2, by omega, by omega⟩
  have hCmid : ∀ q ∈ C, t ^ 6 < q ∧ q ≤ t ^ 8 := by
    intro q hq
    obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hq
    have hup' := Nat.mem_primesLE.mp hup
    have hqlo : t ^ 6 < q := by
      by_contra hh
      exact hnot (Nat.mem_primesLE.mpr ⟨by omega, hup'.2⟩)
    exact ⟨hqlo, hup'.1⟩
  have hAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro q hqA hqC
    have hmid := hCmid q hqC
    rcases Finset.mem_union.mp hqA with hqS | hqP
    · have hh := hSlow q hqS
      omega
    · have hh := hpairlow q hqP
      omega
  have hCwidth : ∀ q ∈ C, a + q ≤ b + 1 := by
    intro q hq
    have hh := (hCmid q hq).2
    omega
  have hcover' : TailResidues.Covers (A ∪ C) a (b + C.sum id) :=
    TailResidues.covers_add_finset A C a b hAC (by omega) hCwidth hcover
  have hmass : 2 * t ^ 12 ≤ C.sum id := middle_prime_mass t ht hc8
  have hAprop : ∀ q ∈ A ∪ C, q.Prime ∧ lo ≤ q ∧ q ≤ t ^ 12 := by
    intro q hq
    rcases Finset.mem_union.mp hq with hqA | hqC
    · rcases Finset.mem_union.mp hqA with hqS | hqP
      · exact hSprime q hqS
      · exact hpairprime q hqP
    · exact hCprop q hqC
  have hU : (Nat.primeCounting (t ^ 12) - 1) / 2 ≤ t ^ 12 + 1 := by
    have hh := primeCounting_le_succ (t ^ 12)
    omega
  have hcardBound : I.card ≤ t ^ 12 + 1 := by
    calc
      I.card ≤ (Finset.range (t ^ 12 + 1)).card := by
        apply Finset.card_le_card
        intro i hi
        apply Finset.mem_range.mpr
        have hh := (Finset.mem_Ico.mp (hI hi)).2
        omega
      _ = t ^ 12 + 1 := Finset.card_range _
  have hsumBound : I.sum l ≤ (t ^ 12 + 1) * t ^ 12 := by
    have hh : I.sum l ≤ I.card * t ^ 12 := by
      have hh' : I.sum l ≤ ∑ _i ∈ I, t ^ 12 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (hupper i hi).1
      simpa using hh'
    exact hh.trans (Nat.mul_le_mul_right _ hcardBound)
  have hgapBound : d * t ^ 6 ≤ t ^ 8 := by
    have hh := Nat.mul_le_mul_right (t ^ 6) hdle
    have heq : t ^ 2 * t ^ 6 = t ^ 8 := by rw [← pow_add]
    simpa only [heq] using hh
  have h12le24 : t ^ 12 ≤ t ^ 24 := Nat.pow_le_pow_right ht0 (by omega)
  have h8le24 : t ^ 8 ≤ t ^ 24 := Nat.pow_le_pow_right ht0 (by omega)
  have hpow24 : t ^ 12 * t ^ 12 = t ^ 24 := by rw [← pow_add]
  have hpow25 : t * t ^ 24 = t ^ 25 := by rw [pow_succ]; ring
  have hbig : 100 * t ^ 24 ≤ t ^ 25 := by
    have hh := Nat.mul_le_mul_right (t ^ 24) ht
    simpa only [hpow25] using hh
  have hbound : a ≤ t ^ 25 := by
    dsimp [a]
    nlinarith only [hsumBound, hgapBound, h12le24, h8le24, hpow24, hbig]
  refine ⟨a, hbound, ?_⟩
  apply ExactTail138.prime_tail_from_window lo (t ^ 12) a (b + C.sum id) (A ∪ C)
  · positivity
  · omega
  · omega
  · omega
  · exact hAprop
  · exact hcover'

/-- The previous offset formulation follows from the exact prime-sum window. -/
theorem prime_tail_for_good_scale (lo t : ℕ) (ht : 100 ≤ t) (hlo : lo ≤ t)
    (hc6 : t ^ 5 ≤ 4 * Nat.primeCounting (t ^ 6))
    (hc8 : t ^ 7 ≤ 4 * Nat.primeCounting (t ^ 8))
    (hc12 : t ^ 11 ≤ 4 * Nat.primeCounting (t ^ 12)) :
    ∃ a : ℕ, ∀ n, a ≤ n → ∃ s : ℕ, s ≤ 2 ∧ ∃ P : Finset ℕ,
      (∀ q ∈ P, q.Prime ∧ lo ≤ q) ∧ n = s + ∑ q ∈ P, q := by
  obtain ⟨a, _, ha⟩ := prime_tail_for_good_scale_exact lo t ht hlo hc6 hc8 hc12
  refine ⟨a, ?_⟩
  intro n hn
  obtain ⟨P, hP, hnP⟩ := ha n hn
  exact ⟨0, by omega, P, hP, by simpa using hnP⟩

/-- The three prime-counting estimates hold together at all large scales. -/
theorem good_scale_eventually : ∀ᶠ t : ℕ in atTop,
    100 ≤ t ∧
    t ^ 5 ≤ 4 * Nat.primeCounting (t ^ 6) ∧
    t ^ 7 ≤ 4 * Nat.primeCounting (t ^ 8) ∧
    t ^ 11 ≤ 4 * Nat.primeCounting (t ^ 12) := by
  filter_upwards [eventually_ge_atTop (100 : ℕ),
    TailPrimeCount.primeCounting_power 6 (by omega),
    TailPrimeCount.primeCounting_power 8 (by omega),
    TailPrimeCount.primeCounting_power 12 (by omega)] with t ht h6 h8 h12
  exact ⟨ht, by simpa using h6, by simpa using h8, by simpa using h12⟩

/-- Every sufficiently large integer is an exact sum of distinct primes above
    any given cutoff. No small additive offset is needed. -/
theorem exact_prime_tail_complete (lo : ℕ) :
    ∃ a : ℕ, ∀ n, a ≤ n → ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ lo ≤ p) ∧ n = ∑ p ∈ P, p := by
  have he := good_scale_eventually.and (eventually_ge_atTop lo)
  obtain ⟨t, ⟨ht, hc6, hc8, hc12⟩, hlo⟩ := he.exists
  obtain ⟨a, _, ha⟩ := prime_tail_for_good_scale_exact lo t ht hlo hc6 hc8 hc12
  exact ⟨a, ha⟩

/-- Every sufficiently large integer is a sum of distinct primes above any
    fixed cutoff, plus an integer at most two. -/
theorem prime_tail_complete : NearPower138.PrimeTailComplete := by
  intro lo
  obtain ⟨a, ha⟩ := exact_prime_tail_complete lo
  refine ⟨a, ?_⟩
  intro n hn
  obtain ⟨P, hP, hnP⟩ := ha n hn
  exact ⟨0, by omega, P, hP, by simpa using hnP⟩

/-- At every sufficiently large scale, the normalized lower bound has an
    explicit exponentially small error for all lengths above `t ^ 25`. -/
theorem near_power_at_scale : ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t ^ 25 ≤ n →
    (1 - 2 * (1 / 2 : ℝ) ^ t) * (n : ℝ) * (2 : ℝ) ^ n <
      (Erdos138.W (1 + n) : ℝ) := by
  filter_upwards [good_scale_eventually] with t ht
  obtain ⟨ht100, hc6, hc8, hc12⟩ := ht
  intro n hn
  obtain ⟨a, ha, hrep⟩ := prime_tail_for_good_scale_exact t t ht100 le_rfl hc6 hc8 hc12
  obtain ⟨P, hP, hsum⟩ := hrep n (ha.trans hn)
  have h := Product138Checked.prime_product_near_power P
    (fun p hp => (hP p hp).1) t (fun p hp => (hP p hp).2) 0 (by omega)
  simpa only [zero_add, ← hsum] using h

/-- Uniform asymptotic strengthening of the elementary Berlekamp bound.
    This is an exponential lower bound and does not settle Erdős 138. -/
theorem normalized_eventually_above {b : ℝ} (hb : b < 1) :
    ∀ᶠ k : ℕ in atTop, b < NearPower138.normalized k :=
  NearPower138.normalized_eventually_above_of_prime_tails prime_tail_complete hb

/-- For any positive epsilon, the Berlekamp-scale lower bound holds at
    every sufficiently large progression length. -/
theorem eventually_near_berlekamp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (1 - ε) * (((k - 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (k - 1) < (Erdos138.W k : ℝ) := by
  have he := normalized_eventually_above (b := 1 - ε) (by linarith)
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with k hk hk2
  have hden : 0 < (((k - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k - 1)) := by
    have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < k - 1 by omega)
    positivity
  unfold NearPower138.normalized at hk
  have hb := (lt_div_iff₀ hden).mp hk
  simpa only [mul_assoc] using hb

#print axioms eventually_near_berlekamp


#print axioms prime_tail_complete
#print axioms normalized_eventually_above


#print axioms large_prime_pair_family
#print axioms reserve_primes
#print axioms middle_prime_mass
#print axioms prime_tail_for_good_scale
end TailComplete138
