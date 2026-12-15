import Submission.CollisionBounds

/-!
# Exact gap-two factorial collisions

The original support uses `1 ≤ k < p`.  This file counts only collisions
`n! ≡ (n+2)! (mod p)` whose two indices lie in that interval.  For odd prime
moduli, the affine map `n ↦ 2n+3` identifies these collisions with square
roots of the discriminant 5 in `ZMod p`.  These are finite auxiliary facts,
not a proof of the Erdős 478 asymptotic statement.
-/

open Finset Polynomial
open scoped Topology

namespace Erdos478

/-- Gap-two collisions among the positive factorial indices below `p`. -/
def gapTwoCollisions (p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (p - 2)).filter
    (fun n => n.factorial % p = (n + 2).factorial % p)

/-- The definition has exactly the specified index bounds and congruence. -/
theorem mem_gapTwoCollisions (p n : ℕ) :
    n ∈ gapTwoCollisions p ↔
      1 ≤ n ∧ n + 2 < p ∧ n.factorial % p = (n + 2).factorial % p := by
  simp only [gapTwoCollisions, Finset.mem_filter, Finset.mem_Ico]
  omega

/-- For modulus greater than 2, allowing the index 0 adds no collision. -/
theorem gapTwoCollisions_eq_factorialGapCollisions (p : ℕ) (hp : 2 < p) :
    gapTwoCollisions p = factorialGapCollisions p 2 := by
  ext n
  simp only [gapTwoCollisions, factorialGapCollisions, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hn, hnlt⟩, hc⟩
    exact ⟨⟨Nat.zero_le _, hnlt⟩, hc⟩
  · rintro ⟨⟨hn, hnlt⟩, hc⟩
    have hn0 : n ≠ 0 := by
      intro h
      subst n
      have hm1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : 2 % p = 2 := Nat.mod_eq_of_lt hp
      norm_num [Nat.factorial, hm1, hm2] at hc
    exact ⟨⟨by omega, hnlt⟩, hc⟩

/-- The collision polynomial for gap two is `(X+1)(X+2)-1`. -/
theorem factorialCollisionPolynomial_eval_two (R : Type*) [CommRing R] (x : R) :
    (factorialCollisionPolynomial R 2).eval x = (x + 1) * (x + 2) - 1 := by
  have h0 : factorialGapPolynomial R 0 = 1 := by simp [factorialGapPolynomial]
  have h1 : factorialGapPolynomial R 1 = X + 1 := by
    simpa [h0] using factorialGapPolynomial_succ R 0
  have h2 : factorialGapPolynomial R 2 = (X + 1) * (X + C (2 : R)) := by
    simpa [h1] using factorialGapPolynomial_succ R 1
  simp [factorialCollisionPolynomial, h2]

/-- At an odd prime, 2 is nonzero in the residue field. -/
theorem two_ne_zero_zmod_of_odd_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  have hlt : 2 < p := by have := hp.two_le; omega
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hlt) hd

/-- Completing the square gives the gap-two discriminant equation. -/
theorem factorialCollisionPolynomial_eval_two_eq_zero_iff (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (x : ZMod p) :
    (factorialCollisionPolynomial (ZMod p) 2).eval x = 0 ↔ (2 * x + 3) ^ 2 = 5 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd_prime p hp hp2
  have h4 : (4 : ZMod p) ≠ 0 := by
    convert mul_ne_zero h2 h2 using 1; norm_num
  rw [factorialCollisionPolynomial_eval_two]
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    have hmul : (4 : ZMod p) * ((x + 1) * (x + 2) - 1) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_left h4

/-- Counting gap-two collisions is exactly counting square roots of 5. -/
theorem gapTwoCollisions_card_eq_card_sqrt_five (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    letI : Fact p.Prime := ⟨hp⟩
    (gapTwoCollisions p).card = {y : ZMod p | y ^ 2 = 5}.toFinset.card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hlt : 2 < p := by have := hp.two_le; omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd_prime p hp hp2
  have hright (y : ZMod p) : 2 * ((y - 3) / 2) + 3 = y := by
    field_simp; ring
  have hleft (x : ZMod p) : (2 * x + 3 - 3) / 2 = x := by
    field_simp; ring
  rw [gapTwoCollisions_eq_factorialGapCollisions p hlt,
    factorialGapCollisions_card_eq_roots p 2 hp]
  apply Finset.card_bij' (s := factorialCollisionRoots p 2)
    (t := {y : ZMod p | y ^ 2 = 5}.toFinset)
    (fun x _ => 2 * x + 3) (fun y _ => (y - 3) / 2)
  · intro x hx
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
    exact (factorialCollisionPolynomial_eval_two_eq_zero_iff p hp hp2 x).mp
      ((mem_factorialCollisionRoots p 2 hp.pos x).mp hx)
  · intro y hy
    apply (mem_factorialCollisionRoots p 2 hp.pos _).mpr
    apply (factorialCollisionPolynomial_eval_two_eq_zero_iff p hp hp2 _).mpr
    have hy' : y ^ 2 = 5 := by simpa only [Set.mem_toFinset, Set.mem_ofPred_eq] using hy
    simpa only [hright y] using hy'
  · intro x hx
    exact hleft x
  · intro y hy
    exact hright y

/-- Exact count for every odd prime, including the ramified prime 5. -/
theorem gapTwoCollisions_card_eq_legendre (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    letI : Fact p.Prime := ⟨hp⟩
    ((gapTwoCollisions p).card : ℤ) = legendreSym p 5 + 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  rw [gapTwoCollisions_card_eq_card_sqrt_five p hp hp2]
  simpa using legendreSym.card_sqrts p hp2 5

/-- Quadratic reciprocity reduces `(5/p)` to the five residue classes modulo 5. -/
theorem legendreSym_five_by_remainder (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    letI : Fact p.Prime := ⟨hp⟩
    legendreSym p 5 =
      if p % 5 = 1 ∨ p % 5 = 4 then 1 else if p % 5 = 0 then 0 else -1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hqr : legendreSym p 5 = legendreSym 5 (p : ℤ) := by
    simpa using (legendreSym.quadratic_reciprocity_one_mod_four
      (p := 5) (q := p) (by norm_num) hp2)
  have hmod : legendreSym 5 (p : ℤ) = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
    rw [legendreSym.mod, ← Int.natCast_emod]
  have h1 : legendreSym 5 1 = 1 := legendreSym.at_one 5
  have h2 : legendreSym 5 2 = -1 := by
    apply (legendreSym.eq_neg_one_iff 5).mpr
    rintro ⟨x, hx⟩
    fin_cases x <;> revert hx <;> decide
  have h3 : legendreSym 5 3 = -1 := by
    apply (legendreSym.eq_neg_one_iff 5).mpr
    rintro ⟨x, hx⟩
    fin_cases x <;> revert hx <;> decide
  have h4 : legendreSym 5 4 = 1 := by
    have h := legendreSym.sq_one' 5 (a := 2) (by decide : (2 : ZMod 5) ≠ 0)
    norm_num at h ⊢
  rw [hqr, hmod]
  have hrem : p % 5 < 5 := Nat.mod_lt p (by decide)
  interval_cases hm : p % 5 <;> simp [h1, h2, h3, h4, legendreSym.at_zero]

/-- A prime larger than 5 is not divisible by 5. -/
theorem prime_gt_five_mod_ne_zero (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    p % 5 ≠ 0 := by
  intro h
  have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases hp.eq_one_or_self_of_dvd 5 hd with h1 | h2 <;> omega

/-- Exact gap-two collision law for primes greater than 5. -/
theorem gapTwoCollisions_card_by_mod_five (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    (gapTwoCollisions p).card = if p % 5 = 1 ∨ p % 5 = 4 then 2 else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hcard := gapTwoCollisions_card_eq_legendre p hp hp2
  have hleg := legendreSym_five_by_remainder p hp hp2
  have hmod := prime_gt_five_mod_ne_zero p hp hp5
  rw [hleg] at hcard
  by_cases h : p % 5 = 1 ∨ p % 5 = 4
  · simp only [h, ↓reduceIte] at hcard ⊢
    omega
  · simp only [h, hmod, ↓reduceIte] at hcard ⊢
    omega

/-- The zero-collision classes are exactly 2 and 3 modulo 5. -/
theorem gapTwoCollisions_card_eq_zero_iff (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    (gapTwoCollisions p).card = 0 ↔ p % 5 = 2 ∨ p % 5 = 3 := by
  rw [gapTwoCollisions_card_by_mod_five p hp hp5]
  have h0 := prime_gt_five_mod_ne_zero p hp hp5
  have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
  interval_cases hm : p % 5 <;> simp_all

/-- The two-collision classes are exactly 1 and 4 modulo 5. -/
theorem gapTwoCollisions_card_eq_two_iff (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    (gapTwoCollisions p).card = 2 ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  rw [gapTwoCollisions_card_by_mod_five p hp hp5]
  by_cases h : p % 5 = 1 ∨ p % 5 = 4 <;> simp [h]

/-- At an index below an odd prime, equality of the factorial residues is
    equivalent to the discriminant equation for that index. -/
theorem factorial_mod_gapTwo_discriminant_iff (p n : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hn : n < p) :
    n.factorial % p = (n + 2).factorial % p ↔
      (2 * (n : ZMod p) + 3) ^ 2 = 5 := by
  rw [← factorialCollisionPolynomial_eval_eq_zero_iff p n 2 hp hn,
    factorialCollisionPolynomial_eval_two_eq_zero_iff p hp hp2]

/-- The explicit map `n ↦ 2n+3` is a bijection from the actual positive-index
    collision set to the square roots of 5 in the prime field. -/
theorem gapTwoCollisions_bijOn_sqrt_five (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Set.BijOn (fun n : ℕ => 2 * (n : ZMod p) + 3)
      (↑(gapTwoCollisions p) : Set ℕ) {y : ZMod p | y ^ 2 = 5} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let s : Finset ℕ := gapTwoCollisions p
  let t : Finset (ZMod p) := {y : ZMod p | y ^ 2 = 5}.toFinset
  let f : ℕ → ZMod p := fun n => 2 * (n : ZMod p) + 3
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd_prime p hp hp2
  have hinj : Set.InjOn f s := by
    intro n hn m hm hnm
    have hnlt : n < p := by
      have h := (mem_gapTwoCollisions p n).mp hn
      omega
    have hmlt : m < p := by
      have h := (mem_gapTwoCollisions p m).mp hm
      omega
    have hc : (n : ZMod p) = (m : ZMod p) := by
      apply mul_left_cancel₀ h2
      exact add_right_cancel hnm
    have hv := congrArg ZMod.val hc
    simpa only [ZMod.val_natCast_of_lt hnlt, ZMod.val_natCast_of_lt hmlt] using hv
  have hsub : s.image f ⊆ t := by
    rw [Finset.image_subset_iff]
    intro n hn
    have h := (mem_gapTwoCollisions p n).mp hn
    have hnlt : n < p := by omega
    change (2 * (n : ZMod p) + 3) ∈ {y : ZMod p | y ^ 2 = 5}.toFinset
    apply Set.mem_toFinset.mpr
    exact (factorial_mod_gapTwo_discriminant_iff p n hp hp2 hnlt).mp h.2.2
  have hcard : s.card = t.card := gapTwoCollisions_card_eq_card_sqrt_five p hp hp2
  have himage : s.image f = t := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hbij : Set.BijOn f s t :=
    (Finset.image_eq_iff_bijOn_of_card hcard.le).mp himage
  simpa only [s, t, f, Set.coe_toFinset] using hbij

/-- Every square root of 5 corresponds to one and only one allowed starting index. -/
theorem existsUnique_gapTwoCollision_of_sqrt_five (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (y : ZMod p) (hy : y ^ 2 = 5) :
    ∃! n : ℕ, n ∈ gapTwoCollisions p ∧ 2 * (n : ZMod p) + 3 = y := by
  have hb := gapTwoCollisions_bijOn_sqrt_five p hp hp2
  obtain ⟨n, hn, hny⟩ := hb.2.2 hy
  refine ⟨n, ⟨hn, hny⟩, ?_⟩
  intro m hm
  exact hb.2.1 hm.1 hn (hm.2.trans hny.symm)

/-- For an odd prime, a gap-two collision exists if and only if 5 is a square
    in the prime field; this includes the case `p = 5`. -/
theorem gapTwoCollisions_nonempty_iff_isSquare (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    letI : Fact p.Prime := ⟨hp⟩
    (gapTwoCollisions p).Nonempty ↔ IsSquare (5 : ZMod p) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  rw [← Finset.card_pos, gapTwoCollisions_card_eq_card_sqrt_five p hp hp2,
    Finset.card_pos, isSquare_iff_exists_sq]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hy' : y ^ 2 = 5 := by simpa only [Set.mem_toFinset, Set.mem_ofPred_eq] using hy
    exact hy'.symm
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    simpa only [Set.mem_toFinset, Set.mem_ofPred_eq] using hy.symm

/-- At the ramified prime 5, there is exactly one positive-index collision. -/
theorem gapTwoCollisions_five : gapTwoCollisions 5 = {1} := by decide

/-- Dirichlet's theorem gives arbitrarily large primes in every nonzero class
    modulo 5. -/
theorem exists_prime_gt_mod_five (N a : ℕ) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    ∃ p > N, p.Prime ∧ p % 5 = a := by
  have haunit : IsUnit (a : ZMod 5) := by
    rw [ZMod.isUnit_iff_coprime]
    interval_cases a <;> norm_num
  obtain ⟨p, hpN, hp, hclass⟩ := Nat.forall_exists_prime_gt_and_eq_mod haunit N
  have hmod := (ZMod.natCast_eq_natCast_iff' p a 5).mp hclass
  rw [Nat.mod_eq_of_lt (show a < 5 by omega)] at hmod
  exact ⟨p, hpN, hp, hmod⟩

/-- Every nonzero class modulo 5 contains arbitrarily large primes with the
    collision count predicted by the exact law. -/
theorem exists_prime_gt_gapTwo_card_in_class (N a : ℕ) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    ∃ p > N, 5 < p ∧ p.Prime ∧ p % 5 = a ∧
      (gapTwoCollisions p).card = if a = 1 ∨ a = 4 then 2 else 0 := by
  obtain ⟨p, hpN, hp, hclass⟩ := exists_prime_gt_mod_five (max N 5) a ha1 ha4
  have hN : N < p := lt_of_le_of_lt (le_max_left N 5) hpN
  have h5 : 5 < p := lt_of_le_of_lt (le_max_right N 5) hpN
  refine ⟨p, hN, h5, hp, hclass, ?_⟩
  simpa only [hclass] using gapTwoCollisions_card_by_mod_five p hp h5

/-- In fact, each of the four nonzero residue classes supplies infinitely
    many primes with its prescribed collision count. -/
theorem infinite_primes_gapTwo_in_class (a : ℕ) (ha1 : 1 ≤ a) (ha4 : a ≤ 4) :
    {p : ℕ | p.Prime ∧ 5 < p ∧ p % 5 = a ∧
      (gapTwoCollisions p).card = if a = 1 ∨ a = 4 then 2 else 0}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hpN, hp5, hp, hclass, hcard⟩ :=
    exists_prime_gt_gapTwo_card_in_class N a ha1 ha4
  exact ⟨p, ⟨hp, hp5, hclass, hcard⟩, hpN⟩

/-- There are infinitely many primes with no gap-two collisions. -/
theorem infinite_primes_gapTwo_zero :
    {p : ℕ | p.Prime ∧ 5 < p ∧ (gapTwoCollisions p).card = 0}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hpN, hp5, hp, hclass, hcard⟩ :=
    exists_prime_gt_gapTwo_card_in_class N 2 (by omega) (by omega)
  refine ⟨p, ⟨hp, hp5, ?_⟩, hpN⟩
  simpa using hcard

/-- There are infinitely many primes with exactly two gap-two collisions. -/
theorem infinite_primes_gapTwo_two :
    {p : ℕ | p.Prime ∧ 5 < p ∧ (gapTwoCollisions p).card = 2}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hpN, hp5, hp, hclass, hcard⟩ :=
    exists_prime_gt_gapTwo_card_in_class N 1 (by omega) (by omega)
  refine ⟨p, ⟨hp, hp5, ?_⟩, hpN⟩
  simpa using hcard

/-- The exact law can also be stated without excluding either small prime. -/
theorem gapTwoCollisions_card_all_primes (p : ℕ) (hp : p.Prime) :
    (gapTwoCollisions p).card =
      if p = 5 then 1 else if p % 5 = 1 ∨ p % 5 = 4 then 2 else 0 := by
  by_cases h5 : 5 < p
  · simp only [if_neg (show p ≠ 5 by omega)]
    exact gapTwoCollisions_card_by_mod_five p hp h5
  · have hp2 := hp.two_le
    interval_cases p <;> try { norm_num at hp } <;> decide

/-- Along the prime filter, zero collisions occur frequently. -/
theorem frequently_gapTwo_zero :
    ∃ᶠ p in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      (gapTwoCollisions p).card = 0 := by
  rw [Filter.frequently_inf_principal, Filter.frequently_atTop]
  intro N
  obtain ⟨p, ⟨hp, hp5, hcard⟩, hN⟩ := infinite_primes_gapTwo_zero.exists_gt N
  exact ⟨p, hN.le, hp, hcard⟩

/-- Along the prime filter, two collisions occur frequently as well. -/
theorem frequently_gapTwo_two :
    ∃ᶠ p in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      (gapTwoCollisions p).card = 2 := by
  rw [Filter.frequently_inf_principal, Filter.frequently_atTop]
  intro N
  obtain ⟨p, ⟨hp, hp5, hcard⟩, hN⟩ := infinite_primes_gapTwo_two.exists_gt N
  exact ⟨p, hN.le, hp, hcard⟩

/-- The (unnormalized) gap-two collision count has no real limit along the
    primes.  This does not assert anything about the limiting support density. -/
theorem gapTwoCollisions_card_not_tendsto (L : ℝ) :
    ¬ Filter.Tendsto (fun p : ℕ => ((gapTwoCollisions p).card : ℝ))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 L) := by
  intro hlim
  have hzero : ∃ᶠ p in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      ((gapTwoCollisions p).card : ℝ) = 0 :=
    frequently_gapTwo_zero.mono (by intro p hp; simp [hp])
  have htwo : ∃ᶠ p in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      ((gapTwoCollisions p).card : ℝ) = 2 :=
    frequently_gapTwo_two.mono (by intro p hp; simp [hp])
  have hL0 : L = 0 := tendsto_nhds_unique_of_frequently_eq hlim tendsto_const_nhds hzero
  have hL2 : L = 2 := tendsto_nhds_unique_of_frequently_eq hlim tendsto_const_nhds htwo
  linarith


/-- Deleting the larger endpoint of each fixed-gap collision preserves the
    factorial image, so gap-two collisions give a support deficit. -/
theorem factorialSupport_gapTwo_card_bound (p : ℕ) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card +
      (gapTwoCollisions p).card ≤ p - 1 := by
  classical
  let s : Finset ℕ := Finset.Ico 1 p
  let c : Finset ℕ := gapTwoCollisions p
  let bad : Finset ℕ := c.image (fun n => n + 2)
  let f : ℕ → ℕ := fun n => n.factorial % p
  have hbadsub : bad ⊆ s := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    have h := (mem_gapTwoCollisions p n).mp hn
    exact Finset.mem_Ico.mpr ⟨by omega, h.2.1⟩
  have hrep : ∀ n, n ∈ s → ∃ k ∈ s \ bad, f k = f n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hbad : n ∈ bad
      · obtain ⟨m, hm, hmn⟩ := Finset.mem_image.mp hbad
        have h := (mem_gapTwoCollisions p m).mp hm
        have hms : m ∈ s := Finset.mem_Ico.mpr ⟨h.1, by omega⟩
        obtain ⟨k, hk, hkf⟩ := ih m (by omega) hms
        refine ⟨k, hk, ?_⟩
        calc
          f k = f m := hkf
          _ = f n := by
            dsimp [f]
            rw [← hmn]
            exact h.2.2
      · exact ⟨n, Finset.mem_sdiff.mpr ⟨hn, hbad⟩, rfl⟩
  have himage : s.image f = (s \ bad).image f := by
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨k, hk, hkeq⟩ := hrep n hn
      exact Finset.mem_image.mpr ⟨k, hk, hkeq⟩
    · exact Finset.image_subset_image Finset.sdiff_subset
  have hcard : bad.card = c.card := by
    apply Finset.card_image_of_injective
    intro a b hab
    change a + 2 = b + 2 at hab
    omega
  change (s.image f).card + c.card ≤ p - 1
  calc
    (s.image f).card + c.card = ((s \ bad).image f).card + bad.card := by rw [himage, hcard]
    _ ≤ (s \ bad).card + bad.card := Nat.add_le_add_right Finset.card_image_le _
    _ = s.card := Finset.card_sdiff_add_card_eq_card hbadsub
    _ = p - 1 := Nat.card_Ico 1 p

/-- On the two-collision residue classes, the original support misses at
    least two values from the trivial maximum `p-1`. -/
theorem factorialSupport_card_le_sub_two_of_mod_five
    (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (hclass : p % 5 = 1 ∨ p % 5 = 4) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card ≤ p - 3 := by
  have hcard := (gapTwoCollisions_card_eq_two_iff p hp hp5).mpr hclass
  have hbound := factorialSupport_gapTwo_card_bound p
  rw [hcard] at hbound
  omega


/-- Infinitely many primes have this two-unit support deficit.  It is a
    finite bound, not an asymptotic result for the support. -/
theorem infinite_primes_factorialSupport_deficit_two :
    {p : ℕ | p.Prime ∧ 5 < p ∧
      ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card ≤ p - 3}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨p, hpN, hp5, hp, hclass, hcard⟩ :=
    exists_prime_gt_gapTwo_card_in_class N 1 (by omega) (by omega)
  refine ⟨p, ⟨hp, hp5, ?_⟩, hpN⟩
  exact factorialSupport_card_le_sub_two_of_mod_five p hp hp5 (Or.inl hclass)

end Erdos478
