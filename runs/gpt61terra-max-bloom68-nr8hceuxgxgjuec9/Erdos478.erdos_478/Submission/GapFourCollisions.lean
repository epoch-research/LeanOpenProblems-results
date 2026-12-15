import Submission.GapWilsonDeficit

/-!
# Fourth-gap factorial collisions

For suitable primes, two distinct fourth-gap factorial collisions are forced
by quadratic residue conditions. These finite facts do not prove the
factorial-support asymptotic in Erdős problem 478.
-/

open Finset Polynomial

namespace Erdos478

/-- Gap-four collisions on positive indices below the modulus. -/
def gapFourCollisions (p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (p - 4)).filter
    (fun n => n.factorial % p = (n + 4).factorial % p)

theorem mem_gapFourCollisions (p n : ℕ) :
    n ∈ gapFourCollisions p ↔
      1 ≤ n ∧ n + 4 < p ∧ n.factorial % p = (n + 4).factorial % p := by
  simp only [gapFourCollisions, Finset.mem_filter, Finset.mem_Ico]
  omega

/-- Including index zero adds no gap-four collision for moduli exceeding 24. -/
theorem gapFourCollisions_eq_factorialGapCollisions (p : ℕ) (hp : 24 < p) :
    gapFourCollisions p = factorialGapCollisions p 4 := by
  ext n
  simp only [gapFourCollisions, factorialGapCollisions, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hn, hnlt⟩, hc⟩
    exact ⟨⟨Nat.zero_le _, hnlt⟩, hc⟩
  · rintro ⟨⟨hn, hnlt⟩, hc⟩
    have hn0 : n ≠ 0 := by
      intro h
      subst n
      have hm1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have hm24 : 24 % p = 24 := Nat.mod_eq_of_lt (by omega)
      norm_num [Nat.factorial, hm1, hm24] at hc
    exact ⟨⟨by omega, hnlt⟩, hc⟩

/-- The explicit degree-four collision polynomial. -/
theorem factorialCollisionPolynomial_eval_four (R : Type*) [CommRing R] (x : R) :
    (factorialCollisionPolynomial R 4).eval x =
      (x + 1) * (x + 2) * (x + 3) * (x + 4) - 1 := by
  have h0 : factorialGapPolynomial R 0 = 1 := by simp [factorialGapPolynomial]
  have h1 : factorialGapPolynomial R 1 = X + 1 := by
    simpa [h0] using factorialGapPolynomial_succ R 0
  have h2 : factorialGapPolynomial R 2 = (X + 1) * (X + C (2 : R)) := by
    simpa [h1] using factorialGapPolynomial_succ R 1
  have h3 : factorialGapPolynomial R 3 = (X + 1) * (X + C (2 : R)) * (X + C (3 : R)) := by
    simpa [h2] using factorialGapPolynomial_succ R 2
  have h4 : factorialGapPolynomial R 4 =
      (X + 1) * (X + C (2 : R)) * (X + C (3 : R)) * (X + C (4 : R)) := by
    simpa [h3] using factorialGapPolynomial_succ R 3
  simp [factorialCollisionPolynomial, h4]

/-- Under the indicated quadratic residue conditions, the gap-four
    polynomial has two distinct field roots. -/
theorem factorialCollisionPolynomial_four_has_two_roots (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hsq : IsSquare (2 : ZMod p))
    (hns : ¬ IsSquare (-7 : ZMod p)) :
    2 ≤ (factorialCollisionRoots p 4).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd_prime p hp hp2
  have h16 : (16 : ZMod p) ≠ 0 := by
    have h4 := mul_ne_zero htwo htwo
    have h := mul_ne_zero h4 h4
    convert h using 1; norm_num
  obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq (2 : ZMod p)).mp hsq
  have hs2 : s ^ 2 = 2 := hs.symm
  let a : ZMod p := 5 + 4 * s
  let b : ZMod p := 5 - 4 * s
  have hab : a * b = -7 := by
    dsimp [a, b]
    linear_combination -16 * hs2
  have ha_or_b : IsSquare a ∨ IsSquare b := by
    by_contra h
    have ha : ¬ IsSquare a := by tauto
    have hb : ¬ IsSquare b := by tauto
    have hca := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).mpr ha
    have hcb := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).mpr hb
    have hcprod := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).mpr hns
    rw [← hab, map_mul, hca, hcb] at hcprod
    norm_num at hcprod
  have hneg7 : (-7 : ZMod p) ≠ 0 := by
    intro h
    apply hns
    rw [h]
    exact IsSquare.zero
  have ha0 : a ≠ 0 := by intro ha; rw [ha, zero_mul] at hab; exact hneg7 hab.symm
  have hb0 : b ≠ 0 := by intro hb; rw [hb, mul_zero] at hab; exact hneg7 hab.symm
  have hbranch : ∃ z : ZMod p, z ≠ 0 ∧ (z ^ 2 - 5) ^ 2 = 32 := by
    rcases ha_or_b with ha | hb
    · obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq a).mp ha
      have hz2 : z ^ 2 = a := hz.symm
      refine ⟨z, ?_, ?_⟩
      · intro hz0
        rw [hz0, zero_pow (by decide : 2 ≠ 0)] at hz2
        exact ha0 hz2.symm
      · rw [hz2]
        dsimp [a]
        linear_combination 16 * hs2
    · obtain ⟨z, hz⟩ := (isSquare_iff_exists_sq b).mp hb
      have hz2 : z ^ 2 = b := hz.symm
      refine ⟨z, ?_, ?_⟩
      · intro hz0
        rw [hz0, zero_pow (by decide : 2 ≠ 0)] at hz2
        exact hb0 hz2.symm
      · rw [hz2]
        dsimp [b]
        linear_combination 16 * hs2
  obtain ⟨z, hz0, hz⟩ := hbranch
  let x₁ : ZMod p := (z - 5) / 2
  let x₂ : ZMod p := (-z - 5) / 2
  have hx₁ : 2 * x₁ + 5 = z := by dsimp [x₁]; field_simp; ring
  have hx₂ : 2 * x₂ + 5 = -z := by dsimp [x₂]; field_simp; ring
  have hdiff : x₁ ≠ x₂ := by
    intro heq
    have heq' := congrArg (fun x : ZMod p => 2 * x + 5) heq
    rw [hx₁, hx₂] at heq'
    have h2z : (2 : ZMod p) * z = 0 := by linear_combination heq'
    exact hz0 ((mul_eq_zero.mp h2z).resolve_left htwo)
  have hroot (x : ZMod p) (hx : ((2 * x + 5) ^ 2 - 5) ^ 2 = 32) :
      x ∈ factorialCollisionRoots p 4 := by
    apply (mem_factorialCollisionRoots p 4 hp.pos x).mpr
    rw [factorialCollisionPolynomial_eval_four]
    have hm : (16 : ZMod p) * ((x + 1) * (x + 2) * (x + 3) * (x + 4) - 1) = 0 := by
      linear_combination hx
    exact (mul_eq_zero.mp hm).resolve_left h16
  have hx₁root : x₁ ∈ factorialCollisionRoots p 4 := by
    apply hroot
    simpa only [hx₁] using hz
  have hx₂root : x₂ ∈ factorialCollisionRoots p 4 := by
    apply hroot
    simpa only [hx₂, neg_sq] using hz
  have hc : 1 < (factorialCollisionRoots p 4).card :=
    Finset.one_lt_card.mpr ⟨x₁, hx₁root, x₂, hx₂root, hdiff⟩
  omega

/-- In the indicated two congruence classes, minus seven is a nonsquare. -/
theorem not_isSquare_neg_seven (p : ℕ) (hp : p.Prime)
    (hmod4 : p % 4 = 3) (hmod7 : p % 7 = 3) :
    ¬ IsSquare (-7 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hp2 : p ≠ 2 := by omega
  have hleg3 : legendreSym 7 3 = -1 := by
    apply (legendreSym.eq_neg_one_iff 7).mpr
    rintro ⟨x, hx⟩
    fin_cases x <;> revert hx <;> decide
  have hleg7 : legendreSym 7 (p : ℤ) = -1 := by
    have hm : legendreSym 7 (p : ℤ) = legendreSym 7 ((p % 7 : ℕ) : ℤ) := by
      rw [legendreSym.mod, ← Int.natCast_emod]
    rw [hmod7] at hm
    exact hm.trans hleg3
  have hqr : legendreSym p 7 = -legendreSym 7 (p : ℤ) := by
    simpa using (legendreSym.quadratic_reciprocity_three_mod_four
      (p := 7) (q := p) (by norm_num) hmod4)
  have hneg := legendreSym.at_neg hp2 (7 : ℤ)
  have hchi : ZMod.χ₄ p = -1 := ZMod.χ₄_nat_three_mod_four hmod4
  rw [hqr, hleg7, hchi] at hneg
  have hneg' : legendreSym p (-7) = -1 := by simpa using hneg
  have hn := (legendreSym.eq_neg_one_iff p).mp hneg'
  simpa using hn

/-- The class 31 modulo 280 forces at least two distinct fourth-gap collisions. -/
theorem gapFourCollisions_card_ge_two (p : ℕ) (hp : p.Prime)
    (hp24 : 24 < p) (hmod : p % 280 = 31) :
    2 ≤ (gapFourCollisions p).card := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hmod8 : p % 8 = 7 := by omega
  have hmod4 : p % 4 = 3 := by omega
  have hmod7 : p % 7 = 3 := by omega
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hmod8)
  have hns := not_isSquare_neg_seven p hp hmod4 hmod7
  have hc := factorialCollisionPolynomial_four_has_two_roots p hp hp2 hsq hns
  rw [gapFourCollisions_eq_factorialGapCollisions p hp24,
    factorialGapCollisions_card_eq_roots p 4 hp]
  exact hc

/-- The larger endpoints of fourth-gap collisions. -/
def gapFourUpperEndpoints (p : ℕ) : Finset ℕ :=
  (gapFourCollisions p).image (fun n => n + 4)

theorem gapFourUpperEndpoints_card (p : ℕ) :
    (gapFourUpperEndpoints p).card = (gapFourCollisions p).card := by
  unfold gapFourUpperEndpoints
  apply Finset.card_image_of_injective
  intro a b hab
  change a + 4 = b + 4 at hab
  omega

theorem gapFourUpperEndpoints_subset (p : ℕ) :
    gapFourUpperEndpoints p ⊆ Finset.Ico 1 p := by
  intro k hk
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
  have h := (mem_gapFourCollisions p n).mp hn
  exact Finset.mem_Ico.mpr ⟨by omega, h.2.1⟩

/-- A fourth-gap upper endpoint has the stated product of four predecessors. -/
theorem gapFourUpperEndpoints_product_eq_one (p j : ℕ) (hp : p.Prime)
    (hj : j ∈ gapFourUpperEndpoints p) :
    ((j : ZMod p) - 3) * ((j : ZMod p) - 2) * ((j : ZMod p) - 1) *
      (j : ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
  have h := (mem_gapFourCollisions p n).mp hn
  have hnlt : n < p := by omega
  have hpoly := (factorialCollisionPolynomial_eval_eq_zero_iff p n 4 hp hnlt).mpr h.2.2
  rw [factorialCollisionPolynomial_eval_four] at hpoly
  push_cast
  linear_combination hpoly

/-- The upper endpoints of gap-two and gap-four collisions are disjoint. -/
theorem disjoint_gapTwo_gapFour_upper (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Disjoint (gapTwoUpperEndpoints p) (gapFourUpperEndpoints p) := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd_prime p hp hp2
  apply Finset.disjoint_left.mpr
  intro j hj2 hj4
  obtain ⟨n, hn, hnj⟩ := Finset.mem_image.mp hj2
  obtain ⟨m, hm, hmj⟩ := Finset.mem_image.mp hj4
  have hnm : n = m + 2 := by omega
  have hnmem := (mem_gapTwoCollisions p n).mp hn
  have hmmem := (mem_gapFourCollisions p m).mp hm
  have hnlt : n < p := by omega
  have hmlt : m < p := by omega
  have h2 := (factorialCollisionPolynomial_eval_eq_zero_iff p n 2 hp hnlt).mpr hnmem.2.2
  rw [factorialCollisionPolynomial_eval_two, hnm] at h2
  push_cast at h2
  have h4 := (factorialCollisionPolynomial_eval_eq_zero_iff p m 4 hp hmlt).mpr hmmem.2.2
  rw [factorialCollisionPolynomial_eval_four] at h4
  have hshort : ((m : ZMod p) + 1) * ((m : ZMod p) + 2) - 1 = 0 := by
    linear_combination h4 - ((m : ZMod p) + 1) * ((m : ZMod p) + 2) * h2
  have hlin2 : (2 : ZMod p) * (2 * (m : ZMod p) + 5) = 0 := by
    linear_combination h2 - hshort
  have hlin : 2 * (m : ZMod p) + 5 = 0 := (mul_eq_zero.mp hlin2).resolve_left htwo
  have hone : (1 : ZMod p) = 0 := by
    linear_combination (2 * (m : ZMod p) + 1) * hlin - 4 * hshort
  exact one_ne_zero hone

/-- The cast of a complementary natural index in the prime field. -/
theorem zmod_cast_prime_sub (p r : ℕ) (hr : r ≤ p) :
    ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
  have hnat : p - r + r = p := Nat.sub_add_cancel hr
  have hc := congrArg (fun k : ℕ => (k : ZMod p)) hnat
  have hcast : ((p - r : ℕ) : ZMod p) + (r : ZMod p) = 0 := by simpa using hc
  linear_combination hcast

/-- For sufficiently large primes, the Wilson and last indices are not
    upper endpoints of fourth-gap collisions. -/
theorem wilson_index_notin_gapFourUpperEndpoints (p : ℕ) (hp : p.Prime)
    (hp119 : 119 < p) : p - 2 ∉ gapFourUpperEndpoints p := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  have hf := gapFourUpperEndpoints_product_eq_one p (p - 2) hp h
  have hj := zmod_cast_prime_sub p 2 (by omega)
  rw [hj] at hf
  have h119 : (119 : ZMod p) = 0 := by linear_combination hf
  have hd : p ∣ 119 := (ZMod.natCast_eq_zero_iff 119 p).mp h119
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 119) hp119) hd

theorem last_index_notin_gapFourUpperEndpoints (p : ℕ) (hp : p.Prime)
    (hp119 : 119 < p) : p - 1 ∉ gapFourUpperEndpoints p := by
  let : Fact p.Prime := ⟨hp⟩
  intro h
  have hf := gapFourUpperEndpoints_product_eq_one p (p - 1) hp h
  have hj := zmod_cast_prime_sub p 1 (by omega)
  rw [hj] at hf
  have h23 : (23 : ZMod p) = 0 := by linear_combination hf
  have hd : p ∣ 23 := (ZMod.natCast_eq_zero_iff 23 p).mp h23
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 23) (by omega)) hd

theorem midpoint_notin_gapFourUpperEndpoints (p : ℕ) (hp : p.Prime)
    (hp119 : 119 < p) (hmod : p % 4 = 3) :
    (p - 1) / 2 ∉ gapFourUpperEndpoints p := by
  let : Fact p.Prime := ⟨hp⟩
  let m := (p - 1) / 2
  intro h
  have hf := gapFourUpperEndpoints_product_eq_one p m hp h
  have hnat : 2 * m + 1 = p := by dsimp [m]; omega
  have hc := congrArg (fun k : ℕ => (k : ZMod p)) hnat
  have hm : 2 * (m : ZMod p) + 1 = 0 := by simpa using hc
  have h89 : (89 : ZMod p) = 0 := by
    linear_combination 16 * hf -
      (8 * (m : ZMod p) ^ 3 - 52 * (m : ZMod p) ^ 2 +
        114 * (m : ZMod p) - 105) * hm
  have hd : p ∣ 89 := (ZMod.natCast_eq_zero_iff 89 p).mp h89
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 89) (by omega)) hd

/-- Two fixed-gap collision families and two extra Wilson endpoints give
    disjoint backward-repeated indices. -/
theorem factorialSupport_gapTwo_gapFour_wilson_extra_bound (p t w : ℕ)
    (hp : p.Prime) (hp119 : 119 < p) (ht : t ∈ Finset.Ico 1 p)
    (htne : t ≠ p - 2) (htnot2 : t ∉ gapTwoUpperEndpoints p)
    (htnot4 : t ∉ gapFourUpperEndpoints p)
    (hw : w ∈ Finset.Ico 1 p) (hwt : w < t)
    (hwtf : w.factorial % p = t.factorial % p) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card +
      (gapTwoCollisions p).card + (gapFourCollisions p).card + 2 ≤ p - 1 := by
  classical
  let s : Finset ℕ := Finset.Ico 1 p
  let c2 : Finset ℕ := gapTwoUpperEndpoints p
  let c4 : Finset ℕ := gapFourUpperEndpoints p
  let c : Finset ℕ := c2 ∪ c4
  let r : Finset ℕ := insert (p - 2) (insert t c)
  let f : ℕ → ℕ := fun n => n.factorial % p
  have hp2 : p ≠ 2 := by omega
  have hdisj : Disjoint c2 c4 := disjoint_gapTwo_gapFour_upper p hp hp2
  have hnot2 : p - 2 ∉ c2 := wilson_index_notin_gapTwoUpperEndpoints p hp (by omega)
  have hnot4 : p - 2 ∉ c4 := wilson_index_notin_gapFourUpperEndpoints p hp hp119
  have hnotc : p - 2 ∉ c := by simp [c, hnot2, hnot4]
  have htnotc : t ∉ c := by
    change t ∉ (gapTwoUpperEndpoints p ∪ gapFourUpperEndpoints p)
    simp [htnot2, htnot4]
  have hnot' : p - 2 ∉ insert t c := by simp [Ne.symm htne, hnotc]
  have hr : r ⊆ s := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact ht
    rcases Finset.mem_union.mp hn with hn | hn
    · exact gapTwoUpperEndpoints_subset p hn
    · exact gapFourUpperEndpoints_subset p hn
  have hrep : ∀ n ∈ r, ∃ m ∈ s, m < n ∧ f m = f n := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · refine ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, by omega, ?_⟩
      exact (factorial_sub_two_mod_eq_factorial_one p hp).symm
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact ⟨w, hw, hwt, hwtf⟩
    rcases Finset.mem_union.mp hn with hn | hn
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have h := (mem_gapTwoCollisions p m).mp hm
      exact ⟨m, Finset.mem_Ico.mpr ⟨h.1, by omega⟩, by omega, h.2.2⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      have h := (mem_gapFourCollisions p m).mp hm
      exact ⟨m, Finset.mem_Ico.mpr ⟨h.1, by omega⟩, by omega, h.2.2⟩
  have h := card_image_add_card_le_of_backward_repeats s r f hr hrep
  have hrCard : r.card = (gapTwoCollisions p).card + (gapFourCollisions p).card + 2 := by
    rw [Finset.card_insert_of_notMem hnot', Finset.card_insert_of_notMem htnotc]
    change (c2 ∪ c4).card + 1 + 1 = _
    rw [Finset.card_union_of_disjoint hdisj, gapTwoUpperEndpoints_card,
      gapFourUpperEndpoints_card]
  rw [hrCard] at h
  simpa only [s, f, Nat.card_Ico, Nat.add_assoc] using h

/-- Wilson's midpoint supplies the second additional collision for primes
    congruent to 3 modulo 4. -/
theorem factorialSupport_gapTwo_gapFour_wilson_midpoint_bound (p : ℕ)
    (hp : p.Prime) (hp119 : 119 < p) (hmod : p % 4 = 3) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card +
      (gapTwoCollisions p).card + (gapFourCollisions p).card + 2 ≤ p - 1 := by
  let m := (p - 1) / 2
  have horder : 1 < m ∧ m < p - 2 ∧ p - 2 < p - 1 ∧ p - 1 < p := by
    dsimp [m]
    omega
  have h1 : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hm : m ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hlast : p - 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hmidnot2 : m ∉ gapTwoUpperEndpoints p :=
    midpoint_notin_gapTwoUpperEndpoints p hp (by omega) hmod
  have hmidnot4 : m ∉ gapFourUpperEndpoints p :=
    midpoint_notin_gapFourUpperEndpoints p hp hp119 hmod
  have hlastnot2 : p - 1 ∉ gapTwoUpperEndpoints p :=
    last_index_notin_gapTwoUpperEndpoints p hp (by omega)
  have hlastnot4 : p - 1 ∉ gapFourUpperEndpoints p :=
    last_index_notin_gapFourUpperEndpoints p hp hp119
  have hmid_repeat : m.factorial % p = (1 : ℕ).factorial % p ∨
      (p - 1).factorial % p = m.factorial % p := by
    simpa only [m] using midpoint_factorial_mod_repeats p hp hmod
  rcases hmid_repeat with heq | heq
  · exact factorialSupport_gapTwo_gapFour_wilson_extra_bound p m 1 hp hp119 hm
      (by omega) hmidnot2 hmidnot4 h1 (by omega) heq.symm
  · exact factorialSupport_gapTwo_gapFour_wilson_extra_bound p (p - 1) m hp hp119 hlast
      (by omega) hlastnot2 hlastnot4 hm (by omega) heq.symm

/-- The progression 31 modulo 280 forces at least six nonzero residues to
    be absent from the factorial image. -/
theorem factorialSupport_card_le_sub_seven_of_mod_280 (p : ℕ)
    (hp : p.Prime) (hp119 : 119 < p) (hmod : p % 280 = 31) :
    ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card ≤ p - 7 := by
  have hmod4 : p % 4 = 3 := by omega
  have hmod5 : p % 5 = 1 := by omega
  have hc2 := (gapTwoCollisions_card_eq_two_iff p hp (by omega)).mpr (Or.inl hmod5)
  have hc4 := gapFourCollisions_card_ge_two p hp (by omega) hmod
  have h := factorialSupport_gapTwo_gapFour_wilson_midpoint_bound p hp hp119 hmod4
  rw [hc2] at h
  omega

/-- Infinitely many primes have at least six missing nonzero factorial
    residues. This is not an asymptotic-density assertion. -/
theorem infinite_primes_factorialSupport_deficit_six :
    {p : ℕ | p.Prime ∧ 119 < p ∧
      ((Finset.Ico 1 p).image (fun k : ℕ => k.factorial % p)).card ≤ p - 7}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  have hu : IsUnit (31 : ZMod 280) := by
    have hu' : IsUnit ((31 : ℕ) : ZMod 280) := by
      rw [ZMod.isUnit_iff_coprime]
      norm_num
    exact hu'
  obtain ⟨p, hpN, hp, hclass⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (max N 119)
  have h280 : p % 280 = 31 := by
    have h := (ZMod.natCast_eq_natCast_iff' p 31 280).mp hclass
    simpa using h
  have hp119 : 119 < p := lt_of_le_of_lt (le_max_right N 119) hpN
  have hbound := factorialSupport_card_le_sub_seven_of_mod_280 p hp hp119 h280
  exact ⟨p, ⟨hp, hp119, hbound⟩, lt_of_le_of_lt (le_max_left N 119) hpN⟩

end Erdos478
