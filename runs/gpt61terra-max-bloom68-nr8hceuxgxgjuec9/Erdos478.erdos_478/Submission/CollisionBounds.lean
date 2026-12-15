import Mathlib

/-!
# Factorial collisions at a fixed gap

For a gap `d`, the relevant polynomial is the shifted rising factorial
`P_d(X) = ∏ j ∈ Icc 1 d, (X + j)`.  At prime modulus `p`, its value at the
least representative `n < p` relates `(n+d)!` to `n!`.  The roots of
`P_d - 1` are exactly the factorial collisions with `n+d < p`.

These are unconditional finite results; they do not assert the open
asymptotic statement about the distribution of factorial residues.
-/

open Finset Polynomial
open scoped BigOperators

namespace Erdos478

/-- The monic shifted rising-factorial polynomial `∏_{j=1}^d (X+j)`. -/
noncomputable def factorialGapPolynomial (R : Type*) [CommSemiring R] (d : ℕ) : R[X] :=
  (ascPochhammer R d).comp (X + 1)

/-- The polynomial whose roots correspond to equal factorial residues. -/
noncomputable def factorialCollisionPolynomial (R : Type*) [CommRing R] (d : ℕ) : R[X] :=
  factorialGapPolynomial R d - 1

/-- Adding a factor produces the next shifted rising-factorial polynomial. -/
theorem factorialGapPolynomial_succ (R : Type*) [CommSemiring R] (d : ℕ) :
    factorialGapPolynomial R (d + 1) =
      factorialGapPolynomial R d * (X + C ((d + 1 : ℕ) : R)) := by
  simp [factorialGapPolynomial, ascPochhammer_succ_right, mul_comp, add_comp,
    add_assoc, add_comm, Nat.cast_add]

/-- The shifted Pochhammer definition is the advertised product over `1 ≤ j ≤ d`. -/
theorem factorialGapPolynomial_eq_prod (R : Type*) [CommSemiring R] (d : ℕ) :
    factorialGapPolynomial R d = ∏ j ∈ Finset.Icc 1 d, (X + C (j : R)) := by
  induction d with
  | zero => simp [factorialGapPolynomial]
  | succ d ih =>
    rw [factorialGapPolynomial_succ, ih, Finset.prod_Icc_succ_top (by omega)]

/-- The gap polynomial is monic of degree exactly `d`. -/
theorem factorialGapPolynomial_isMonicOfDegree (R : Type*) [CommSemiring R]
    [NoZeroDivisors R] [Nontrivial R] (d : ℕ) :
    (factorialGapPolynomial R d).IsMonicOfDegree d := by
  have hX : (X + 1 : R[X]).natDegree = 1 := by
    simpa only [C_1] using (Polynomial.natDegree_X_add_C (1 : R))
  constructor
  · change ((ascPochhammer R d).comp (X + 1)).natDegree = d
    rw [Polynomial.natDegree_comp, ascPochhammer_natDegree, hX, mul_one]
  · change ((ascPochhammer R d).comp (X + 1)).Monic
    simpa only [C_1] using (monic_ascPochhammer R d).comp_X_add_C 1

/-- For positive `d`, subtracting one preserves monicity and degree `d`. -/
theorem factorialCollisionPolynomial_isMonicOfDegree (R : Type*) [CommRing R]
    [NoZeroDivisors R] [Nontrivial R] (d : ℕ) (hd : 0 < d) :
    (factorialCollisionPolynomial R d).IsMonicOfDegree d := by
  unfold factorialCollisionPolynomial
  apply (factorialGapPolynomial_isMonicOfDegree R d).sub
  simpa using hd

/-- In product notation, `P_d - 1` is monic of degree `d` for every `d > 0`. -/
theorem factorial_product_sub_one_isMonicOfDegree (R : Type*) [CommRing R]
    [NoZeroDivisors R] [Nontrivial R] (d : ℕ) (hd : 0 < d) :
    ((∏ j ∈ Finset.Icc 1 d, (X + C (j : R))) - 1).IsMonicOfDegree d := by
  simpa only [factorialCollisionPolynomial, factorialGapPolynomial_eq_prod] using
    factorialCollisionPolynomial_isMonicOfDegree R d hd

/-- Evaluating the gap polynomial gives the ascending factorial. -/
theorem factorialGapPolynomial_eval_nat (R : Type*) [CommSemiring R] (n d : ℕ) :
    (factorialGapPolynomial R d).eval (n : R) = ((n + 1).ascFactorial d : R) := by
  simpa [factorialGapPolynomial] using
    ascPochhammer_nat_eq_natCast_ascFactorial R (n + 1) d

/-- The exact factorial identity underlying the collision polynomial. -/
theorem factorial_mul_factorialGapPolynomial_eval (R : Type*) [CommSemiring R] (n d : ℕ) :
    (n.factorial : R) * (factorialGapPolynomial R d).eval (n : R) =
      ((n + d).factorial : R) := by
  simpa [factorialGapPolynomial] using factorial_mul_ascPochhammer R n d

/-- Fixed-gap collisions, expressed with the natural remainders used in the specification. -/
def factorialGapCollisions (p d : ℕ) : Finset ℕ :=
  (Finset.Ico 0 (p - d)).filter (fun n => n.factorial % p = (n + d).factorial % p)

/-- Roots among the canonical representatives of `ZMod p` (all residues when `p > 0`). -/
noncomputable def factorialCollisionRoots (p d : ℕ) : Finset (ZMod p) :=
  ((Finset.range p).image (fun n : ℕ => (n : ZMod p))).filter
    (fun x => (factorialCollisionPolynomial (ZMod p) d).eval x = 0)

/-- A factorial with index below a prime is nonzero modulo that prime. -/
theorem factorial_cast_ne_zero_of_lt_prime (p n : ℕ) (hp : p.Prime) (hn : n < p) :
    (n.factorial : ZMod p) ≠ 0 := by
  intro h
  have hdiv : p ∣ n.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h
  exact hn.not_ge (hp.dvd_factorial.mp hdiv)

/-- At an index below `p`, a root is exactly a factorial collision. -/
theorem factorialCollisionPolynomial_eval_eq_zero_iff (p n d : ℕ) (hp : p.Prime)
    (hn : n < p) :
    (factorialCollisionPolynomial (ZMod p) d).eval (n : ZMod p) = 0 ↔
      n.factorial % p = (n + d).factorial % p := by
  let : Fact p.Prime := ⟨hp⟩
  have hfac : (n.factorial : ZMod p) ≠ 0 := factorial_cast_ne_zero_of_lt_prime p n hp hn
  have hmul := factorial_mul_factorialGapPolynomial_eval (ZMod p) n d
  constructor
  · intro h
    have hP : (factorialGapPolynomial (ZMod p) d).eval (n : ZMod p) = 1 := by
      simpa [factorialCollisionPolynomial, sub_eq_zero] using h
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    calc
      (n.factorial : ZMod p) =
          (n.factorial : ZMod p) * (factorialGapPolynomial (ZMod p) d).eval (n : ZMod p) := by
            rw [hP, mul_one]
      _ = ((n + d).factorial : ZMod p) := hmul
  · intro h
    have hcast : (n.factorial : ZMod p) = ((n + d).factorial : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h
    have hP : (factorialGapPolynomial (ZMod p) d).eval (n : ZMod p) = 1 := by
      apply mul_left_cancel₀ hfac
      calc
        (n.factorial : ZMod p) * (factorialGapPolynomial (ZMod p) d).eval (n : ZMod p) =
            ((n + d).factorial : ZMod p) := hmul
        _ = (n.factorial : ZMod p) * 1 := by rw [mul_one, hcast]
    simp [factorialCollisionPolynomial, hP]

/-- A collision starting below `p` cannot end at or beyond `p`. -/
theorem factorial_collision_end_lt_prime (p n d : ℕ) (hp : p.Prime) (hn : n < p)
    (h : n.factorial % p = (n + d).factorial % p) : n + d < p := by
  by_contra hge
  have hdiv : p ∣ (n + d).factorial := hp.dvd_factorial.mpr (by omega)
  have hz : ((n + d).factorial : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hcast : (n.factorial : ZMod p) = ((n + d).factorial : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h
  exact factorial_cast_ne_zero_of_lt_prime p n hp hn (hcast.trans hz)

/-- At positive modulus, the root finset contains precisely all field elements evaluating to zero. -/
theorem mem_factorialCollisionRoots (p d : ℕ) (hp : 0 < p) (x : ZMod p) :
    x ∈ factorialCollisionRoots p d ↔
      (factorialCollisionPolynomial (ZMod p) d).eval x = 0 := by
  let : NeZero p := ⟨by omega⟩
  simp only [factorialCollisionRoots, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · exact And.right
  · intro hx
    exact ⟨⟨x.val, x.val_lt, ZMod.natCast_zmod_val x⟩, hx⟩

/--
Casting indices into `ZMod p` bijects fixed-gap collisions with the roots of
`P_d - 1`.  This holds even for `d = 0` and `d ≥ p` when roots are understood
as the distinct zero-evaluation elements of the finite field.
-/
theorem factorialGapCollisions_card_eq_roots (p d : ℕ) (hp : p.Prime) :
    (factorialGapCollisions p d).card = (factorialCollisionRoots p d).card := by
  let : NeZero p := ⟨hp.ne_zero⟩
  apply Finset.card_bij' (s := factorialGapCollisions p d) (t := factorialCollisionRoots p d)
    (fun (n : ℕ) _ => (n : ZMod p)) (fun (x : ZMod p) _ => x.val)
  · intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hnlt : n < p := by
      have := (Finset.mem_Ico.mp hmem.1).2
      omega
    apply (mem_factorialCollisionRoots p d hp.pos _).mpr
    exact (factorialCollisionPolynomial_eval_eq_zero_iff p n d hp hnlt).mpr hmem.2
  · intro x hx
    have hxlt : x.val < p := x.val_lt
    have heval : (factorialCollisionPolynomial (ZMod p) d).eval (x.val : ZMod p) = 0 := by
      simpa only [ZMod.natCast_zmod_val] using
        (mem_factorialCollisionRoots p d hp.pos x).mp hx
    have hcoll := (factorialCollisionPolynomial_eval_eq_zero_iff p x.val d hp hxlt).mp heval
    have hend := factorial_collision_end_lt_prime p x.val d hp hxlt hcoll
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, hcoll⟩
  · intro n hn
    apply ZMod.val_natCast_of_lt
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    omega
  · intro x hx
    exact ZMod.natCast_zmod_val x

/-- For positive gap, the zero-evaluation finset is the distinct-root finset of `P_d - 1`. -/
theorem factorialCollisionRoots_eq_polynomial_roots (p d : ℕ) (hp : p.Prime) (hd : 0 < d) :
    letI : Fact p.Prime := ⟨hp⟩
    factorialCollisionRoots p d = (factorialCollisionPolynomial (ZMod p) d).roots.toFinset := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : factorialCollisionPolynomial (ZMod p) d ≠ 0 :=
    (factorialCollisionPolynomial_isMonicOfDegree (ZMod p) d hd).monic.ne_zero
  ext x
  rw [mem_factorialCollisionRoots p d hp.pos, Multiset.mem_toFinset,
    Polynomial.mem_roots hne, Polynomial.IsRoot.def]

/-- Exact fixed-gap collision count as the number of distinct roots of `P_d - 1`. -/
theorem factorialGapCollisions_card_eq_polynomial_roots (p d : ℕ)
    (hp : p.Prime) (hd : 0 < d) :
    letI : Fact p.Prime := ⟨hp⟩
    (factorialGapCollisions p d).card =
      (factorialCollisionPolynomial (ZMod p) d).roots.toFinset.card := by
  let : Fact p.Prime := ⟨hp⟩
  rw [factorialGapCollisions_card_eq_roots p d hp,
    factorialCollisionRoots_eq_polynomial_roots p d hp hd]

/--
For every positive gap, the number of factorial collisions is at most the gap.
The statement also covers `d ≥ p`, where the index interval is empty.
-/
theorem factorialGapCollisions_card_le (p d : ℕ) (hp : p.Prime) (hd : 0 < d) :
    (factorialGapCollisions p d).card ≤ d := by
  let : Fact p.Prime := ⟨hp⟩
  calc
    (factorialGapCollisions p d).card =
        (factorialCollisionPolynomial (ZMod p) d).roots.toFinset.card :=
      factorialGapCollisions_card_eq_polynomial_roots p d hp hd
    _ ≤ (factorialCollisionPolynomial (ZMod p) d).roots.card := Multiset.toFinset_card_le _
    _ ≤ (factorialCollisionPolynomial (ZMod p) d).natDegree := Polynomial.card_roots' _
    _ = d := (factorialCollisionPolynomial_isMonicOfDegree (ZMod p) d hd).natDegree_eq

/-- Exact count, with the natural-remainder set and product polynomial written out. -/
theorem factorial_mod_fixed_gap_card_eq_roots (p d : ℕ) (hp : p.Prime) (hd : 0 < d) :
    letI : Fact p.Prime := ⟨hp⟩
    ((Finset.Ico 0 (p - d)).filter
      (fun n => n.factorial % p = (n + d).factorial % p)).card =
    ((∏ j ∈ Finset.Icc 1 d, (X + C (j : ZMod p))) - 1).roots.toFinset.card := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [factorialGapCollisions, factorialCollisionPolynomial, factorialGapPolynomial_eq_prod]
    using factorialGapCollisions_card_eq_polynomial_roots p d hp hd

/-- The fixed-gap bound with the natural-remainder set written out explicitly. -/
theorem factorial_mod_fixed_gap_card_le (p d : ℕ) (hp : p.Prime) (hd : 0 < d) :
    ((Finset.Ico 0 (p - d)).filter
      (fun n => n.factorial % p = (n + d).factorial % p)).card ≤ d :=
  factorialGapCollisions_card_le p d hp hd

/-- The same fixed-gap bound when the starting index is restricted to `1 ≤ n`. -/
theorem factorial_mod_fixed_gap_spec_card_le (p d : ℕ) (hp : p.Prime) (hd : 0 < d) :
    ((Finset.Ico 1 (p - d)).filter
      (fun n => n.factorial % p = (n + d).factorial % p)).card ≤ d := by
  have hsub : ((Finset.Ico 1 (p - d)).filter
      (fun n => n.factorial % p = (n + d).factorial % p)) ⊆
      factorialGapCollisions p d := by
    intro n hn
    obtain ⟨hindex, hcoll⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hindex).2⟩, hcoll⟩
  exact (Finset.card_le_card hsub).trans (factorialGapCollisions_card_le p d hp hd)

/-- Ordered collision pairs with `0 ≤ n < m < p` and gap at most `H`. -/
def factorialShortGapCollisions (p H : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 0 p).product (Finset.Ico 0 p)).filter
    (fun nm => nm.1 < nm.2 ∧ nm.2 - nm.1 ≤ H ∧
      nm.1.factorial % p = nm.2.factorial % p)

/-- Every short-gap pair occurs exactly in the family indexed by its gap. -/
theorem factorialShortGapCollisions_eq_biUnion (p H : ℕ) :
    factorialShortGapCollisions p H =
      (Finset.Icc 1 H).biUnion (fun d =>
        (factorialGapCollisions p d).image (fun n => (n, n + d))) := by
  classical
  ext q
  constructor
  · intro h
    rcases q with ⟨n, m⟩
    have hpairs := Finset.mem_filter.mp h
    have hindices := Finset.mem_product.mp hpairs.1
    have hnlt := (Finset.mem_Ico.mp hindices.1).2
    have hmlt := (Finset.mem_Ico.mp hindices.2).2
    rcases hpairs.2 with ⟨hnm, hgap, hcoll⟩
    have hadd : n + (m - n) = m := by omega
    refine Finset.mem_biUnion.mpr ⟨m - n, Finset.mem_Icc.mpr ⟨by omega, hgap⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨n, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
      simpa only [hadd] using hcoll
    · simp only [hadd]
  · intro h
    rcases Finset.mem_biUnion.mp h with ⟨d, hd, himage⟩
    rcases Finset.mem_image.mp himage with ⟨n, hn, rfl⟩
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hdH := (Finset.mem_Icc.mp hd).2
    have hindex := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    have hcoll := (Finset.mem_filter.mp hn).2
    have hend : n + d < p := by omega
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      exact ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩,
        Finset.mem_Ico.mpr ⟨Nat.zero_le _, hend⟩⟩
    · change n < n + d ∧ n + d - n ≤ H ∧
        n.factorial % p = (n + d).factorial % p
      exact ⟨by omega, by simpa only [Nat.add_sub_cancel_left] using hdH, hcoll⟩

/-- Exact decomposition of the number of short-gap pairs as a sum over gaps. -/
theorem factorialShortGapCollisions_card_eq_sum (p H : ℕ) :
    (factorialShortGapCollisions p H).card =
      ∑ d ∈ Finset.Icc 1 H, (factorialGapCollisions p d).card := by
  classical
  have hdisj : (↑(Finset.Icc 1 H) : Set ℕ).PairwiseDisjoint
      (fun d => (factorialGapCollisions p d).image (fun n => (n, n + d))) := by
    intro d _ e _ hde
    apply Finset.disjoint_left.mpr
    intro q hqd hqe
    rcases Finset.mem_image.mp hqd with ⟨n, hn, rfl⟩
    rcases Finset.mem_image.mp hqe with ⟨m, hm, hpair⟩
    have hfst : m = n := congrArg Prod.fst hpair
    have hsnd : m + e = n + d := congrArg Prod.snd hpair
    apply hde
    omega
  rw [factorialShortGapCollisions_eq_biUnion, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.card_image_of_injective
  intro a b hab
  exact congrArg Prod.fst hab

/-- For prime `p`, the total is also the sum of the distinct root counts of `P_d - 1`. -/
theorem factorialShortGapCollisions_card_eq_sum_roots (p H : ℕ) (hp : p.Prime) :
    letI : Fact p.Prime := ⟨hp⟩
    (factorialShortGapCollisions p H).card =
      ∑ d ∈ Finset.Icc 1 H,
        (factorialCollisionPolynomial (ZMod p) d).roots.toFinset.card := by
  let : Fact p.Prime := ⟨hp⟩
  rw [factorialShortGapCollisions_card_eq_sum]
  apply Finset.sum_congr rfl
  intro d hd
  exact factorialGapCollisions_card_eq_polynomial_roots p d hp
    (by have := (Finset.mem_Icc.mp hd).1; omega)

/-- The finite arithmetic sum `1 + ⋯ + H`. -/
theorem sum_Icc_one_id (H : ℕ) :
    (∑ d ∈ Finset.Icc 1 H, d) = H * (H + 1) / 2 := by
  have hsum : (∑ d ∈ Finset.Icc 1 H, d) = ∑ d ∈ Finset.range (H + 1), d := by
    have h := Finset.sum_range_add_sum_Ico (fun d : ℕ => d) (show 1 ≤ H + 1 by omega)
    simpa only [Finset.range_one, Finset.sum_singleton, zero_add,
      Finset.Ico_add_one_right_eq_Icc] using h
  rw [hsum, Finset.sum_range_id]
  simp only [Nat.add_sub_cancel, Nat.mul_comm]

/-- Summing the fixed-gap bounds gives the triangular bound. -/
theorem sum_factorialGapCollisions_card_le (p H : ℕ) (hp : p.Prime) :
    (∑ d ∈ Finset.Icc 1 H, (factorialGapCollisions p d).card) ≤ H * (H + 1) / 2 := by
  calc
    (∑ d ∈ Finset.Icc 1 H, (factorialGapCollisions p d).card) ≤
        ∑ d ∈ Finset.Icc 1 H, d := by
      apply Finset.sum_le_sum
      intro d hd
      exact factorialGapCollisions_card_le p d hp (by have := (Finset.mem_Icc.mp hd).1; omega)
    _ = H * (H + 1) / 2 := sum_Icc_one_id H

/-- At most `H(H+1)/2` factorial collision pairs have positive gap at most `H`. -/
theorem factorialShortGapCollisions_card_le (p H : ℕ) (hp : p.Prime) :
    (factorialShortGapCollisions p H).card ≤ H * (H + 1) / 2 := by
  rw [factorialShortGapCollisions_card_eq_sum]
  exact sum_factorialGapCollisions_card_le p H hp

/-- The pair bound with the natural-remainder predicate and index interval expanded. -/
theorem factorial_mod_short_gap_pairs_card_le (p H : ℕ) (hp : p.Prime) :
    (((Finset.Ico 0 p).product (Finset.Ico 0 p)).filter
      (fun nm => nm.1 < nm.2 ∧ nm.2 - nm.1 ≤ H ∧
        nm.1.factorial % p = nm.2.factorial % p)).card ≤ H * (H + 1) / 2 :=
  factorialShortGapCollisions_card_le p H hp

/-- The same pair bound for the indices `1 ≤ n < m < p` in the specification. -/
theorem factorial_mod_short_gap_spec_pairs_card_le (p H : ℕ) (hp : p.Prime) :
    (((Finset.Ico 1 p).product (Finset.Ico 1 p)).filter
      (fun nm => nm.1 < nm.2 ∧ nm.2 - nm.1 ≤ H ∧
        nm.1.factorial % p = nm.2.factorial % p)).card ≤ H * (H + 1) / 2 := by
  calc
    (((Finset.Ico 1 p).product (Finset.Ico 1 p)).filter
      (fun nm => nm.1 < nm.2 ∧ nm.2 - nm.1 ≤ H ∧
        nm.1.factorial % p = nm.2.factorial % p)).card ≤
          (factorialShortGapCollisions p H).card := by
      apply Finset.card_le_card
      intro nm hnm
      have hfilter := Finset.mem_filter.mp hnm
      have hmem := Finset.mem_product.mp hfilter.1
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_product.mpr
        exact ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hmem.1).2⟩,
          Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_Ico.mp hmem.2).2⟩⟩
      · exact hfilter.2
    _ ≤ H * (H + 1) / 2 := factorialShortGapCollisions_card_le p H hp

end Erdos478
