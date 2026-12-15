import Mathlib

/-!
# Arithmetic descent for the three-cubes progression curve

This development does not import the Erdős 672 specification. The intended
route is an explicit two-isogeny descent; no elliptic-curve rank theorem is
assumed.
-/

namespace Erdos672CubicDescent

/-- In a coprime integral model of `y² = x(x²+A x+B)`, the squarefree
part of `M*N` divides the constant coefficient `B`. -/
theorem squarefree_part_divides_constant
    (M N A B Z : ℤ) (hM : M ≠ 0) (hN : N ≠ 0)
    (hMN : IsCoprime M N)
    (h : Z^2 = M*N*(M^2+A*M*N+B*N^2)) :
    ∃ d t : ℕ, Squarefree d ∧ d ∣ B.natAbs ∧
      (M*N).natAbs = d*t^2 := by
  let Q : ℤ := M^2+A*M*N+B*N^2
  obtain ⟨d,t,htd,hsq⟩ := Nat.sq_mul_squarefree ((M*N).natAbs)
  have hcore : (M*N).natAbs = d*t^2 := by nlinarith [htd]
  have hprod0 : (M*N).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mul_ne_zero hM hN)
  have ht : t ≠ 0 := by
    intro ht0
    apply hprod0
    simp [hcore, ht0]
  have hz : Z.natAbs^2 = d*t^2*Q.natAbs := by
    have h' : Z^2 = M*N*Q := by simpa only [Q] using h
    have hh := congrArg Int.natAbs h'
    simpa only [Int.natAbs_pow, Int.natAbs_mul, hcore] using hh
  have htdvd : t ∣ Z.natAbs := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [hz]
    exact ⟨d*Q.natAbs, by ring⟩
  obtain ⟨w,hw⟩ := htdvd
  have hw2 : w^2 = d*Q.natAbs := by
    have heq : t^2*w^2 = t^2*(d*Q.natAbs) := by
      rw [← mul_pow, ← hw, hz]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 ht) heq
  have hdw : d ∣ w := (hsq.dvd_pow_iff_dvd (by decide : (2:ℕ) ≠ 0)).mp
    (hw2 ▸ dvd_mul_right d Q.natAbs)
  obtain ⟨v,hv⟩ := hdw
  have hdQ : d ∣ Q.natAbs := by
    have heq : d*(d*v^2) = d*Q.natAbs := by
      rw [← hw2, hv]
      ring
    have hd0 : d ≠ 0 := hsq.ne_zero
    refine ⟨v^2, ?_⟩
    exact (mul_left_cancel₀ hd0 heq).symm
  have hdQZ : (d:ℤ) ∣ Q := Int.natCast_dvd.mpr hdQ
  have hdMN : (d:ℤ) ∣ M*N := Int.natCast_dvd.mpr (by rw [hcore]; exact dvd_mul_right d (t^2))
  have hQN : IsCoprime Q N := by
    have heq : Q = M^2+(A*M+B*N)*N := by dsimp [Q]; ring
    rw [heq]
    exact (hMN.pow_left (m := 2)).add_mul_right_left (A*M+B*N)
  have hdN : IsCoprime (d:ℤ) N := hQN.of_isCoprime_of_dvd_left hdQZ
  have hdM : (d:ℤ) ∣ M := hdN.dvd_of_dvd_mul_right hdMN
  have hdBN2 : (d:ℤ) ∣ B*N^2 := by
    have h1 : (d:ℤ) ∣ M^2 := dvd_pow hdM (by decide)
    have h2 : (d:ℤ) ∣ A*M*N := by
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdM A) N
    have h3 := dvd_sub (dvd_sub hdQZ h1) h2
    have heq : Q-M^2-A*M*N = B*N^2 := by dsimp [Q]; ring
    rw [← heq]
    exact h3
  have hdB : (d:ℤ) ∣ B := hdN.pow_right.dvd_of_dvd_mul_right hdBN2
  exact ⟨d,t,hsq,Int.natCast_dvd.mp hdB,hcore⟩

/-- Every nonzero rational point on a cubic with a rational 2-torsion point
has the squareclass of a signed squarefree divisor of `B`. -/
theorem rational_squareclass_divides_constant
    (A B : ℤ) (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2 = x*(x^2+(A:ℚ)*x+B)) :
    ∃ d : ℕ, Squarefree d ∧ d ∣ B.natAbs ∧
      ∃ t : ℚ, x = (d:ℚ)*t^2 ∨ x = -(d:ℚ)*t^2 := by
  let M : ℤ := x.num
  let N : ℤ := x.den
  have hM : M ≠ 0 := Rat.num_ne_zero.mpr hx
  have hN : N ≠ 0 := by dsimp [N]; exact_mod_cast x.den_ne_zero
  have hNQ : (N:ℚ) ≠ 0 := by exact_mod_cast hN
  have hxdef : (M:ℚ)/(N:ℚ) = x := by dsimp [M,N]; exact Rat.num_div_den x
  let Q : ℤ := M*N*(M^2+A*M*N+B*N^2)
  have hq : ((y*(N:ℚ)^2)^2) = (Q:ℚ) := by
    dsimp [Q]
    push_cast
    rw [← hxdef] at hy
    field_simp at hy
    linear_combination (N:ℚ)*hy
  have his : IsSquare (Q:ℚ) := ⟨y*(N:ℚ)^2, by simpa only [pow_two] using hq.symm⟩
  obtain ⟨Z,hZ⟩ := (Rat.isSquare_intCast_iff.mp his).exists_sq
  have hMN : IsCoprime M N := by dsimp [M,N]; exact Rat.isCoprime_num_den x
  obtain ⟨d,t,hsq,hdB,ht⟩ :=
    squarefree_part_divides_constant M N A B Z hM hN hMN (by simpa [Q] using hZ.symm)
  refine ⟨d,hsq,hdB,(t:ℚ)/(N:ℚ),?_⟩
  rcases Int.natAbs_eq_iff.mp ht with hh | hh
  · left
    rw [← hxdef]
    have hhq : (M:ℚ)*(N:ℚ) = (d:ℚ)*(t:ℚ)^2 := by exact_mod_cast hh
    field_simp
    nlinarith [hhq]
  · right
    rw [← hxdef]
    have hhq : (M:ℚ)*(N:ℚ) = -(d:ℚ)*(t:ℚ)^2 := by
      have hhq' : (M:ℚ)*(N:ℚ) = -((d*t^2:ℕ):ℚ) := by exact_mod_cast hh
      simpa only [Nat.cast_mul, Nat.cast_pow, neg_mul] using hhq'
    field_simp
    nlinarith [hhq]

/-- The only squarefree positive divisors of 27. -/
lemma squarefree_dvd_twenty_seven {d : ℕ} (hs : Squarefree d) (hd : d ∣ 27) :
    d = 1 ∨ d = 3 := by
  have hd' : d ∣ 3^3 := by norm_num at hd ⊢; exact hd
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd'
  interval_cases k <;> norm_num at *
  all_goals
    have hunit : IsUnit (3:ℕ) := hs 3 (by norm_num)
    norm_num at hunit

/-- For either of our two isogenous cubics, the x-coordinate has one of
four possible signed squareclasses. -/
theorem rational_squareclasses_twenty_seven
    (A B : ℤ) (hB : B.natAbs = 27) (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2 = x*(x^2+(A:ℚ)*x+B)) :
    (∃ t : ℚ, x = t^2) ∨ (∃ t : ℚ, x = 3*t^2) ∨
      (∃ t : ℚ, x = -(t^2)) ∨ (∃ t : ℚ, x = -(3*t^2)) := by
  obtain ⟨d,hs,hd,t,he⟩ := rational_squareclass_divides_constant A B x y hx hy
  rw [hB] at hd
  rcases squarefree_dvd_twenty_seven hs hd with rfl | rfl
  · rcases he with he | he
    · exact Or.inl ⟨t,by simpa using he⟩
    · exact Or.inr (Or.inr (Or.inl ⟨t,by simpa using he⟩))
  · rcases he with he | he
    · exact Or.inr (Or.inl ⟨t,by simpa using he⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨t,by simpa [neg_mul] using he⟩))

/-- The quadratic factor of the first cubic is strictly positive. -/
lemma positive_quadratic (x : ℚ) : 0 < x^2+9*x+27 := by
  nlinarith [sq_nonneg (2*x+9)]

/-- Every non-torsion affine point of the first cubic has positive
x-coordinate and lies in squareclass 1 or 3. -/
theorem first_curve_squareclasses (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2+9*x+27)) :
    0 < x ∧ ((∃ t : ℚ, x=t^2) ∨ (∃ t : ℚ, x=3*t^2)) := by
  have hq := positive_quadratic x
  have hxpos : 0 < x := by
    by_contra hh
    have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hh) hx
    have hm := mul_neg_of_neg_of_pos hneg hq
    nlinarith [sq_nonneg y]
  refine ⟨hxpos,?_⟩
  have hclasses := rational_squareclasses_twenty_seven 9 27 rfl x y hx (by simpa using hy)
  rcases hclasses with h | h | ⟨t,ht⟩ | ⟨t,ht⟩
  · exact Or.inl h
  · exact Or.inr h
  · nlinarith [sq_nonneg t]
  · nlinarith [sq_nonneg t]

/- The local calculations are finite and kernel checked, not calls to an
external point-counting or rank oracle. -/
def red3_9 : ZMod 9 →+* ZMod 3 := ZMod.castHom (show 3 ∣ 9 by decide) (ZMod 3)
def red3_27 : ZMod 27 →+* ZMod 3 := ZMod.castHom (show 3 ∣ 27 by decide) (ZMod 3)
def red2_8 : ZMod 8 →+* ZMod 2 := ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)

set_option maxHeartbeats 4000000 in
lemma residue9a : ∀ a : ZMod 9, red3_9 a ≠ 0 → 3*a^4 = 3 := by decide
lemma residue9b : ∀ z : ZMod 9, z^2 ≠ 3 := by decide
set_option maxHeartbeats 4000000 in
lemma residue27a : ∀ a : ZMod 27, red3_27 a = 0 →
    3*a^4 = 0 ∧ 18*a^2 = 0 := by decide
lemma residue27b : ∀ b : ZMod 27, red3_27 b ≠ 0 → -9*b^4 = 18 := by decide
lemma residue27c : ∀ z : ZMod 27, z^2 ≠ 18 := by decide
set_option maxHeartbeats 4000000 in
lemma residue8 : ∀ a b z : ZMod 8, red2_8 b ≠ 0 →
    z^2 ≠ a^4+9*a^2*b^2+27*b^4 := by decide

/-- The class-3 covering for the partner curve has no primitive integral
point. The first case is obstructed modulo 9, the second modulo 27. -/
theorem partner_quartic_no_primitive (m n z : ℤ) (hc : IsCoprime m n) :
    z^2 ≠ 3*m^4-18*m^2*n^2-9*n^4 := by
  intro h
  by_cases hm : (3:ℤ) ∣ m
  · have hn : ¬(3:ℤ) ∣ n := by
      intro hn
      have hu := hc.isUnit_of_dvd' hm hn
      norm_num [Int.isUnit_iff] at hu
    have hm3 : (m : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mpr hm
    have hn3 : (n : ZMod 3) ≠ 0 := by
      intro h0
      exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp h0)
    have hm27 : red3_27 (m : ZMod 27) = 0 := by simpa [red3_27] using hm3
    have hn27 : red3_27 (n : ZMod 27) ≠ 0 := by simpa [red3_27] using hn3
    obtain ⟨ha,hb⟩ := residue27a (m : ZMod 27) hm27
    have hc3 := residue27b (n : ZMod 27) hn27
    have heq := congrArg (fun x : ℤ => (x : ZMod 27)) h
    push_cast at heq
    apply residue27c (z : ZMod 27)
    calc
      (z : ZMod 27)^2 = 3*(m : ZMod 27)^4-18*(m : ZMod 27)^2*(n : ZMod 27)^2-
          9*(n : ZMod 27)^4 := heq
      _ = 18 := by linear_combination ha - hb*(n : ZMod 27)^2 + hc3
  · have hm3 : (m : ZMod 3) ≠ 0 := by
      intro h0
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp h0)
    have hm9 : red3_9 (m : ZMod 9) ≠ 0 := by simpa [red3_9] using hm3
    have ha := residue9a (m : ZMod 9) hm9
    have heq := congrArg (fun x : ℤ => (x : ZMod 9)) h
    push_cast at heq
    apply residue9b (z : ZMod 9)
    calc
      (z : ZMod 9)^2 = 3*(m : ZMod 9)^4-18*(m : ZMod 9)^2*(n : ZMod 9)^2-
          9*(n : ZMod 9)^4 := heq
      _ = 3 := by
        simp only [show (18 : ZMod 9) = 0 by decide,
          show (9 : ZMod 9) = 0 by decide, zero_mul, sub_zero]
        exact ha

/-- The class 3 cannot occur on the isogenous partner curve. -/
theorem partner_no_three_squareclass (t y : ℚ) (ht : t ≠ 0) :
    y^2 ≠ (3*t^2)*((3*t^2)^2-18*(3*t^2)-27) := by
  intro hy
  let m : ℤ := t.num
  let n : ℤ := t.den
  have hm : m ≠ 0 := Rat.num_ne_zero.mpr ht
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast t.den_ne_zero
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have htdef : (m:ℚ)/(n:ℚ) = t := by dsimp [m,n]; exact Rat.num_div_den t
  have hquart : (y/(3*t))^2 = 3*t^4-18*t^2-9 := by
    field_simp
    linear_combination hy
  let K : ℤ := 3*m^4-18*m^2*n^2-9*n^4
  have hcleared : (y/(3*t)*(n:ℚ)^2)^2 = (K:ℚ) := by
    calc
      (y/(3*t)*(n:ℚ)^2)^2 = (y/(3*t))^2*(n:ℚ)^4 := by ring
      _ = (3*t^4-18*t^2-9)*(n:ℚ)^4 := by rw [hquart]
      _ = (K:ℚ) := by
        dsimp [K]
        push_cast
        rw [← htdef]
        field_simp
  have hs : IsSquare (K:ℚ) := ⟨y/(3*t)*(n:ℚ)^2, by simpa [pow_two] using hcleared.symm⟩
  obtain ⟨z,hz⟩ := (Rat.isSquare_intCast_iff.mp hs).exists_sq
  have hc : IsCoprime m n := by dsimp [m,n]; exact Rat.isCoprime_num_den t
  exact partner_quartic_no_primitive m n z hc (by simpa [K] using hz.symm)

/-- Translation by the rational 2-torsion point on the partner curve,
expressed entirely by rational functions. -/
theorem partner_translate_two_torsion (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2-18*x-27)) :
    (27*y/x^2)^2 = (-27/x)*((-27/x)^2-18*(-27/x)-27) := by
  field_simp
  linear_combination hy

/-- The negative unit squareclass is ruled out by translation to class 3. -/
theorem partner_no_negative_squareclass (t y : ℚ) (ht : t ≠ 0) :
    y^2 ≠ (-(t^2))*((-(t^2))^2-18*(-(t^2))-27) := by
  intro hy
  have hx : -(t^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ht)
  have htrans := partner_translate_two_torsion (-(t^2)) y hx hy
  have hu : (-27 : ℚ)/(-(t^2)) = 3*(3/t)^2 := by field_simp; ring
  rw [hu] at htrans
  have ht' : (3:ℚ)/t ≠ 0 := div_ne_zero (by norm_num) ht
  exact partner_no_three_squareclass (3/t) (27*y/(-(t^2))^2) ht' htrans

/-- The partner has only squareclasses 1 and -3. This is the local
half of the explicit 2-isogeny descent. -/
theorem partner_squareclasses (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2-18*x-27)) :
    (∃ t : ℚ, x=t^2) ∨ (∃ t : ℚ, x=-(3*t^2)) := by
  have hc := rational_squareclasses_twenty_seven (-18) (-27) rfl x y hx (by push_cast; nlinarith [hy])
  rcases hc with h | ⟨t,ht⟩ | ⟨t,ht⟩ | h
  · exact Or.inl h
  · have ht0 : t ≠ 0 := by intro ht0; simp [ht0] at ht; exact hx ht
    have hh := partner_no_three_squareclass t y ht0
    apply False.elim
    apply hh
    simpa only [ht] using hy
  · have ht0 : t ≠ 0 := by intro ht0; simp [ht0] at ht; exact hx ht
    have hh := partner_no_negative_squareclass t y ht0
    apply False.elim
    apply hh
    simpa only [ht] using hy
  · exact Or.inr h

/-- The class-1 covering of the first curve has no point with odd
denominator; this is the elementary mod-8 step behind the descent. -/
theorem first_quartic_den_even (m n z : ℤ)
    (h : z^2=m^4+9*m^2*n^2+27*n^4) : (2:ℤ) ∣ n := by
  by_contra hn
  have hn2 : (n : ZMod 2) ≠ 0 := by
    intro h0
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mp h0)
  have hn8 : red2_8 (n : ZMod 8) ≠ 0 := by simpa [red2_8] using hn2
  have heq := congrArg (fun x : ℤ => (x : ZMod 8)) h
  push_cast at heq
  exact residue8 (m : ZMod 8) (n : ZMod 8) (z : ZMod 8) hn8 heq

/-- At every nonzero point with square x-coordinate, a square root of that
coordinate has even denominator. -/
theorem first_squareclass_even_den (t y : ℚ) (ht : t ≠ 0)
    (hy : y^2=t^2*(t^4+9*t^2+27)) : 2 ∣ t.den := by
  let m : ℤ := t.num
  let n : ℤ := t.den
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast t.den_ne_zero
  have hnQ : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  have htdef : (m:ℚ)/(n:ℚ) = t := by dsimp [m,n]; exact Rat.num_div_den t
  have hquart : (y/t)^2=t^4+9*t^2+27 := by
    field_simp
    linear_combination hy
  let K : ℤ := m^4+9*m^2*n^2+27*n^4
  have hcleared : (y/t*(n:ℚ)^2)^2 = (K:ℚ) := by
    calc
      (y/t*(n:ℚ)^2)^2 = (y/t)^2*(n:ℚ)^4 := by ring
      _ = (t^4+9*t^2+27)*(n:ℚ)^4 := by rw [hquart]
      _ = (K:ℚ) := by
        dsimp [K]
        push_cast
        rw [← htdef]
        field_simp
  have hs : IsSquare (K:ℚ) := ⟨y/t*(n:ℚ)^2, by simpa [pow_two] using hcleared.symm⟩
  obtain ⟨z,hz⟩ := (Rat.isSquare_intCast_iff.mp hs).exists_sq
  have hn2 : (2:ℤ) ∣ n := first_quartic_den_even m n z (by simpa [K] using hz.symm)
  dsimp [n] at hn2
  exact_mod_cast hn2

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A nonzero class-1 point is in the 2-adic formal neighborhood of
infinity. The valuation is the additive valuation on rationals. -/
theorem first_squareclass_val_negative (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2+9*x+27)) (hs : ∃ t : ℚ, x=t^2) :
    padicValRat 2 x < 0 := by
  obtain ⟨t,ht⟩ := hs
  have ht0 : t ≠ 0 := by intro hh; simp [hh] at ht; exact hx ht
  have hy' : y^2=t^2*(t^4+9*t^2+27) := by rw [ht] at hy; nlinarith [hy]
  have hden : 2 ∣ t.den := first_squareclass_even_den t y ht0 hy'
  have hnum : ¬2 ∣ t.num.natAbs := by
    intro hh
    have hdiv : 2 ∣ Nat.gcd t.num.natAbs t.den := Nat.dvd_gcd hh hden
    rw [t.reduced.gcd_eq_one] at hdiv
    norm_num at hdiv
  have hnumval : padicValInt 2 t.num = 0 := by
    dsimp [padicValInt]
    exact padicValNat.eq_zero_of_not_dvd hnum
  have hdenval : 1 ≤ padicValNat 2 t.den := one_le_padicValNat_of_dvd t.den_ne_zero hden
  have htval : padicValRat 2 t < 0 := by
    rw [padicValRat_def, hnumval]
    simp only [Nat.cast_zero, zero_sub, neg_lt_zero]
    exact_mod_cast hdenval
  rw [ht, padicValRat.pow]
  norm_num
  omega

/-- The x-coordinate of duplication on the first cubic. -/
def dupX (x : ℚ) : ℚ :=
  (x^2-27)^2/(4*x*(x^2+9*x+27))

/-- Translation by the rational point of order two on the first cubic. -/
theorem first_translate_two_torsion (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2+9*x+27)) :
    (-27*y/x^2)^2 = (27/x)*((27/x)^2+9*(27/x)+27) := by
  field_simp
  linear_combination hy

/-- Translation by 2-torsion does not change the doubled x-coordinate. -/
theorem dupX_translate (x : ℚ) (hx : x ≠ 0) : dupX (27/x) = dupX x := by
  have hq : x^2+9*x+27 ≠ 0 := ne_of_gt (positive_quadratic x)
  have hq' : (27/x)^2+9*(27/x)+27 ≠ 0 := ne_of_gt (positive_quadratic (27/x))
  have hq2 : x*(x+9)+27 ≠ 0 := by nlinarith [positive_quadratic x]
  have hq3 : 27+x*9+x^2 ≠ 0 := by nlinarith [positive_quadratic x]
  dsimp [dupX]
  field_simp [hq2,hq3]
  ring

/-- Any nonzero point on the first curve has a nonzero class-1 translate.
The translate has the same doubled x-coordinate. -/
theorem first_square_representative (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2+9*x+27)) :
    ∃ X Y : ℚ, X ≠ 0 ∧ Y^2=X*(X^2+9*X+27) ∧
      (∃ t : ℚ, X=t^2) ∧ dupX X=dupX x := by
  rcases (first_curve_squareclasses x y hx hy).2 with ⟨t,ht⟩ | ⟨t,ht⟩
  · exact ⟨x,y,hx,hy,⟨t,ht⟩,rfl⟩
  · have ht0 : t ≠ 0 := by intro ht0; simp [ht0] at ht; exact hx ht
    have hX : (27:ℚ)/x ≠ 0 := div_ne_zero (by norm_num) hx
    have hsq : (27:ℚ)/x=(3/t)^2 := by rw [ht]; field_simp; ring
    exact ⟨27/x,-27*y/x^2,hX,first_translate_two_torsion x y hx hy,
      ⟨3/t,hsq⟩,dupX_translate x hx⟩

/-- The x-coordinate of the dual 2-isogeny, scaled back to the first curve. -/
def dualX (u : ℚ) : ℚ := (u-18-27/u)/4

/-- Translation by the partner's 2-torsion lies in the kernel of the dual
isogeny, as verified by a rational-function identity. -/
theorem dualX_translate (u : ℚ) (hu : u ≠ 0) : dualX (-27/u) = dualX u := by
  dsimp [dualX]
  field_simp
  ring

/-- A class-1 point on the first curve lifts explicitly to the partner. -/
theorem first_square_lift_partner (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2+9*x+27)) (hs : ∃ t : ℚ, x=t^2) :
    ∃ u v : ℚ, u ≠ 0 ∧ v^2=u*(u^2-18*u-27) ∧ dualX u=x := by
  obtain ⟨t,ht⟩ := hs
  have ht0 : t ≠ 0 := by intro ht0; simp [ht0] at ht; exact hx ht
  have hz : (y/t)^2=x^2+9*x+27 := by
    rw [ht] at hy ⊢
    field_simp
    linear_combination hy
  let u : ℚ := 2*x+9+2*(y/t)
  let v : ℚ := 2*t*u
  have hroot : u^2=(4*x+18)*u+27 := by dsimp [u]; nlinarith [hz]
  have hu : u ≠ 0 := by intro hu; rw [hu] at hroot; norm_num at hroot
  have hv : v^2=u*(u^2-18*u-27) := by
    dsimp [v]
    linear_combination -u*hroot-4*u^2*ht
  have hdual : dualX u=x := by
    dsimp [dualX]
    field_simp
    linear_combination hroot
  exact ⟨u,v,hu,hv,hdual⟩

/-- Every partner point has a class-1 representative with the same image
under the dual isogeny. -/
theorem partner_square_representative (u v : ℚ) (hu : u ≠ 0)
    (hv : v^2=u*(u^2-18*u-27)) :
    ∃ U V : ℚ, U ≠ 0 ∧ V^2=U*(U^2-18*U-27) ∧
      (∃ w : ℚ, U=w^2) ∧ dualX U=dualX u := by
  rcases partner_squareclasses u v hu hv with ⟨w,hw⟩ | ⟨w,hw⟩
  · exact ⟨u,v,hu,hv,⟨w,hw⟩,rfl⟩
  · have hw0 : w ≠ 0 := by intro hw0; simp [hw0] at hw; exact hu hw
    have hU : (-27:ℚ)/u ≠ 0 := div_ne_zero (by norm_num) hu
    have hs : (-27:ℚ)/u=(3/w)^2 := by rw [hw]; field_simp; ring
    exact ⟨-27/u,27*v/u^2,hU,partner_translate_two_torsion u v hu hv,
      ⟨3/w,hs⟩,dualX_translate u hu⟩

/-- A squareclass-1 point on the partner explicitly lifts back to the first
curve; its image under the dual isogeny is the doubled x-coordinate. -/
theorem partner_square_lift_first (u v : ℚ) (hu : u ≠ 0)
    (hv : v^2=u*(u^2-18*u-27)) (hs : ∃ w : ℚ, u=w^2) :
    ∃ x y : ℚ, x ≠ 0 ∧ y^2=x*(x^2+9*x+27) ∧ dupX x=dualX u := by
  obtain ⟨w,hw⟩ := hs
  have hw0 : w ≠ 0 := by intro hw0; simp [hw0] at hw; exact hu hw
  have hz : (v/w)^2=u^2-18*u-27 := by
    rw [hw] at hv ⊢
    field_simp
    linear_combination hv
  let x : ℚ := (u-9+v/w)/2
  let y : ℚ := w*x
  have hroot : x^2-(u-9)*x+27=0 := by dsimp [x]; nlinarith [hz]
  have hx : x ≠ 0 := by intro hx; rw [hx] at hroot; norm_num at hroot
  have hy : y^2=x*(x^2+9*x+27) := by
    dsimp [y]
    linear_combination -x*hroot-x^2*hw
  have hphi : u=x+9+27/x := by
    field_simp
    linear_combination -hroot
  have hdup : dupX x=dualX u := by
    rw [hphi]
    have hq : x^2+9*x+27 ≠ 0 := ne_of_gt (positive_quadratic x)
    have hu' : x+9+27/x ≠ 0 := by rw [← hphi]; exact hu
    have hq2 : x*(x+9)+27 ≠ 0 := by nlinarith [positive_quadratic x]
    dsimp [dupX,dualX]
    field_simp [hq2]
    ring
  exact ⟨x,y,hx,hy,hdup⟩

/-- One exact two-isogeny descent step, with a squareclass-1 representative
at both ends. This is a global statement; the partner squareclass exclusion
above is essential. -/
theorem first_square_has_square_half (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2+9*x+27)) (hs : ∃ t : ℚ, x=t^2) :
    ∃ X Y : ℚ, X ≠ 0 ∧ Y^2=X*(X^2+9*X+27) ∧
      (∃ t : ℚ, X=t^2) ∧ dupX X=x := by
  obtain ⟨u,v,hu,hv,hdu⟩ := first_square_lift_partner x y hx hy hs
  obtain ⟨U,V,hU,hV,hUs,hDU⟩ := partner_square_representative u v hu hv
  obtain ⟨q,r,hq,hr,hdq⟩ := partner_square_lift_first U V hU hV hUs
  obtain ⟨Q,R,hQ,hR,hQs,hdQ⟩ := first_square_representative q r hq hr
  refine ⟨Q,R,hQ,hR,hQs,?_⟩
  calc
    dupX Q = dupX q := hdQ
    _ = dualX U := hdq
    _ = dualX u := hDU
    _ = x := hdu

private lemma val2_two : padicValRat 2 (2:ℚ) = 1 := by
  simpa using (padicValRat.self (p:=2) (by decide))
private lemma val2_four : padicValRat 2 (4:ℚ) = 2 := by
  have hh := (padicValRat.pow (p:=2) (2:ℚ) (k:=2))
  norm_num [val2_two] at hh ⊢
  exact hh
private lemma val2_nine : padicValRat 2 (9:ℚ) = 0 := by
  rw [show (9:ℚ) = ((9:ℕ):ℚ) by norm_num, padicValRat.of_nat]
  rw [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬2 ∣ 9)]
  rfl
private lemma val2_twentyseven : padicValRat 2 (27:ℚ) = 0 := by
  rw [show (27:ℚ) = ((27:ℕ):ℚ) by norm_num, padicValRat.of_nat]
  rw [padicValNat.eq_zero_of_not_dvd (by norm_num : ¬2 ∣ 27)]
  rfl

/-- On the 2-adic formal neighborhood of infinity, duplication decreases
the additive x-valuation by exactly two. -/
theorem val2_dupX (x : ℚ) (hxpos : 0 < x) (hv : padicValRat 2 x < 0) :
    padicValRat 2 (dupX x) = padicValRat 2 x - 2 := by
  have hx : x ≠ 0 := ne_of_gt hxpos
  have hqpos := positive_quadratic x
  have hq : x^2+9*x+27 ≠ 0 := ne_of_gt hqpos
  have hxs : x^2-27 ≠ 0 := by
    intro he
    have hs : IsSquare (27:ℚ) := ⟨x, by rw [← pow_two]; linarith⟩
    norm_num at hs
  have hv2 : padicValRat 2 (x^2) = 2*padicValRat 2 x := by
    simp
  have hv27neg : padicValRat 2 (-(27:ℚ)) = 0 := by
    simpa only [padicValRat.neg] using val2_twentyseven
  have hvsub : padicValRat 2 (x^2-27) = 2*padicValRat 2 x := by
    have hlt : padicValRat 2 (x^2) < padicValRat 2 (-(27:ℚ)) := by
      rw [hv2, hv27neg]
      omega
    have he := padicValRat.add_eq_of_lt (p:=2) (q:=x^2) (r:=-(27:ℚ))
      (by simpa only [sub_eq_add_neg] using hxs) (pow_ne_zero 2 hx) (by norm_num) hlt
    simpa only [sub_eq_add_neg, hv2] using he
  have hv9x : padicValRat 2 (9*x) = padicValRat 2 x := by
    rw [padicValRat.mul (by norm_num : (9:ℚ) ≠ 0) hx, val2_nine]
    ring
  have h9xpos : 0 < 9*x+27 := by positivity
  have hv9x27 : padicValRat 2 (9*x+27) = padicValRat 2 x := by
    have hlt : padicValRat 2 (9*x) < padicValRat 2 (27:ℚ) := by
      rw [hv9x,val2_twentyseven]
      exact hv
    have he := padicValRat.add_eq_of_lt (p:=2) (q:=9*x) (r:=27)
      (ne_of_gt h9xpos) (mul_ne_zero (by norm_num) hx) (by norm_num) hlt
    simpa only [hv9x] using he
  have hvq : padicValRat 2 (x^2+9*x+27) = 2*padicValRat 2 x := by
    have hlt : padicValRat 2 (x^2) < padicValRat 2 (9*x+27) := by
      rw [hv2,hv9x27]
      omega
    have he := padicValRat.add_eq_of_lt (p:=2) (q:=x^2) (r:=9*x+27)
      (by simpa only [add_assoc] using hq) (pow_ne_zero 2 hx) (ne_of_gt h9xpos) hlt
    simpa only [← add_assoc, hv2] using he
  have hden : (4:ℚ)*x*(x^2+9*x+27) ≠ 0 := by positivity
  have hnum : (x^2-27)^2 ≠ 0 := pow_ne_zero 2 hxs
  dsimp [dupX]
  rw [padicValRat.div hnum hden, padicValRat.pow, hvsub,
    padicValRat.mul (mul_ne_zero (by norm_num) hx) hq,
    padicValRat.mul (by norm_num : (4:ℚ) ≠ 0) hx, val2_four, hvq]
  norm_num
  ring

/-- There is no nonzero class-1 rational point on the first cubic.  The
measure is the natural number `-v₂(x)`; the explicit isogeny lift makes it
strictly smaller. -/
theorem first_curve_no_square_point (x y : ℚ) (hx : x ≠ 0)
    (hy : y^2=x*(x^2+9*x+27)) (hs : ∃ t : ℚ, x=t^2) : False := by
  have haux (n : ℕ) : ∀ x y : ℚ, x ≠ 0 →
      y^2=x*(x^2+9*x+27) → (∃ t : ℚ, x=t^2) →
      n = (-padicValRat 2 x).toNat → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b ha hb hasq hn
      have hva := first_squareclass_val_negative a b ha hb hasq
      obtain ⟨A,B,hA,hB,hAsq,hdup⟩ := first_square_has_square_half a b ha hb hasq
      have hvA := first_squareclass_val_negative A B hA hB hAsq
      have hApos := (first_curve_squareclasses A B hA hB).1
      have hvdup := val2_dupX A hApos hvA
      rw [hdup] at hvdup
      have hsmall : (-padicValRat 2 A).toNat < n := by omega
      exact ih _ hsmall A B hA hB hAsq rfl
  exact haux _ x y hx hy hs rfl

/-- The first cubic has exactly one affine rational point: its 2-torsion
point `(0,0)`. -/
theorem first_curve_rational_point (x y : ℚ)
    (hy : y^2=x*(x^2+9*x+27)) : x=0 ∧ y=0 := by
  have hx : x=0 := by
    by_contra hx
    obtain ⟨X,Y,hX,hY,hXs,_⟩ := first_square_representative x y hx hy
    exact first_curve_no_square_point X Y hX hY hXs
  have hy0 : y=0 := by rw [hx] at hy; nlinarith [sq_nonneg y]
  exact ⟨hx,hy0⟩

/-- The rational points of `Y²=X³-27` consist of `(3,0)`. -/
theorem mordell_minus_twentyseven_rational_point (X Y : ℚ)
    (h : Y^2=X^3-27) : X=3 ∧ Y=0 := by
  have hc : Y^2=(X-3)*((X-3)^2+9*(X-3)+27) := by
    nlinarith [h]
  obtain ⟨hx,hy⟩ := first_curve_rational_point (X-3) Y hc
  constructor <;> linarith

/-- The classical theorem: three rational cubes in arithmetic progression
are constant, except for the signed progression `a³,0,-a³`. -/
theorem rational_cubes_in_arithmetic_progression (a b c : ℚ)
    (h : a^3+c^3=2*b^3) :
    (a=b ∧ b=c) ∨ (b=0 ∧ a= -c) := by
  have hcube : Function.Injective (fun x : ℚ => x^3) :=
    (show Odd 3 by decide).strictMono_pow.injective
  by_cases hb : b=0
  · right
    refine ⟨hb,?_⟩
    apply hcube
    rw [hb] at h
    nlinarith [h]
  · left
    let u : ℚ := a/b
    let v : ℚ := c/b
    have heq : u^3+v^3=2 := by
      dsimp [u,v]
      field_simp
      linear_combination h
    have hs : u+v ≠ 0 := by
      intro hz
      have hv : v= -u := by linarith
      rw [hv] at heq
      have hzero : u^3+(-u)^3=0 := by ring
      linarith
    have hcurve : (9*(u-v)/(u+v))^2 = (6/(u+v))^3-27 := by
      field_simp
      linear_combination 108*heq
    have hY := (mordell_minus_twentyseven_rational_point (6/(u+v))
      (9*(u-v)/(u+v)) hcurve).2
    have huv : u=v := by
      field_simp at hY
      linarith
    have hac : a=c := by
      dsimp [u,v] at huv
      exact (div_left_inj' hb).mp huv
    have hab : a=b := by
      apply hcube
      rw [← hac] at h
      nlinarith
    exact ⟨hab,hab.symm.trans hac⟩

/-- Exact classification, including the converse for the signed exceptional
family. -/
theorem rational_cubes_in_arithmetic_progression_iff (a b c : ℚ) :
    a^3+c^3=2*b^3 ↔ (a=b ∧ b=c) ∨ (b=0 ∧ a= -c) := by
  constructor
  · exact rational_cubes_in_arithmetic_progression a b c
  · rintro (⟨hab,hbc⟩ | ⟨hb,hac⟩)
    · rw [hab,hbc]
      ring
    · rw [hb,hac]
      ring

/-- The nonzero, nonpositive `x`-coordinates on `y²=x³+1` are `-1`.
The displayed rational map to `Y²=X³-27` is a 3-isogeny; only its
polynomial identity is used here. -/
theorem cubic_plus_one_nonpositive_point (x y : ℚ)
    (hx : x ≠ 0) (hxle : x ≤ 0) (hy : y^2=x^3+1) : x= -1 ∧ y=0 := by
  have hx2 : x^2 ≠ 0 := pow_ne_zero _ hx
  have hmap : (y*(x^3-8)/x^3)^2 = ((x^3+4)/x^2)^3-27 := by
    field_simp
    linear_combination (x^3-8)^2*hy
  have hX := (mordell_minus_twentyseven_rational_point
    ((x^3+4)/x^2) (y*(x^3-8)/x^3) hmap).1
  have heq : x^3+4=3*x^2 := (div_eq_iff hx2).mp hX
  have hfac : (x-2)^2*(x+1)=0 := by
    calc
      _ = x^3-3*x^2+4 := by ring
      _ = 0 := by linarith
  have hxm2 : x-2 ≠ 0 := by linarith
  have hxp1 : x+1=0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hxm2)
  have hx1 : x= -1 := by linarith
  refine ⟨hx1, ?_⟩
  rw [hx1] at hy
  nlinarith [sq_nonneg y]

/-- A nonconstant three-term positive rational arithmetic progression does
not have a cube product, even without any coprimality assumption. -/
theorem positive_rational_AP_product_not_cube (A B C q : ℚ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hap : A+C=2*B) (hne : A ≠ B) : A*B*C ≠ q^3 := by
  intro hprod
  have hq3 : 0 < q^3 := by rw [← hprod]; positivity
  have hqpos : 0 < q := by
    by_contra h
    have hqle : q ≤ 0 := le_of_not_gt h
    have hm := mul_nonpos_of_nonpos_of_nonneg hqle (sq_nonneg q)
    nlinarith only [hq3,hm]
  have hBne : B ≠ 0 := ne_of_gt hB
  let x : ℚ := -q/B
  let y : ℚ := (C-A)/(2*B)
  have hxneg : x < 0 := by
    dsimp [x]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hqpos) hB
  have hy : y^2=x^3+1 := by
    dsimp [x,y]
    field_simp
    linear_combination B*(A+C+2*B)*hap - 4*hprod
  have hyzero := (cubic_plus_one_nonpositive_point x y (ne_of_lt hxneg)
    (le_of_lt hxneg) hy).2
  dsimp [y] at hyzero
  have hCA : C-A=0 := by
    have := (div_eq_zero_iff).mp hyzero
    rcases this with hh | hh
    · exact hh
    · exfalso
      apply hBne
      nlinarith only [hh]
  apply hne
  linarith only [hap,hCA]

/-- The same product obstruction applies to every power whose exponent is
an arbitrary multiple of 3. -/
theorem positive_rational_AP_product_not_multiple_three (l : ℕ) (hl : 3 ∣ l)
    (A B C q : ℚ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hap : A+C=2*B) (hne : A ≠ B) : A*B*C ≠ q^l := by
  obtain ⟨t,rfl⟩ := hl
  intro h
  apply positive_rational_AP_product_not_cube A B C (q^t) hA hB hC hap hne
  simpa only [Nat.mul_comm 3 t, pow_mul] using h

end Erdos672CubicDescent
