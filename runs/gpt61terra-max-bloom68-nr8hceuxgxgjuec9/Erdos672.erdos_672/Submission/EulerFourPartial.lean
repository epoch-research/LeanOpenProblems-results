import Submission.Spec
import Mathlib.NumberTheory.FLT.Four

/-!
# Partial results on Euler's four-term arithmetic progression theorem

All proofs in this file are unconditional and do not use the placeholder declarations
in `Submission.Spec`.  Several theorems are *conditional reductions*, with the missing
four-squares or elliptic-curve statement made explicit as a hypothesis.  We do not prove
the full square-product theorem here. The principal results are:

* Exact equivalences between the `(4,2)` spec instance, Fermat's four-squares-in-AP
  statement, and a rational-point bound on `y² = x(x+1)(x+4)`.
* An explicit map from a square product to four nonconstant squares in AP.
* Unconditional exclusions for large first terms, reduced differences at most 20,
  and all exponents divisible by four.
* An explicit 2-isogeny and a kernel-checked local obstruction for the squareclass 3.

The arithmetic results do not assume coprimality unless explicitly stated.
-/

open scoped BigOperators

namespace EulerFourPartial

/-- The basic product identity underlying the elementary gap argument. -/
lemma product_identity (n d : ℕ) :
    n * (n + d) * (n + 2*d) * (n + 3*d) + d^4 =
      (n*(n+3*d) + d^2)^2 := by ring

/-- If the product of four positive AP terms is a square, the difference is necessarily
large compared with the first term. This follows by fitting two consecutive squares
between the quantities in `product_identity`. -/
theorem square_product_forces_large_difference {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (h : n * (n+d) * (n+2*d) * (n+3*d) = q^2) :
    2 * n * (n+3*d) + 3 ≤ d^4 := by
  let a : ℕ := n * (n+3*d)
  have ha : 0 < a := by dsimp [a]; positivity
  have hd2 : 0 < d^2 := pow_pos hd _
  have hprod : q^2 = a * (a + 2*d^2) := by
    dsimp [a]
    calc
      q^2 = n * (n+d) * (n+2*d) * (n+3*d) := h.symm
      _ = n * (n+3*d) * (n * (n+3*d) + 2*d^2) := by ring
  have haux : 0 < 2*a*d^2 := by positivity
  have hq : a < q := by nlinarith [hprod, haux]
  have hid : q^2 + d^4 = (a+d^2)^2 := by
    rw [← h]
    simpa [a] using product_identity n d
  have hd4 : 0 < d^4 := pow_pos hd _
  have hqa : q < a+d^2 := by nlinarith [hid]
  have hsq : (q+1)^2 ≤ (a+d^2)^2 := Nat.pow_le_pow_left (by omega) 2
  dsimp [a] at *
  nlinarith [hsq]

/-- A general, explicit, infinite family for Euler's square case. -/
theorem ap4_not_square_of_gap_bound (n d q : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hbound : d^4 ≤ 2*n*(n+3*d)+2) :
    n * (n+d) * (n+2*d) * (n+3*d) ≠ q^2 := by
  intro h
  have hnecessary := square_product_forces_large_difference hn hd h
  omega

/-- In particular, every positive AP whose first term is at least the square of its
common difference has a non-square product. -/
theorem ap4_not_square_of_sq_le_first (n d q : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hbound : d^2 ≤ n) :
    n * (n+d) * (n+2*d) * (n+3*d) ≠ q^2 := by
  apply ap4_not_square_of_gap_bound n d q hn hd
  have hs := Nat.pow_le_pow_left hbound 2
  nlinarith [hs]

/-- Every even power is a square, so the same gap bound excludes all even exponents. -/
theorem ap4_not_even_power_of_gap_bound (n d q l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hbound : d^4 ≤ 2*n*(n+3*d)+2)
    (hl : 2 ∣ l) :
    n * (n+d) * (n+2*d) * (n+3*d) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    ap4_not_square_of_gap_bound n d (q^r) hn hd hbound

/-- Without any gcd hypothesis, the product of four positive terms cannot be a fourth power.
This is a direct consequence of Fermat's `a^4+b^4≠c²` theorem. -/
theorem ap4_not_fourth (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    n * (n + d) * (n + 2*d) * (n + 3*d) ≠ q^4 := by
  intro h
  have hp : 0 < n * (n+d) * (n+2*d) * (n+3*d) := by positivity
  have hq : q ≠ 0 := by
    intro hq
    simp only [hq] at h
    omega
  have hZ : (n : ℤ) * ((n : ℤ) + d) * ((n : ℤ) + 2*d) *
      ((n : ℤ) + 3*d) = (q : ℤ)^4 := by exact_mod_cast h
  have hid : (n : ℤ) * ((n : ℤ) + d) * ((n : ℤ) + 2*d) *
      ((n : ℤ) + 3*d) + (d : ℤ)^4 =
      ((n : ℤ)^2 + 3*n*d + d^2)^2 := by ring
  rw [hZ] at hid
  exact not_fermat_42 (by exact_mod_cast hq) (by exact_mod_cast (Nat.ne_of_gt hd)) hid

/-- Finset form of the fourth-power result. -/
theorem ap4_range_not_fourth (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    (∏ i ∈ Finset.range 4, (n + i*d)) ≠ q^4 := by
  simpa only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.prod_empty,
    zero_mul, one_mul, add_zero] using ap4_not_fourth n d q hn hd

/-- The actual specification holds for four terms and fourth powers. -/
theorem erdos672_four_four : Erdos672.Erdos672With 4 4 := by
  intro s hs n hn d hd hcop hap q
  have heq : s = (Finset.range 4).image (fun i : ℕ => n + i*d) := by
    ext x
    have hx := Set.ext_iff.mp hap.eq x
    simpa using hx
  have hi : Function.Injective (fun i : ℕ => n + i*d) := by
    intro x y h
    apply Nat.mul_right_cancel hd
    exact Nat.add_left_cancel h
  rw [heq, Finset.prod_image hi.injOn]
  exact ap4_range_not_fourth n d q hn hd

/-- Every exponent divisible by four is excluded at length four. -/
theorem erdos672_four_multiples_four (l : ℕ) (hl : 4 ∣ l) :
    Erdos672.Erdos672With 4 l := by
  obtain ⟨t, rfl⟩ := hl
  intro s hs n hn d hd hcop hap q
  have hh := erdos672_four_four s hs n hn d hd hcop hap (q^t)
  simpa only [← pow_mul, Nat.mul_comm] using hh


/- The finitely many cases below the general gap bound, for differences up to 20.
The check is kernel-verified (`norm_num` proves each integer nonsquare between
consecutive squares); it is not a probabilistic or native-computation certificate. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
private theorem small_difference_finite_check (n d : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hdmax : d ≤ 20) (hnmax : n < d^2) :
    ¬ IsSquare (n*(n+d)*(n+2*d)*(n+3*d)) := by
  interval_cases d <;> interval_cases n <;> norm_num at *

/-- Euler's square theorem for every positive first term and every difference at most 20,
without a coprimality assumption. The unbounded range of first terms is handled by
`ap4_not_square_of_sq_le_first`; only a finite remainder is checked. -/
theorem ap4_not_square_of_difference_le_twenty (n d q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hdmax : d ≤ 20) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2 := by
  by_cases hlarge : d^2 ≤ n
  · exact ap4_not_square_of_sq_le_first n d q hn hd hlarge
  · intro h
    have hs : IsSquare (n*(n+d)*(n+2*d)*(n+3*d)) := ⟨q, by simpa [pow_two] using h⟩
    exact small_difference_finite_check n d hn hd hdmax (by omega) hs

/-- Exclude every even exponent for differences at most 20. -/
theorem ap4_not_even_power_of_difference_le_twenty (n d q l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hdmax : d ≤ 20) (hl : 2 ∣ l) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    ap4_not_square_of_difference_le_twenty n d (q^r) hn hd hdmax


/-- Twice a nonzero integer square cannot be an integer square. -/
lemma not_square_twice_nonzero (a b : ℕ) (hb : b ≠ 0) : a^2 ≠ 2*b^2 := by
  intro h
  have hq : (a : ℚ)^2 = 2*(b : ℚ)^2 := by exact_mod_cast h
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hs : IsSquare (2 : ℚ) := by
    refine ⟨(a : ℚ)/(b : ℚ), ?_⟩
    field_simp
    nlinarith [hq]
  norm_num at hs

/-- Euler's square-product theorem would imply Fermat's theorem on four squares. -/
theorem four_squares_of_euler_nat
    (hEuler : ∀ (n d q : ℕ), 0<n → 0<d →
       n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2)
    (a b c e : ℕ) (h1 : a^2+c^2 = 2*b^2) (h2 : b^2+e^2=2*c^2) :
    a^2 = b^2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hab
  · let n := a^2
    let d := b^2-a^2
    have hd : 0 < d := by dsimp [d]; omega
    have hn : 0 < n := by
      by_contra hn
      have hna : a = 0 := by dsimp [n] at hn; nlinarith
      have hnb : b ≠ 0 := by intro h; simp [h] at hab
      have hc : c^2 = 2*b^2 := by simpa [hna] using h1
      exact not_square_twice_nonzero c b hnb hc
    have hb : b^2 = n+d := by dsimp [n,d]; omega
    have hc : c^2 = n+2*d := by dsimp [n,d]; omega
    have he : e^2 = n+3*d := by dsimp [n,d]; omega
    have hprod : n*(n+d)*(n+2*d)*(n+3*d) = (a*b*c*e)^2 := by
      rw [← hb, ← hc, ← he]
      dsimp [n]
      ring
    exact hEuler n d (a*b*c*e) hn hd hprod
  · let n := e^2
    let d := c^2-e^2
    have hd : 0 < d := by dsimp [d]; omega
    have hn : 0 < n := by
      by_contra hn
      have hne : e = 0 := by dsimp [n] at hn; nlinarith
      have hnc : c ≠ 0 := by intro h; dsimp [d] at hd; simp [h,hne] at hd
      have hb : b^2 = 2*c^2 := by simpa [hne] using h2
      exact not_square_twice_nonzero b c hnc hb
    have hc : c^2 = n+d := by dsimp [n,d]; omega
    have hb : b^2 = n+2*d := by dsimp [n,d]; omega
    have ha : a^2 = n+3*d := by dsimp [n,d]; omega
    have hprod : n*(n+d)*(n+2*d)*(n+3*d) = (e*c*b*a)^2 := by
      rw [← hc, ← hb, ← ha]
      dsimp [n]
      ring
    exact hEuler n d (e*c*b*a) hn hd hprod


/-- An explicit polynomial map sends a square product to four nonconstant integer squares
in arithmetic progression. -/
theorem ap4_square_produces_four_squares {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (h : n*(n+d)*(n+2*d)*(n+3*d) = q^2) :
    ∃ a b c e : ℤ, a^2+c^2=2*b^2 ∧ b^2+e^2=2*c^2 ∧ a^2 ≠ b^2 := by
  let N : ℤ := n
  let D : ℤ := d
  let Q : ℤ := q
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hD : 0 < D := by dsimp [D]; exact_mod_cast hd
  have hQ : 0 ≤ Q := by dsimp [Q]; exact_mod_cast (Nat.zero_le q)
  have hZ : N*(N+D)*(N+2*D)*(N+3*D) = Q^2 := by
    dsimp [N,D,Q]
    exact_mod_cast h
  let A : ℤ := -(9*D^3+18*D^2*N+9*D*N^2+6*D*Q+N^3+3*N*Q)
  let B : ℤ := 9*D^3+21*D^2*N+14*D*N^2+3*D*Q+3*N^3+N*Q
  let C : ℤ := 9*D^3+18*D^2*N+13*D*N^2+3*N^3+N*Q
  let E : ℤ := -9*D^3-9*D^2*N+3*D*Q+N^3+3*N*Q
  have h1 : A^2+C^2 = 2*B^2 := by
    dsimp [A,B,C]
    linear_combination -2*(3*D+2*N)^2*hZ
  have h2 : B^2+E^2 = 2*C^2 := by
    dsimp [B,C,E]
    linear_combination -2*(3*D+2*N)^2*hZ
  have hgap : B^2-C^2 = D*(3*D+2*N)*(3*D*N+N^2+3*Q)*(6*D^2+9*D*N+3*N^2+Q) := by
    dsimp [B,C]
    ring
  have hlt : C^2 < B^2 := by
    have hp : 0 < D*(3*D+2*N)*(3*D*N+N^2+3*Q)*(6*D^2+9*D*N+3*N^2+Q) := by positivity
    linarith [hgap]
  refine ⟨E, C, B, A, ?_, ?_, ?_⟩
  · linarith [h2]
  · linarith [h1]
  · nlinarith


/-- Euler's four-factor theorem is equivalent to the nonexistence of four distinct
natural squares in arithmetic progression. -/
theorem euler_iff_four_squares :
    (∀ (n d q : ℕ), 0<n → 0<d → n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2) ↔
    (∀ a b c e : ℕ, a^2+c^2=2*b^2 → b^2+e^2=2*c^2 → a^2=b^2) := by
  constructor
  · intro h a b c e h1 h2
    exact four_squares_of_euler_nat h a b c e h1 h2
  · intro h n d q hn hd hp
    obtain ⟨a, b, c, e, h1, h2, hne⟩ := ap4_square_produces_four_squares hn hd hp
    have hn1 : a.natAbs^2 + c.natAbs^2 = 2*b.natAbs^2 := by
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
        Int.natCast_natAbs, sq_abs] using h1
    have hn2 : b.natAbs^2 + e.natAbs^2 = 2*c.natAbs^2 := by
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
        Int.natCast_natAbs, sq_abs] using h2
    have hn3 := h a.natAbs b.natAbs c.natAbs e.natAbs hn1 hn2
    have hz : a^2=b^2 := by
      have hh := congrArg (fun x : ℕ => (x : ℤ)) hn3
      simpa only [Nat.cast_pow, Int.natCast_natAbs, sq_abs] using hh
    exact hne hz


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma check_mod16 : ∀ a b q : Fin 16,
    b.1 % 2 = 1 →
    (a.1*(a.1+b.1)*(a.1+2*b.1)*(a.1+3*b.1)) % 16 = q.1^2 % 16 →
    a.1 % 8 = 0 ∨ (a.1+b.1) % 8 = 0 ∨
      (a.1+2*b.1) % 8 = 0 ∨ (a.1+3*b.1) % 8 = 0 := by decide

/-- For odd difference, any square product has an AP term divisible by 8. -/
theorem mod16_necessary {n d q : ℕ} (hd : d % 2 = 1)
    (h : n*(n+d)*(n+2*d)*(n+3*d) = q^2) :
    ∃ i < 4, 8 ∣ n+i*d := by
  let a : Fin 16 := ⟨n%16, Nat.mod_lt _ (by decide)⟩
  let b : Fin 16 := ⟨d%16, Nat.mod_lt _ (by decide)⟩
  let c : Fin 16 := ⟨q%16, Nat.mod_lt _ (by decide)⟩
  have hb : b.1 % 2 = 1 := by dsimp [b]; omega
  have hp : (a.1*(a.1+b.1)*(a.1+2*b.1)*(a.1+3*b.1)) % 16 = c.1^2 % 16 := by
    dsimp [a,b,c]
    simpa only [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using congrArg (fun x : ℕ => x%16) h
  have hout := check_mod16 a b c hb hp
  dsimp [a,b,c] at hout
  rcases hout with h0|h1|h2|h3
  · refine ⟨0, by decide, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] using h0
  · refine ⟨1, by decide, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] using h1
  · refine ⟨2, by decide, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] using h2
  · refine ⟨3, by decide, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] using h3


/-- Squares in the length-four product descend through a common positive scale. -/
theorem square_product_descends_by_scale {g n d q : ℕ} (hg : 0 < g)
    (h : (g*n)*(g*n+g*d)*(g*n+2*(g*d))*(g*n+3*(g*d)) = q^2) :
    ∃ r : ℕ, q = g^2*r ∧ n*(n+d)*(n+2*d)*(n+3*d)=r^2 := by
  have heq : (g^2)^2 * (n*(n+d)*(n+2*d)*(n+3*d)) = q^2 := by
    calc
      _ = (g*n)*(g*n+g*d)*(g*n+2*(g*d))*(g*n+3*(g*d)) := by ring
      _ = q^2 := h
  have hdvd : g^2 ∣ q := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [← heq]
    exact dvd_mul_right _ _
  obtain ⟨r, rfl⟩ := hdvd
  refine ⟨r, rfl, ?_⟩
  have hg4 : (g^2)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.ne_of_gt hg))
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg4)
  calc
    (g^2)^2 * (n*(n+d)*(n+2*d)*(n+3*d)) = (g^2*r)^2 := heq
    _ = (g^2)^2*r^2 := by ring

/-- The small-difference theorem applies after dividing by the gcd, so it also
covers arbitrary common scalings of all progressions with reduced difference ≤ 20. -/
theorem ap4_not_square_of_reduced_difference_le_twenty (n d q : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hsmall : d / n.gcd d ≤ 20) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2 := by
  let g := n.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hn0 : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg
  have hd0 : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hn_eq : g*(n/g)=n := Nat.mul_div_cancel' hgn
  have hd_eq : g*(d/g)=d := Nat.mul_div_cancel' hgd
  intro h
  have hs : (g*(n/g))*(g*(n/g)+g*(d/g))*(g*(n/g)+2*(g*(d/g)))*
      (g*(n/g)+3*(g*(d/g))) = q^2 := by simpa only [hn_eq,hd_eq] using h
  obtain ⟨r, _, hr⟩ := square_product_descends_by_scale hg hs
  exact ap4_not_square_of_difference_le_twenty (n/g) (d/g) r hn0 hd0 hsmall hr

/-- All even exponents are excluded under the reduced-difference condition. -/
theorem ap4_not_even_power_of_reduced_difference_le_twenty (n d q l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hsmall : d / n.gcd d ≤ 20) (hl : 2 ∣ l) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    ap4_not_square_of_reduced_difference_le_twenty n d (q^r) hn hd hsmall


/-- Bridge the actual specification and the standard formula for primitive APs. -/
theorem erdos672_four_iff_formula (l : ℕ) :
    Erdos672.Erdos672With 4 l ↔
      ∀ (n d q : ℕ), 0 < n → 0 < d → n.gcd d = 1 →
        n*(n+d)*(n+2*d)*(n+3*d) ≠ q^l := by
  constructor
  · intro h n d q hn hd hcop
    let f : ℕ → ℕ := fun i => n+i*d
    have hi : Function.Injective f := by
      intro x y hxy
      apply Nat.mul_right_cancel hd
      exact Nat.add_left_cancel hxy
    let s := (Finset.range 4).image f
    have hs : s.card = 4 := by
      simp [s, Finset.card_image_of_injective _ hi]
    have hap : Set.IsAPOfLengthWith (s : Set ℕ) 4 n d := by
      constructor
      · simpa using congrArg (fun z : ℕ => (z : ℕ∞)) hs
      · ext x
        simp [s, f]
    have hp := h s hs n hn d hd hcop hap q
    rw [show (∏ i ∈ s, i) = ∏ i ∈ Finset.range 4, (n+i*d) by
      dsimp [s, f]; exact Finset.prod_image hi.injOn] at hp
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.prod_empty,
      zero_mul, one_mul, add_zero] using hp
  · intro h s hs n hn d hd hcop hap q
    have heq : s = (Finset.range 4).image (fun i : ℕ => n+i*d) := by
      ext x
      have hx := Set.ext_iff.mp hap.eq x
      simpa using hx
    have hi : Function.Injective (fun i : ℕ => n+i*d) := by
      intro x y hxy
      apply Nat.mul_right_cancel hd
      exact Nat.add_left_cancel hxy
    rw [heq, Finset.prod_image hi.injOn]
    simpa only [Finset.prod_range_succ, Finset.prod_range_zero, Finset.prod_empty,
      zero_mul, one_mul, add_zero] using h n d q hn hd hcop

/-- Primitive-case Euler already implies the version without any gcd assumption. -/
theorem erdos672_four_two_gives_all_squares (h : Erdos672.Erdos672With 4 2)
    (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2 := by
  have hf := (erdos672_four_iff_formula 2).mp h
  let g := n.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hn0 : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg
  have hd0 : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hn_eq : g*(n/g)=n := Nat.mul_div_cancel' hgn
  have hd_eq : g*(d/g)=d := Nat.mul_div_cancel' hgd
  have hcop : (n/g).gcd (d/g) = 1 := by
    rw [Nat.gcd_div hgn hgd]
    exact Nat.div_self hg
  intro hp
  have hs : (g*(n/g))*(g*(n/g)+g*(d/g))*(g*(n/g)+2*(g*(d/g)))*
      (g*(n/g)+3*(g*(d/g))) = q^2 := by simpa only [hn_eq,hd_eq] using hp
  obtain ⟨r, _, hr⟩ := square_product_descends_by_scale hg hs
  exact hf (n/g) (d/g) r hn0 hd0 hcop hr

/-- The genuine (4,2) specification is equivalent to Fermat's four-squares-in-AP theorem. -/
theorem erdos672_four_two_iff_four_squares :
    Erdos672.Erdos672With 4 2 ↔
      ∀ a b c e : ℕ, a^2+c^2=2*b^2 → b^2+e^2=2*c^2 → a^2=b^2 := by
  constructor
  · intro h
    exact euler_iff_four_squares.mp (erdos672_four_two_gives_all_squares h)
  · intro h4
    have hEuler := euler_iff_four_squares.mpr h4
    apply (erdos672_four_iff_formula 2).mpr
    intro n d q hn hd hcop
    exact hEuler n d q hn hd

/-- Fermat's four-squares theorem would imply every even-exponent case of length four. -/
theorem erdos672_four_even_of_four_squares
    (h4 : ∀ a b c e : ℕ, a^2+c^2=2*b^2 → b^2+e^2=2*c^2 → a^2=b^2)
    (l : ℕ) (hl : 2 ∣ l) : Erdos672.Erdos672With 4 l := by
  obtain ⟨r, rfl⟩ := hl
  have htwo := erdos672_four_two_iff_four_squares.mpr h4
  intro s hs n hn d hd hcop hap q
  have hh := htwo s hs n hn d hd hcop hap (q^r)
  simpa only [← pow_mul, Nat.mul_comm] using hh


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma check_mod9 : ∀ a b q : Fin 9,
    a.1 % 3 ≠ 0 → b.1 % 3 ≠ 0 →
    (a.1*(a.1+b.1)*(a.1+2*b.1)*(a.1+3*b.1)) % 9 = q.1^2 % 9 →
    a.1 % 9 = 0 ∨ (a.1+b.1) % 9 = 0 ∨
      (a.1+2*b.1) % 9 = 0 ∨ (a.1+3*b.1) % 9 = 0 := by decide

/-- If `3 ∤ n,d`, a square product forces one of the four terms to be divisible by 9. -/
theorem mod9_necessary {n d q : ℕ} (hn : n % 3 ≠ 0) (hd : d % 3 ≠ 0)
    (h : n*(n+d)*(n+2*d)*(n+3*d) = q^2) :
    ∃ i < 4, 9 ∣ n+i*d := by
  let a : Fin 9 := ⟨n%9, Nat.mod_lt _ (by decide)⟩
  let b : Fin 9 := ⟨d%9, Nat.mod_lt _ (by decide)⟩
  let c : Fin 9 := ⟨q%9, Nat.mod_lt _ (by decide)⟩
  have ha : a.1 % 3 ≠ 0 := by dsimp [a]; omega
  have hb : b.1 % 3 ≠ 0 := by dsimp [b]; omega
  have hp : (a.1*(a.1+b.1)*(a.1+2*b.1)*(a.1+3*b.1)) % 9 = c.1^2 % 9 := by
    dsimp [a,b,c]
    simpa only [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using congrArg (fun x : ℕ => x%9) h
  have hout := check_mod9 a b c ha hb hp
  dsimp [a,b,c] at hout
  rcases hout with h0|h1|h2|h3
  · refine ⟨0, by decide, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    simpa using h0
  · refine ⟨1, by decide, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.add_mod, Nat.mod_mod] using h1
  · refine ⟨2, by decide, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h2
  · refine ⟨3, by decide, ?_⟩
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h3


/-- Any square product gives a point of `y²=x(x+1)(x+4)` with x strictly greater than 2. -/
theorem square_product_gives_elliptic_point {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d)
    (h : n*(n+d)*(n+2*d)*(n+3*d)=q^2) :
    ∃ x y : ℚ, 2 < x ∧ y^2 = x*(x+1)*(x+4) := by
  have hN : (0 : ℚ) < n := by exact_mod_cast hn
  have hD : (0 : ℚ) < d := by exact_mod_cast hd
  have hNZ : (n : ℚ) ≠ 0 := ne_of_gt hN
  have hQ : (n : ℚ)*((n : ℚ)+d)*((n : ℚ)+2*d)*((n : ℚ)+3*d) = (q : ℚ)^2 := by
    exact_mod_cast h
  refine ⟨2+6*d/n, 6*q/(n:ℚ)^2, ?_, ?_⟩
  · have hp : (0 : ℚ) < 6*d/n := by positivity
    linarith
  · field_simp
    linear_combination -36*hQ

/-- If the only rational points on the Euler curve have x-coordinate at most 2,
then the full (no-gcd) square-product theorem follows. -/
theorem square_product_theorem_of_elliptic_bound
    (hcurve : ∀ x y : ℚ, y^2 = x*(x+1)*(x+4) → x ≤ 2)
    (n d q : ℕ) (hn : 0 < n) (hd : 0 < d) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2 := by
  intro h
  obtain ⟨x,y,hx,hy⟩ := square_product_gives_elliptic_point hn hd h
  exact (not_lt_of_ge (hcurve x y hy)) hx


/-- The no-gcd square-product theorem is exactly the exclusion of points with x > 2. -/
theorem euler_iff_elliptic_bound :
    (∀ (n d q : ℕ), 0<n → 0<d → n*(n+d)*(n+2*d)*(n+3*d) ≠ q^2) ↔
      (∀ x y : ℚ, y^2 = x*(x+1)*(x+4) → x ≤ 2) := by
  constructor
  · intro hEuler x y hy
    by_contra hx
    have hx' : 2 < x := by linarith
    let r : ℚ := (x-2)/6
    have hr : 0 < r := by dsimp [r]; positivity
    have hnum : 0 < r.num := Rat.num_pos.mpr hr
    let n : ℕ := r.den
    let d : ℕ := r.num.natAbs
    have hn : 0 < n := r.den_pos
    have hd : 0 < d := Int.natAbs_pos.mpr (ne_of_gt hnum)
    have hN : (n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hdQ : (d : ℚ) = (r.num : ℚ) := by
      have hi : (d : ℤ) = r.num := Int.natAbs_of_nonneg (le_of_lt hnum)
      exact_mod_cast hi
    have hratio : (d : ℚ)/n=r := by
      rw [hdQ]
      exact Rat.num_div_den r
    have hxform : x = 2 + 6*d/n := by
      rw [show 6*(d : ℚ)/n=6*((d : ℚ)/n) by ring, hratio]
      dsimp [r]
      ring
    have hprod : (n*(n+d)*(n+2*d)*(n+3*d) : ℕ) = ((y*(n : ℚ)^2/6)^2 : ℚ) := by
      rw [hxform] at hy
      push_cast
      field_simp at hy ⊢
      linear_combination -hy
    have hs : IsSquare ((n*(n+d)*(n+2*d)*(n+3*d) : ℕ) : ℚ) := by
      refine ⟨y*(n : ℚ)^2/6, ?_⟩
      simpa only [pow_two] using hprod
    obtain ⟨q,hq⟩ := (Rat.isSquare_natCast_iff.mp hs).exists_sq
    exact hEuler n d q hn hd hq
  · intro hcurve
    exact square_product_theorem_of_elliptic_bound hcurve


/-- Explicit 2-isogeny from `y²=x(x+1)(x+4)` to `Y²=X(X-1)(X-9)`.
Its X-coordinate is the square `(y/x)²`. -/
theorem two_isogeny (x y : ℚ) (hx : x ≠ 0) (hy : y^2 = x*(x+1)*(x+4)) :
    (y*(1-4/x^2))^2 = (x+5+4/x)*(x+5+4/x-1)*(x+5+4/x-9) ∧
      x+5+4/x = (y/x)^2 := by
  constructor
  · field_simp
    linear_combination (x^2-4)^2*hy
  · field_simp
    linear_combination -hy


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private lemma three_twist_mod9_check : ∀ a b c : Fin 9,
    (c.1^2 + 10*a.1^2*b.1^2) % 9 = (3*a.1^4 + 3*b.1^4) % 9 →
    a.1 % 3 = 0 ∧ b.1 % 3 = 0 := by decide

/-- The squareclass 3 is locally obstructed on the 2-isogenous descent curve.
If `z²+10u²v²=3u⁴+3v⁴`, then `3` divides both `u` and `v`. -/
theorem three_twist_forces_common_divisor {u v z : ℕ}
    (h : z^2 + 10*u^2*v^2 = 3*u^4 + 3*v^4) : 3 ∣ u ∧ 3 ∣ v := by
  let a : Fin 9 := ⟨u%9, Nat.mod_lt _ (by decide)⟩
  let b : Fin 9 := ⟨v%9, Nat.mod_lt _ (by decide)⟩
  let c : Fin 9 := ⟨z%9, Nat.mod_lt _ (by decide)⟩
  have hp : (c.1^2 + 10*a.1^2*b.1^2) % 9 = (3*a.1^4 + 3*b.1^4) % 9 := by
    dsimp [a,b,c]
    simpa only [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using
      congrArg (fun x : ℕ => x%9) h
  have hout := three_twist_mod9_check a b c hp
  dsimp [a,b,c] at hout
  constructor <;> apply Nat.dvd_of_mod_eq_zero
  · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using hout.1
  · simpa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using hout.2

/-- There are no primitive solutions to the 3-twist quartic. -/
theorem three_twist_no_primitive_solution {u v z : ℕ} (hc : u.Coprime v) :
    z^2 + 10*u^2*v^2 ≠ 3*u^4+3*v^4 := by
  intro h
  obtain ⟨hu,hv⟩ := three_twist_forces_common_divisor h
  have h3 : 3 ∣ 1 := by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hu hv
  norm_num at h3


theorem three_twist_no_primitive_solution_int {u v z : ℤ} (hc : u.gcd v = 1) :
    z^2 + 10*u^2*v^2 ≠ 3*u^4+3*v^4 := by
  intro h
  have h4 (x : ℤ) : |x|^4 = x^4 := by
    calc
      |x|^4 = (|x|^2)^2 := by ring
      _ = (x^2)^2 := by rw [sq_abs]
      _ = x^4 := by ring
  have hnat : z.natAbs^2 + 10*u.natAbs^2*v.natAbs^2 =
      3*u.natAbs^4+3*v.natAbs^4 := by
    apply Int.ofNat_inj.mp
    simpa [Int.natCast_natAbs, h4] using h
  have hcop : u.natAbs.Coprime v.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_eq_natAbs]
    exact hc
  exact three_twist_no_primitive_solution hcop hnat


/-- On the 2-isogenous curve `y²=x(x-1)(x-9)`, no nonzero `x` can be three times a square. -/
theorem isogenous_curve_no_three_squareclass (t y : ℚ) (ht : t ≠ 0) :
    y^2 ≠ (3*t^2)*(3*t^2-1)*(3*t^2-9) := by
  intro h
  let u : ℤ := t.num
  let v : ℤ := t.den
  let U : ℚ := u
  let V : ℚ := v
  have htdef : U/V=t := by dsimp [U,V,u,v]; exact Rat.num_div_den t
  have hu : u ≠ 0 := by dsimp [u]; exact Rat.num_ne_zero.mpr ht
  have hU : U ≠ 0 := by dsimp [U]; exact_mod_cast hu
  have hv : v ≠ 0 := by dsimp [v]; exact_mod_cast t.den_ne_zero
  have hV : V ≠ 0 := by dsimp [V]; exact_mod_cast hv
  have hpoly : y^2*V^6 = (3*U^2)*(3*U^2-V^2)*(3*U^2-9*V^2) := by
    rw [← htdef] at h
    field_simp at h
    linear_combination h
  have hsq : (y*V^3/(3*U))^2 = 3*U^4-10*U^2*V^2+3*V^4 := by
    field_simp
    linear_combination hpoly
  let w : ℤ := 3*u^4-10*u^2*v^2+3*v^4
  have his : IsSquare (w : ℚ) := by
    refine ⟨y*V^3/(3*U), ?_⟩
    rw [← pow_two, hsq]
    dsimp [w,U,V]
    push_cast
    ring
  obtain ⟨z,hz⟩ := (Rat.isSquare_intCast_iff.mp his).exists_sq
  have hc : u.gcd v = 1 := by
    dsimp [u,v]
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact t.reduced.gcd_eq_one
  apply three_twist_no_primitive_solution_int hc (z := z)
  dsimp [w] at hz
  linarith


/-- The gap bound also descends through an arbitrary common scale. -/
theorem ap4_not_even_power_of_scaled_gap (n d q l : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hbound : d^2 ≤ n*n.gcd d) (hl : 2 ∣ l) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  let g := n.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hn0 : 0 < n/g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg
  have hd0 : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hn_eq : g*(n/g)=n := Nat.mul_div_cancel' hgn
  have hd_eq : g*(d/g)=d := Nat.mul_div_cancel' hgd
  have hprod : g^2*(d/g)^2 ≤ g^2*(n/g) := by
    calc
      g^2*(d/g)^2 = (g*(d/g))^2 := by ring
      _ = d^2 := by rw [hd_eq]
      _ ≤ n*g := hbound
      _ = (g*(n/g))*g := by rw [hn_eq]
      _ = g^2*(n/g) := by ring
  have hsmall : (d/g)^2 ≤ n/g := Nat.le_of_mul_le_mul_left hprod (by positivity)
  intro h
  have hs : (g*(n/g))*(g*(n/g)+g*(d/g))*(g*(n/g)+2*(g*(d/g)))*
      (g*(n/g)+3*(g*(d/g))) = (q^r)^2 := by
    simpa only [hn_eq, hd_eq, ← pow_mul, Nat.mul_comm] using h
  obtain ⟨t, _, ht⟩ := square_product_descends_by_scale hg hs
  exact ap4_not_square_of_sq_le_first (n/g) (d/g) t hn0 hd0 hsmall ht

/-- For odd difference, if no AP term is divisible by 8, every even power is excluded. -/
theorem ap4_not_even_power_of_odd_no_eight (n d q l : ℕ) (hd : d % 2 = 1)
    (h8 : ∀ i < 4, ¬8 ∣ n+i*d) (hl : 2 ∣ l) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  intro h
  have hs : n*(n+d)*(n+2*d)*(n+3*d) = (q^r)^2 := by
    simpa only [← pow_mul, Nat.mul_comm] using h
  obtain ⟨i,hi,hdiv⟩ := mod16_necessary hd hs
  exact h8 i hi hdiv

/-- If `3 ∤ n,d` and no term is divisible by 9, every even exponent is excluded. -/
theorem ap4_not_even_power_of_no_nine (n d q l : ℕ)
    (hn : n % 3 ≠ 0) (hd : d % 3 ≠ 0)
    (h9 : ∀ i < 4, ¬9 ∣ n+i*d) (hl : 2 ∣ l) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  intro h
  have hs : n*(n+d)*(n+2*d)*(n+3*d) = (q^r)^2 := by
    simpa only [← pow_mul, Nat.mul_comm] using h
  obtain ⟨i,hi,hdiv⟩ := mod9_necessary hn hd hs
  exact h9 i hi hdiv

/-- The exact (4,2) specification is equivalent to the rational-point bound. -/
theorem erdos672_four_two_iff_elliptic_bound :
    Erdos672.Erdos672With 4 2 ↔
      ∀ x y : ℚ, y^2=x*(x+1)*(x+4) → x ≤ 2 := by
  rw [← euler_iff_elliptic_bound]
  constructor
  · exact erdos672_four_two_gives_all_squares
  · intro h
    apply (erdos672_four_iff_formula 2).mpr
    intro n d q hn hd _
    exact h n d q hn hd


/-- Affine rational points on the reduced Euler curve over `𝔽₅`.
Adding the point at infinity gives eight points. -/
theorem euler_curve_card_mod_five :
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 =>
      (p.2.1^2) % 5 = (p.1.1*(p.1.1+1)*(p.1.1+4)) % 5)).card = 7 := by decide

/-- Affine rational points on the reduced Euler curve over `𝔽₇`.
Adding the point at infinity gives eight points. -/
theorem euler_curve_card_mod_seven :
    (Finset.univ.filter (fun p : Fin 7 × Fin 7 =>
      (p.2.1^2) % 7 = (p.1.1*(p.1.1+1)*(p.1.1+4)) % 7)).card = 7 := by decide

/-- These are the seven affine rational points expected from the torsion computation. -/
theorem euler_curve_known_points :
    ∀ p ∈ ({(0,0), (-1,0), (-4,0), (-2,2), (-2,-2), (2,6), (2,-6)} : Finset (ℚ × ℚ)),
      p.2^2 = p.1*(p.1+1)*(p.1+4) := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num


/-- Every nonzero square X-coordinate point on the isogenous curve has an explicit
rational preimage under the 2-isogeny. -/
theorem two_isogeny_square_preimage (t y : ℚ) (ht : t ≠ 0)
    (hy : y^2 = t^2*(t^2-1)*(t^2-9)) :
    ∃ x z : ℚ, x ≠ 0 ∧ z^2=x*(x+1)*(x+4) ∧
      x+5+4/x=t^2 ∧ z*(1-4/x^2)=y := by
  let s := y/t
  have hs : s^2 = (t^2-1)*(t^2-9) := by
    dsimp [s]
    field_simp
    linear_combination hy
  let x := (t^2-5+s)/2
  have hxpoly : x^2-(t^2-5)*x+4=0 := by
    dsimp [x]
    nlinarith [hs]
  have hx : x ≠ 0 := by
    intro h
    rw [h] at hxpoly
    norm_num at hxpoly
  have hxs : 2*x=t^2-5+s := by dsimp [x]; ring
  have hsym : s*t=y := by dsimp [s]; field_simp
  refine ⟨x,t*x,hx,?_,?_,?_⟩
  · nlinarith [hxpoly]
  · field_simp
    nlinarith [hxpoly]
  · have hfact : x^2-4 = s*x := by
      linear_combination x*hxs - hxpoly
    have hty : t*(x^2-4) = x*y := by
      calc
        t*(x^2-4) = t*(s*x) := by rw [hfact]
        _ = x*(s*t) := by ring
        _ = x*y := by rw [hsym]
    field_simp
    exact hty


/-- Conditional isogeny surjectivity: once the standard squareclass bound `{1,3}`
has been established, the formalized local obstruction removes class 3. -/
theorem two_isogeny_preimage_of_squareclass (X Y : ℚ) (hX : X ≠ 0)
    (hcurve : Y^2=X*(X-1)*(X-9))
    (hclass : ∃ t : ℚ, X=t^2 ∨ X=3*t^2) :
    ∃ x z : ℚ, x ≠ 0 ∧ z^2=x*(x+1)*(x+4) ∧
      x+5+4/x=X ∧ z*(1-4/x^2)=Y := by
  obtain ⟨t, ht | ht⟩ := hclass
  · have ht0 : t ≠ 0 := by
      intro h
      subst t
      simp at ht
      exact hX ht
    have hcurve' : Y^2=t^2*(t^2-1)*(t^2-9) := by simpa [ht] using hcurve
    obtain ⟨x,z,h0,h1,h2,h3⟩ := two_isogeny_square_preimage t Y ht0 hcurve'
    exact ⟨x,z,h0,h1,by simpa [ht] using h2,h3⟩
  · have ht0 : t ≠ 0 := by
      intro h
      subst t
      simp at ht
      exact hX ht
    have hcurve' : Y^2=(3*t^2)*(3*t^2-1)*(3*t^2-9) := by simpa [ht] using hcurve
    exact (isogenous_curve_no_three_squareclass t Y ht0 hcurve').elim

private lemma mod3_squares : ∀ a d : Fin 3,
    (4*a.1^2+d.1^2)%3=0 → a.1=0 ∧ d.1=0 := by decide

/-- The concordant forms in the four-squares descent are coprime. -/
theorem coprime_concordant_forms (a d : ℕ) (hc : a.Coprime d) (hd : d % 2 = 1) :
    (4*a^2+d^2).Coprime (16*a^2+d^2) := by
  let A := 4*a^2+d^2
  let B := 16*a^2+d^2
  let g := A.gcd B
  have hgA : g ∣ A := Nat.gcd_dvd_left A B
  have hgB : g ∣ B := Nat.gcd_dvd_right A B
  have haA : a.Coprime A := by
    dsimp [A]
    have heq : 4*a^2+d^2 = (4*a)*a+d^2 := by ring
    rw [heq, Nat.coprime_mul_right_add_right]
    exact hc.pow_right 2
  have hga : g.Coprime a := (haA.of_dvd_right hgA).symm
  have hdiff : g ∣ 12*a^2 := by
    have hsub := Nat.dvd_sub hgB hgA
    have heq : B-A=12*a^2 := by dsimp [A,B]; omega
    simpa [heq] using hsub
  have hg12 : g ∣ 12 := (hga.pow_right 2).dvd_of_dvd_mul_right hdiff
  have hAodd : A%2=1 := by
    dsimp [A]
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hd]
  have hgodd : g%2=1 := by
    rcases Nat.mod_two_eq_zero_or_one g with hh|hh
    · have hd2 : 2∣g := Nat.dvd_of_mod_eq_zero hh
      have hmod : A%2=0 := Nat.mod_eq_zero_of_dvd (dvd_trans hd2 hgA)
      omega
    · exact hh
  have hA3 : ¬3∣A := by
    intro h3
    have ha3 : a%3=0 ∧ d%3=0 := by
      have heq : ((4*(a%3)^2+(d%3)^2)%3)=0 := by
        have hmod : A%3=0 := Nat.mod_eq_zero_of_dvd h3
        dsimp [A] at hmod
        simpa only [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using hmod
      have ht := mod3_squares ⟨a%3, Nat.mod_lt _ (by decide)⟩
        ⟨d%3, Nat.mod_lt _ (by decide)⟩ heq
      exact ht
    have hd3 : 3∣a.gcd d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha3.1) (Nat.dvd_of_mod_eq_zero ha3.2)
    rw [hc.gcd_eq_one] at hd3
    norm_num at hd3
  have hg3 : ¬3∣g := fun hh => hA3 (dvd_trans hh hgA)
  have hdpos : 0 < d := by omega
  have hApos : 0 < A := by dsimp [A]; positivity
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left B hApos
  have hgle : g ≤ 12 := Nat.le_of_dvd (by decide) hg12
  dsimp [Nat.Coprime]
  change g=1
  interval_cases g <;> norm_num at *


/-- Equality of two reduced fractions whose numerators/denominators are squares. -/
theorem coprime_squares_cross_cancel {X Y b c : ℕ}
    (hXY : X.Coprime Y) (hbc : b.Coprime c) (heq : b^2*X=c^2*Y) :
    X=c^2 ∧ Y=b^2 := by
  have hbc2 : (b^2).Coprime (c^2) := (hbc.pow_left 2).pow_right 2
  have hXc : X ∣ c^2 := by
    apply hXY.dvd_of_dvd_mul_right
    rw [←heq]
    exact dvd_mul_left X (b^2)
  have hcX : c^2 ∣ X := by
    apply hbc2.symm.dvd_of_dvd_mul_left
    rw [heq]
    exact dvd_mul_right (c^2) Y
  have hYb : Y ∣ b^2 := by
    apply hXY.symm.dvd_of_dvd_mul_right
    rw [heq]
    exact dvd_mul_left Y (c^2)
  have hbY : b^2 ∣ Y := by
    apply hbc2.dvd_of_dvd_mul_left
    rw [←heq]
    exact dvd_mul_right (b^2) X
  exact ⟨Nat.dvd_antisymm hXc hcX, Nat.dvd_antisymm hYb hbY⟩

/-- The algebraic cross-factorization stage of the descent produces a new pair
of concordant square forms. -/
theorem concordant_forms_of_cross_factor (a b c d : ℕ)
    (had : a.Coprime d) (hbc : b.Coprime c) (hd : d%2=1)
    (h : b^2*(4*a^2+d^2)=c^2*(16*a^2+d^2)) :
    4*a^2+d^2=c^2 ∧ 16*a^2+d^2=b^2 :=
  coprime_squares_cross_cancel (coprime_concordant_forms a d had hd) hbc h


private lemma odd_leg_forces_even_a_mod8 : ∀ a d c : Fin 8,
    d.1%2=1 → (4*a.1^2+d.1^2)%8=c.1^2%8 → a.1%2=0 := by decide

/-- In the descent the new first parameter is even. -/
theorem concordant_first_parameter_even {a d c : ℕ} (hd : d%2=1)
    (h : 4*a^2+d^2=c^2) : 2∣a := by
  let a' : Fin 8 := ⟨a%8, Nat.mod_lt _ (by decide)⟩
  let d' : Fin 8 := ⟨d%8, Nat.mod_lt _ (by decide)⟩
  let c' : Fin 8 := ⟨c%8, Nat.mod_lt _ (by decide)⟩
  have hd' : d'.1%2=1 := by dsimp [d']; omega
  have heq : (4*a'.1^2+d'.1^2)%8=c'.1^2%8 := by
    dsimp [a',d',c']
    simpa only [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, Nat.mod_mod] using
      congrArg (fun x : ℕ => x%8) h
  have hm := odd_leg_forces_even_a_mod8 a' d' c' hd' heq
  dsimp [a'] at hm
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.mod_mod_of_dvd _ (by decide : 2∣8)] using hm

/-- Once the cross-factorization parameters are obtained, they form a strictly
smaller admissible pair. This discharges the algebraic end of the descent. -/
theorem concordant_descent_of_cross_factor (a b c d A D : ℕ)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hdpos : 0<d) (hD : 0<D)
    (had : a.Coprime d) (hbc : b.Coprime c) (hd : d%2=1)
    (hcross : b^2*(4*a^2+d^2)=c^2*(16*a^2+d^2))
    (hA : A=2*a*b*c*d) :
    2∣a ∧ 4*a^2+d^2=c^2 ∧ 16*a^2+d^2=b^2 ∧ a*d<A*D := by
  obtain ⟨h1,h2⟩ := concordant_forms_of_cross_factor a b c d had hbc hd hcross
  refine ⟨concordant_first_parameter_even hd h1,h1,h2,?_⟩
  have hprod : 0 < a*d := by positivity
  have hfactor : 1 ≤ b*c*D := by
    have hh : 0 < b*c*D := by positivity
    omega
  have hle : a*d ≤ (a*d)*(b*c*D) := by nlinarith [hfactor]
  have hlt : a*d < 2*(a*d)*(b*c*D) := by nlinarith [hle]
  have heq : 2*(a*d)*(b*c*D) = A*D := by rw [hA]; ring
  omega


#print axioms concordant_descent_of_cross_factor
#print axioms two_isogeny_preimage_of_squareclass
#print axioms erdos672_four_two_iff_elliptic_bound
#print axioms ap4_not_even_power_of_scaled_gap
#print axioms euler_curve_card_mod_five
#print axioms euler_curve_card_mod_seven
#print axioms erdos672_four_two_iff_four_squares
#print axioms euler_iff_elliptic_bound
#print axioms isogenous_curve_no_three_squareclass
#print axioms ap4_not_square_of_reduced_difference_le_twenty
#print axioms euler_iff_four_squares
#print axioms ap4_not_square_of_difference_le_twenty
#print axioms mod16_necessary
#print axioms square_product_forces_large_difference
#print axioms ap4_not_even_power_of_gap_bound
#print axioms erdos672_four_four
#print axioms erdos672_four_multiples_four

end EulerFourPartial
