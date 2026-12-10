import Submission.Proof.Work8.Base

/-! # Heights and local alignment of lines through lattice points

The common denominator can be taken to be the **reduced slope denominator** `l.2.den`.
`longLine_rep` is the square-box existence theorem. For a canonical center in a rectangle,
use `longLine_num_mul_le` and `longLine_center_den_mul_le` for its numerator and denominator.
The local CRT lemmas in `OnLine` need only one point, not the box or the length assumption.
-/

namespace Sec8

variable {y : ℕ → ℤ} {l : Line} {a d : ℕ}

/-- Reduction of any integral fraction only divides its denominator. Applied to either
equation from `longLine_rep`, this relates the reduced fraction to the returned `v`. -/
theorem den_dvd_of_rep {c : ℚ} {n : ℤ} {v : ℕ} (h : c = (n : ℚ) / v) :
    c.den ∣ v := by
  apply Int.natCast_dvd_natCast.mp
  simpa only [h, Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd n (v : ℤ)

private theorem OnLine.scaled_intercept (hd : OnLine y l d) :
    l.1 * l.2.den = (((l.2.den : ℤ) * y d - l.2.num * d : ℤ) : ℚ) := by
  push_cast
  rw [hd, mul_add, ← mul_assoc, Rat.den_mul_eq_num]
  ring

private theorem OnLine.scaled_eq (ha : OnLine y l a) (hd : OnLine y l d) :
    (l.2.den : ℤ) * y a - l.2.num * a = (l.2.den : ℤ) * y d - l.2.num * d := by
  exact_mod_cast ha.scaled_intercept.symm.trans hd.scaled_intercept

/-- One lattice point gives an integer model with the canonical slope numerator and
denominator. Its intercept numerator `u` works at *every* point of the line. -/
theorem OnLine.integer_model (ha : OnLine y l a) :
    ∃ u : ℤ, l.1 = (u : ℚ) / l.2.den ∧
      ∀ ⦃d : ℕ⦄, OnLine y l d → (l.2.den : ℤ) * y d = u + l.2.num * d := by
  refine ⟨(l.2.den : ℤ) * y a - l.2.num * a, ?_, fun {_} hd => ?_⟩
  · exact (eq_div_iff (Nat.cast_ne_zero.mpr l.2.den_nz)).mpr ha.scaled_intercept
  · exact sub_eq_iff_eq_add.mp (hd.scaled_eq ha)

/-- The reduced intercept denominator divides the reduced slope denominator as soon as
there is one integer point. -/
theorem OnLine.intercept_den_dvd (hd : OnLine y l d) : l.1.den ∣ l.2.den := by
  obtain ⟨_, hu, _⟩ := hd.integer_model
  exact den_dvd_of_rep hu

/-- All abscissae of integer points lie in the same residue class modulo the reduced
slope denominator, also for negative or zero slope. -/
theorem OnLine.abscissa_modEq (ha : OnLine y l a) (hd : OnLine y l d) :
    a ≡ d [MOD l.2.den] := by
  apply Nat.modEq_iff_dvd.mpr
  apply l.2.isCoprime_num_den.symm.dvd_of_dvd_mul_left
  refine ⟨y d - y a, ?_⟩
  linarith only [ha.scaled_eq hd]

/-- The horizontal span is at least `slope.den` times the number of gaps. Only integrality
and membership on the line are used: there are no coordinate bounds. -/
theorem longLine_span (D : Finset ℕ) (hD : D.Nonempty) (hon : ∀ d ∈ D, OnLine y l d) :
    l.2.den * (D.card - 1) ≤ D.max' hD - D.min' hD := by
  let a := D.min' hD
  let z := D.max' hD
  let v := l.2.den
  have lo : ∀ d ∈ D, a ≤ d := fun d hd => D.min'_le d hd
  have hi : ∀ d ∈ D, d ≤ z := fun d hd => D.le_max' d hd
  have hvd (d : ℕ) (hd : d ∈ D) : v ∣ d - a :=
    ((hon a (D.min'_mem hD)).abscissa_modEq (hon d hd)).dvd'
  -- Count the distinct offsets (d - a) / v in [0, (z - a) / v].
  have hcard : D.card ≤ (Finset.range ((z - a) / v + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun d => (d - a) / v)
    · intro d hd
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.sub_le_sub_right (hi d hd) a)))
    · intro i hi' j hj' hij
      have heq := congrArg (fun n => n * v) hij
      change (i - a) / v * v = (j - a) / v * v at heq
      rw [Nat.div_mul_cancel (hvd i hi'), Nat.div_mul_cancel (hvd j hj')] at heq
      have hai := lo i hi'
      have haj := lo j hj'
      omega
  rw [Finset.card_range] at hcard
  change v * (D.card - 1) ≤ z - a
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le l.2.den_pos).mp (Nat.sub_le_iff_le_add.mpr hcard)

/-- Size of the common denominator. No bound on `y` or lower bound on the cardinality. -/
theorem longLine_den_mul_le (D : Finset ℕ) {X : ℕ} (hx : ∀ d ∈ D, d ≤ X)
    (hon : ∀ d ∈ D, OnLine y l d) : l.2.den * (D.card - 1) ≤ X := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  · exact (longLine_span D hD hon).trans ((Nat.sub_le _ _).trans (hx _ (D.max'_mem hD)))

/-- Denominator height for the canonical reduced center (no ordinate bounds needed). -/
theorem longLine_center_den_mul_le (D : Finset ℕ) {X : ℕ} (hx : ∀ d ∈ D, d ≤ X)
    (hon : ∀ d ∈ D, OnLine y l d) : l.1.den * (D.card - 1) ≤ X := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
  · simp
  · exact (Nat.mul_le_mul_right _ (Nat.le_of_dvd l.2.den_pos (hon d hd).intercept_den_dvd)).trans
      (longLine_den_mul_le D hx hon)

private theorem abs_mul_den (q : ℚ) : |q| * q.den = (q.num.natAbs : ℚ) := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← q.mul_den_eq_num, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg q.den : 0 ≤ (q.den : ℚ))]

/-- Sharp box bound for the *canonical reduced intercept numerator*. The factor `card - 1`
comes from spacing, not from rounding a real-valued bound on the intercept. -/
theorem longLine_num_mul_le (D : Finset ℕ) {X Y : ℕ} (hx : ∀ d ∈ D, d ≤ X)
    (hy : ∀ d ∈ D, 0 ≤ y d ∧ y d ≤ (Y : ℤ)) (hon : ∀ d ∈ D, OnLine y l d) :
    l.1.num.natAbs * (D.card - 1) ≤ X * Y := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp
  let a := D.min' hD
  let z := D.max' hD
  have ha : a ∈ D := D.min'_mem hD
  have hz : z ∈ D := D.max'_mem hD
  have haz : a ≤ z := D.min'_le z hz
  have hden := Nat.le_of_dvd l.2.den_pos (hon a ha).intercept_den_dvd
  have hspan : l.1.den * (D.card - 1) ≤ z - a :=
    (Nat.mul_le_mul_right _ hden).trans (longLine_span D hD hon)
  have hspanQ : (l.1.den : ℚ) * (D.card - 1 : ℕ) ≤ (z : ℚ) - a := by
    rw [← Nat.cast_sub haz, ← Nat.cast_mul]
    exact_mod_cast hspan
  have prod (i j : ℕ) (hi : i ∈ D) (hj : j ∈ D) :
      0 ≤ (y i : ℚ) * j ∧ (y i : ℚ) * j ≤ (X : ℚ) * Y := by
    have hiy : 0 ≤ (y i : ℚ) := by exact_mod_cast (hy i hi).1
    refine ⟨mul_nonneg hiy (Nat.cast_nonneg _), ?_⟩
    rw [mul_comm (X : ℚ)]
    exact mul_le_mul (by exact_mod_cast (hy i hi).2) (by exact_mod_cast hx j hj)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have det : l.1 * ((z : ℚ) - a) = (y a : ℚ) * z - (y z : ℚ) * a := by
    rw [hon a ha, hon z hz]
    ring
  have bd : (l.1.num.natAbs : ℚ) * (D.card - 1 : ℕ) ≤ (X : ℚ) * Y := calc
    _ = |l.1| * ((l.1.den : ℚ) * (D.card - 1 : ℕ)) := by rw [← abs_mul_den, mul_assoc]
    _ ≤ |l.1| * ((z : ℚ) - a) := mul_le_mul_of_nonneg_left hspanQ (abs_nonneg _)
    _ = |l.1 * ((z : ℚ) - a)| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast haz))]
    _ = |(y a : ℚ) * z - (y z : ℚ) * a| := congrArg abs det
    _ ≤ (X : ℚ) * Y := by
      obtain ⟨ha₀, ha₁⟩ := prod a z ha hz
      obtain ⟨hz₀, hz₁⟩ := prod z a hz ha
      exact abs_le.mpr ⟨by linarith only [ha₀, hz₁], by linarith only [hz₀, ha₁]⟩
  exact_mod_cast bd

/-- In a rectangle the actual intercept is at most `X * Y / (card - 1)` in absolute value.
The lower cardinality bound is only needed here to divide by `card - 1`. -/
theorem longLine_height (D : Finset ℕ) {X Y : ℕ} (hm : 2 ≤ D.card) (hx : ∀ d ∈ D, d ≤ X)
    (hy : ∀ d ∈ D, 0 ≤ y d ∧ y d ≤ (Y : ℤ)) (hon : ∀ d ∈ D, OnLine y l d) :
    |l.1| ≤ (X : ℚ) * Y / (D.card - 1 : ℕ) := by
  have hk : 0 < D.card - 1 := by omega
  apply (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr
  have habs : |l.1| ≤ (l.1.num.natAbs : ℚ) := calc
    |l.1| = |l.1| * 1 := (mul_one _).symm
    _ ≤ |l.1| * l.1.den := mul_le_mul_of_nonneg_left (by exact_mod_cast l.1.den_pos) (abs_nonneg _)
    _ = _ := abs_mul_den _
  exact (mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg _)).trans
    (by exact_mod_cast longLine_num_mul_le D hx hy hon)

/-- Common-denominator model in the square. The proof uses `b = l.2.num` and
`v = l.2.den`; to work with these canonical choices directly, use `OnLine.integer_model`,
`longLine_den_mul_le`, and `longLine_height`. -/
theorem longLine_rep (D : Finset ℕ) {X : ℕ} (hm : 2 ≤ D.card) (hx : ∀ d ∈ D, d ≤ X)
    (hy : ∀ d ∈ D, 0 ≤ y d ∧ y d ≤ (X : ℤ)) (hon : ∀ d ∈ D, OnLine y l d) :
    ∃ (u b : ℤ) (v : ℕ), 0 < v ∧ v * (D.card - 1) ≤ X ∧
      l.1 = (u : ℚ) / v ∧ l.2 = (b : ℚ) / v ∧
      |l.1| ≤ (X : ℚ) * (1 + (X : ℚ) / (D.card - 1 : ℕ)) ∧
      ∀ d ∈ D, (v : ℤ) * y d = u + b * d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
  obtain ⟨u, hu, hall⟩ := (hon a ha).integer_model
  refine ⟨u, l.2.num, l.2.den, l.2.den_pos, longLine_den_mul_le D hx hon, hu,
    l.2.num_div_den.symm, (longLine_height D hm hx hy hon).trans ?_, fun d hd => hall (hon d hd)⟩
  rw [mul_div_assoc, mul_add, mul_one]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- Local alignment, even for a composite modulus `q`: it suffices that `q` divide the
abscissa, `y d ≡ A` modulo `q`, and `q` be coprime to the slope denominator. -/
theorem OnLine.dvd_center_of_coprime (hd : OnLine y l d) {A : ℤ} {q : ℕ}
    (hcop : q.Coprime l.2.den) (hqd : q ∣ d) (hr : (q : ℤ) ∣ A - y d) :
    (q : ℤ) ∣ (l.1.den : ℤ) * A - l.1.num := by
  have cross : (l.2.den : ℤ) * ((l.1.den : ℤ) * y d - l.1.num) =
      (l.1.den : ℤ) * l.2.num * d := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← l.1.den_mul_eq_num, ← l.2.den_mul_eq_num, hd]
    ring
  apply hcop.isCoprime.dvd_of_dvd_mul_left
  calc
    (q : ℤ) ∣ ((l.2.den : ℤ) * l.1.den) * (A - y d) + ((l.1.den : ℤ) * l.2.num) * d :=
      dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hqd) _)
    _ = (l.2.den : ℤ) * ((l.1.den : ℤ) * A - l.1.num) := by linarith only [cross]

/-- Each prime factor of the abscissa larger than the reduced slope denominator tests the
**canonical** intercept `l.1.num / l.1.den`. No other points or size bounds are needed. -/
theorem OnLine.prime_dvd_center (hd : OnLine y l d) {A : ℤ} {p : ℕ}
    (hp : p.Prime) (hpv : l.2.den < p) (hpd : p ∣ d) (hr : (d : ℤ) ∣ A - y d) :
    (p : ℤ) ∣ (l.1.den : ℤ) * A - l.1.num :=
  hd.dvd_center_of_coprime (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt l.2.den_pos hpv))
    hpd ((Int.natCast_dvd_natCast.mpr hpd).trans hr)

/-- Version using *any* positive common denominator `v` supplied by `longLine_rep`.
Only its slope equation is required. -/
theorem OnLine.prime_dvd_center_of_rep (hd : OnLine y l d) {A b : ℤ} {p v : ℕ}
    (hv : 0 < v) (hs : l.2 = (b : ℚ) / v) (hp : p.Prime) (hpv : v < p)
    (hpd : p ∣ d) (hr : (d : ℤ) ∣ A - y d) : (p : ℤ) ∣ (l.1.den : ℤ) * A - l.1.num :=
  hd.prime_dvd_center hp ((Nat.le_of_dvd hv (den_dvd_of_rep hs)).trans_lt hpv) hpd hr

/-- `emod` version, for the usual least nonnegative residue when the abscissa is positive. -/
theorem OnLine.prime_dvd_center_of_emod (hd : OnLine y l d) {A : ℤ} {p : ℕ}
    (hp : p.Prime) (hpv : l.2.den < p) (hpd : p ∣ d) (hr : y d = A % (d : ℤ)) :
    (p : ℤ) ∣ (l.1.den : ℤ) * A - l.1.num :=
  hd.prime_dvd_center hp hpv hpd (by rw [hr]; exact (Int.mod_modEq _ _).dvd)

/-- Uniform cutoff for every point on a long line: `p > X / (card - 1)` suffices,
where this division is in `ℕ`. This application does not require bounds on `y`. -/
theorem longLine_prime_dvd_center (D : Finset ℕ) {X p : ℕ} {A : ℤ} (hm : 2 ≤ D.card)
    (hx : ∀ d ∈ D, d ≤ X) (hon : ∀ d ∈ D, OnLine y l d) (hd : d ∈ D)
    (hp : p.Prime) (hlarge : X / (D.card - 1) < p) (hpd : p ∣ d) (hr : (d : ℤ) ∣ A - y d) :
    (p : ℤ) ∣ (l.1.den : ℤ) * A - l.1.num := by
  have hden : l.2.den ≤ X / (D.card - 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (longLine_den_mul_le D hx hon)
  exact (hon d hd).prime_dvd_center hp (hden.trans_lt hlarge) hpd hr

end Sec8
