import FormalConjecturesUtil

/-!
# Elementary arithmetic for the tangent recurrence on the cubic curve

Primitive integer triples on `a^3 + b^3 = 9*c^3` are preserved by an explicit
polynomial recurrence. Their signed denominators have strictly increasing
absolute values. This file uses only elementary arithmetic; it makes no
positivity claim or claim about a logarithmic upper bound for representations.
-/

namespace Erdos829.Tangent

/-- A primitive integral presentation of a rational point on the cubic. -/
structure Triple where
  a : ℤ
  b : ℤ
  c : ℤ
  primitive : IsCoprime a b
  curve : a ^ 3 + b ^ 3 = 9 * c ^ 3
  c_ne_zero : c ≠ 0

private theorem isCoprime_of_no_common_prime {a b : ℤ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → False) :
    IsCoprime a b := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra hn
  obtain ⟨p, hp, ha, hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact h p hp (Int.natCast_dvd.mpr ha) (Int.natCast_dvd.mpr hb)

namespace Triple

/-- Interchange the two numerators. -/
def swap (t : Triple) : Triple where
  a := t.b
  b := t.a
  c := t.c
  primitive := t.primitive.symm
  curve := by simpa only [add_comm] using t.curve
  c_ne_zero := t.c_ne_zero

theorem a_ne_zero (t : Triple) : t.a ≠ 0 := by
  intro ha
  have hp := t.primitive
  have hc := t.curve
  rw [ha, isCoprime_zero_left] at hp
  rcases Int.isUnit_iff.mp hp with hb | hb <;> norm_num [ha, hb] at hc <;> omega

theorem b_ne_zero (t : Triple) : t.b ≠ 0 :=
  t.swap.a_ne_zero

theorem a_ne_b (t : Triple) : t.a ≠ t.b := by
  intro hab
  have hp := t.primitive
  have hc := t.curve
  rw [hab, isCoprime_self] at hp
  rcases Int.isUnit_iff.mp hp with hb | hb <;> norm_num [hab, hb] at hc <;> omega

theorem cube_diff_ne_zero (t : Triple) : t.b ^ 3 - t.a ^ 3 ≠ 0 := by
  intro h
  exact t.a_ne_b (((by decide : Odd 3).pow_inj.mp (sub_eq_zero.mp h)).symm)

theorem isCoprime_ac (t : Triple) : IsCoprime t.a t.c := by
  apply isCoprime_of_no_common_prime
  intro p hp ha hc
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsum : (p : ℤ) ∣ t.a ^ 3 + t.b ^ 3 := by
    rw [t.curve]
    exact dvd_mul_of_dvd_right (dvd_pow hc (by decide)) 9
  have hb3 : (p : ℤ) ∣ t.b ^ 3 := by
    convert dvd_sub hsum (dvd_pow ha (by decide : 3 ≠ 0)) using 2 <;> first | rfl | ring
  exact pp.not_isUnit (t.primitive.isUnit_of_dvd' ha (pp.dvd_of_dvd_pow hb3))

theorem isCoprime_bc (t : Triple) : IsCoprime t.b t.c :=
  t.swap.isCoprime_ac

/-- No cancellation occurs in the first rational coordinate. -/
theorem den_a_div_c (t : Triple) : ((t.a : ℚ) / (t.c : ℚ)).den = t.c.natAbs := by
  rw [← Rat.divInt_eq_div, Rat.den_divInt, if_neg t.c_ne_zero,
    Int.isCoprime_iff_gcd_eq_one.mp t.isCoprime_ac.symm, Nat.div_one]

theorem den_b_div_c (t : Triple) : ((t.b : ℚ) / (t.c : ℚ)).den = t.c.natAbs :=
  t.swap.den_a_div_c

end Triple

/-- The polynomial identity behind the recurrence. -/
theorem tangent_identity (a b : ℤ) :
    (b * (2 * a ^ 3 + b ^ 3)) ^ 3 + (-a * (a ^ 3 + 2 * b ^ 3)) ^ 3 =
      (a ^ 3 + b ^ 3) * (b ^ 3 - a ^ 3) ^ 3 := by
  ring

/-- A prime dividing both new numerators would divide both old numerators. -/
theorem step_primitive (t : Triple) :
    IsCoprime (t.b * (2 * t.a ^ 3 + t.b ^ 3))
      (-t.a * (t.a ^ 3 + 2 * t.b ^ 3)) := by
  apply isCoprime_of_no_common_prime
  intro p hp hA hB
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have common : ∀ (ha : (p : ℤ) ∣ t.a) (hb : (p : ℤ) ∣ t.b), False :=
    fun ha hb => pp.not_isUnit (t.primitive.isUnit_of_dvd' ha hb)
  have hpa : ¬ (p : ℤ) ∣ t.a := by
    intro ha
    rcases pp.dvd_mul.mp hA with hb | hsum
    · exact common ha hb
    · have hb3 : (p : ℤ) ∣ t.b ^ 3 := by
        convert dvd_sub hsum
          (dvd_mul_of_dvd_right (dvd_pow ha (by decide : 3 ≠ 0)) 2) using 2 <;> first | rfl | ring
      exact common ha (pp.dvd_of_dvd_pow hb3)
  have hpb : ¬ (p : ℤ) ∣ t.b := by
    intro hb
    rcases pp.dvd_mul.mp hB with ha | hsum
    · exact common (dvd_neg.mp ha) hb
    · have ha3 : (p : ℤ) ∣ t.a ^ 3 := by
        convert dvd_sub hsum
          (dvd_mul_of_dvd_right (dvd_pow hb (by decide : 3 ≠ 0)) 2) using 2 <;> first | rfl | ring
      exact common (pp.dvd_of_dvd_pow ha3) hb
  have h₁ : (p : ℤ) ∣ 2 * t.a ^ 3 + t.b ^ 3 := (pp.dvd_mul.mp hA).resolve_left hpb
  have h₂ : (p : ℤ) ∣ t.a ^ 3 + 2 * t.b ^ 3 :=
    (pp.dvd_mul.mp hB).resolve_left (by simpa only [dvd_neg] using hpa)
  have h₃ : (p : ℤ) ∣ 3 * t.a ^ 3 := by
    convert dvd_sub (dvd_mul_of_dvd_right h₁ 2) h₂ using 2 <;> first | rfl | ring
  have hp3 : (p : ℤ) ∣ 3 :=
    (pp.dvd_mul.mp h₃).resolve_right (fun h => hpa (pp.dvd_of_dvd_pow h))
  have hsum : (p : ℤ) ∣ t.a ^ 3 + t.b ^ 3 := by
    rw [t.curve]
    apply dvd_trans hp3
    exact ⟨3 * t.c ^ 3, by ring⟩
  have ha3 : (p : ℤ) ∣ t.a ^ 3 := by
    convert dvd_sub h₁ hsum using 2 <;> first | rfl | ring
  exact hpa (pp.dvd_of_dvd_pow ha3)

/-- The tangent step, retaining the signed denominator. -/
def step (t : Triple) : Triple where
  a := t.b * (2 * t.a ^ 3 + t.b ^ 3)
  b := -t.a * (t.a ^ 3 + 2 * t.b ^ 3)
  c := t.c * (t.b ^ 3 - t.a ^ 3)
  primitive := step_primitive t
  curve := by
    rw [tangent_identity, t.curve]
    ring
  c_ne_zero := mul_ne_zero t.c_ne_zero t.cube_diff_ne_zero

@[simp] theorem step_a (t : Triple) :
    (step t).a = t.b * (2 * t.a ^ 3 + t.b ^ 3) := rfl

@[simp] theorem step_b (t : Triple) :
    (step t).b = -t.a * (t.a ^ 3 + 2 * t.b ^ 3) := rfl

@[simp] theorem step_c (t : Triple) :
    (step t).c = t.c * (t.b ^ 3 - t.a ^ 3) := rfl

private theorem cube_gap {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a < b) :
    a ^ 3 + 2 ≤ b ^ 3 := by
  have hm : StrictMono (fun z : ℤ => z ^ 3) := (by decide : Odd 3).strictMono_pow
  by_cases hapos : 0 < a
  · have hx := hm.monotone (show a + 1 ≤ b by omega)
    nlinarith [sq_nonneg a]
  · by_cases hbneg : b < 0
    · have hx := hm.monotone (show a ≤ b - 1 by omega)
      nlinarith [sq_nonneg b]
    · have hA := hm.monotone (show a ≤ -1 by omega)
      have hB := hm.monotone (show 1 ≤ b by omega)
      norm_num at hA hB
      omega

/-- Nonzero unequal integer cubes differ in absolute value by at least two. -/
theorem two_le_natAbs_cube_sub {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    2 ≤ (b ^ 3 - a ^ 3).natAbs := by
  have h : (2 : ℤ) ≤ |b ^ 3 - a ^ 3| := by
    rcases lt_or_gt_of_ne hab with hab | hba
    · have hg := cube_gap ha hb hab
      rw [abs_of_nonneg (by omega)]
      omega
    · have hg := cube_gap hb ha hba
      rw [abs_of_nonpos (by omega)]
      omega
  exact_mod_cast (show (2 : ℤ) ≤ ((b ^ 3 - a ^ 3).natAbs : ℤ) by
    simpa only [Int.natCast_natAbs] using h)

/-- In fact each step multiplies the absolute denominator by at least two. -/
theorem two_mul_c_natAbs_le_step (t : Triple) :
    2 * t.c.natAbs ≤ (step t).c.natAbs := by
  rw [step_c, Int.natAbs_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _
    (two_le_natAbs_cube_sub t.a_ne_zero t.b_ne_zero t.a_ne_b)

theorem c_natAbs_lt_step (t : Triple) : t.c.natAbs < (step t).c.natAbs := by
  have h := two_mul_c_natAbs_le_step t
  have hc := Int.natAbs_pos.mpr t.c_ne_zero
  omega

/-- The initial primitive point `(1, 2, 1)`. -/
def initial : Triple where
  a := 1
  b := 2
  c := 1
  primitive := by norm_num
  curve := by norm_num
  c_ne_zero := by norm_num

/-- Iterate the integral tangent step. -/
def seq (n : ℕ) : Triple := step^[n] initial

@[simp] theorem seq_zero : seq 0 = initial := rfl

@[simp] theorem seq_succ (n : ℕ) : seq (n + 1) = step (seq n) :=
  Function.iterate_succ_apply' step n initial

theorem seq_c_natAbs_strictMono : StrictMono (fun n => (seq n).c.natAbs) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [seq_succ]
  exact c_natAbs_lt_step (seq n)

/-- Injectivity is certified just by the reduced denominators. -/
theorem seq_a_div_c_injective :
    Function.Injective (fun n => ((seq n).a : ℚ) / ((seq n).c : ℚ)) := by
  intro m n h
  apply seq_c_natAbs_strictMono.injective
  have hd := congrArg Rat.den h
  simpa only [Triple.den_a_div_c] using hd

/-- Earlier absolute denominators divide later ones. -/
theorem seq_c_natAbs_dvd {m n : ℕ} (h : m ≤ n) : (seq m).c.natAbs ∣ (seq n).c.natAbs := by
  induction n, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n _ ih =>
    apply dvd_trans ih
    rw [seq_succ, step_c, Int.natAbs_mul]
    exact dvd_mul_right _ _

namespace Triple

/-- First rational coordinate. -/
def x (t : Triple) : ℚ := (t.a : ℚ) / (t.c : ℚ)

/-- Second rational coordinate. -/
def y (t : Triple) : ℚ := (t.b : ℚ) / (t.c : ℚ)

/-- The rational point represented by the triple. -/
def point (t : Triple) : ℚ × ℚ := (t.x, t.y)

theorem c_cast_ne_zero (t : Triple) : (t.c : ℚ) ≠ 0 := by
  exact_mod_cast t.c_ne_zero

@[simp] theorem x_den (t : Triple) : t.x.den = t.c.natAbs := t.den_a_div_c

@[simp] theorem y_den (t : Triple) : t.y.den = t.c.natAbs := t.den_b_div_c

theorem x_ne_zero (t : Triple) : t.x ≠ 0 := by
  exact div_ne_zero (by exact_mod_cast t.a_ne_zero) t.c_cast_ne_zero

theorem y_ne_zero (t : Triple) : t.y ≠ 0 := by
  exact div_ne_zero (by exact_mod_cast t.b_ne_zero) t.c_cast_ne_zero

theorem x_ne_y (t : Triple) : t.x ≠ t.y := by
  intro h
  have hab : (t.a : ℚ) = (t.b : ℚ) := (div_left_inj' t.c_cast_ne_zero).mp h
  exact t.a_ne_b (by exact_mod_cast hab)

theorem rational_curve (t : Triple) : t.x ^ 3 + t.y ^ 3 = 9 := by
  unfold x y
  rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 3 t.c_cast_ne_zero)]
  exact_mod_cast t.curve

theorem rational_cube_diff_ne_zero (t : Triple) : t.y ^ 3 - t.x ^ 3 ≠ 0 := by
  intro h
  exact t.x_ne_y (((by decide : Odd 3).pow_inj.mp (sub_eq_zero.mp h)).symm)

end Triple

/-- The rational tangent map, with total division as usual in Lean. -/
def F (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.2 * (2 * p.1 ^ 3 + p.2 ^ 3) / (p.2 ^ 3 - p.1 ^ 3),
    -p.1 * (p.1 ^ 3 + 2 * p.2 ^ 3) / (p.2 ^ 3 - p.1 ^ 3))

theorem step_x (t : Triple) :
    (step t).x = t.y * (2 * t.x ^ 3 + t.y ^ 3) / (t.y ^ 3 - t.x ^ 3) := by
  have hc := t.c_cast_ne_zero
  have hd : (t.b : ℚ) ^ 3 - (t.a : ℚ) ^ 3 ≠ 0 := by
    exact_mod_cast t.cube_diff_ne_zero
  unfold Triple.x Triple.y
  simp only [step_a, step_c, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat]
  field_simp

theorem step_y (t : Triple) :
    (step t).y = -t.x * (t.x ^ 3 + 2 * t.y ^ 3) / (t.y ^ 3 - t.x ^ 3) := by
  have hc := t.c_cast_ne_zero
  have hd : (t.b : ℚ) ^ 3 - (t.a : ℚ) ^ 3 ≠ 0 := by
    exact_mod_cast t.cube_diff_ne_zero
  unfold Triple.x Triple.y
  simp only [step_b, step_c, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, Int.cast_neg]
  field_simp

theorem step_point (t : Triple) : (step t).point = F t.point :=
  Prod.ext (step_x t) (step_y t)

/-- The rational orbit, suitable for a separate positivity argument. -/
def seqPoint (n : ℕ) : ℚ × ℚ := (seq n).point

@[simp] theorem seqPoint_zero : seqPoint 0 = (1, 2) := by
  norm_num [seqPoint, Triple.point, Triple.x, Triple.y, initial]

theorem seqPoint_succ (n : ℕ) : seqPoint (n + 1) = F (seqPoint n) := by
  exact (congrArg Triple.point (seq_succ n)).trans (step_point (seq n))

theorem seqPoint_curve (n : ℕ) : (seqPoint n).1 ^ 3 + (seqPoint n).2 ^ 3 = 9 :=
  (seq n).rational_curve

theorem seqPoint_fst_ne_zero (n : ℕ) : (seqPoint n).1 ≠ 0 := (seq n).x_ne_zero

theorem seqPoint_snd_ne_zero (n : ℕ) : (seqPoint n).2 ≠ 0 := (seq n).y_ne_zero

theorem seqPoint_cube_diff_ne_zero (n : ℕ) : (seqPoint n).2 ^ 3 - (seqPoint n).1 ^ 3 ≠ 0 :=
  (seq n).rational_cube_diff_ne_zero

@[simp] theorem seqPoint_fst_den (n : ℕ) : (seqPoint n).1.den = (seq n).c.natAbs :=
  (seq n).x_den

@[simp] theorem seqPoint_snd_den (n : ℕ) : (seqPoint n).2.den = (seq n).c.natAbs :=
  (seq n).y_den

theorem seqPoint_fst_injective : Function.Injective (fun n => (seqPoint n).1) :=
  seq_a_div_c_injective

theorem seqPoint_injective : Function.Injective seqPoint := by
  intro m n h
  exact seqPoint_fst_injective (congrArg Prod.fst h)

end Erdos829.Tangent
