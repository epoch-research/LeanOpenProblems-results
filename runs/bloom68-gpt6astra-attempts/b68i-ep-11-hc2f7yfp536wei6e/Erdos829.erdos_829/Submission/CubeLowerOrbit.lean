import FormalConjecturesUtil
import Submission.CubeReduction

/-!
# An elementary infinite rational orbit on `u³ + v³ = 9`

The tangent construction is expressed entirely by integer polynomial identities.
The numerator residues modulo four record the exact power of two in the
(unreduced) denominator, and therefore distinguish the rational points.
-/

namespace CubeLowerBound

structure Triple where
  a : ℤ
  b : ℤ
  d : ℤ

def orbit : ℕ → Triple
  | 0 => ⟨919, -271, 438⟩
  | k + 1 =>
    let p := orbit k
    ⟨p.a * (p.a ^ 3 + 2 * p.b ^ 3),
      -p.b * (2 * p.a ^ 3 + p.b ^ 3),
      p.d * (p.a ^ 3 - p.b ^ 3)⟩

/-- The elementary polynomial identity underlying the tangent construction. -/
theorem tangent_identity (a b : ℤ) :
    (a * (a ^ 3 + 2 * b ^ 3)) ^ 3 + (-b * (2 * a ^ 3 + b ^ 3)) ^ 3 =
      (a ^ 3 + b ^ 3) * (a ^ 3 - b ^ 3) ^ 3 := by
  ring

/-- The denominator has exactly `k + 1` factors of two. -/
theorem orbit_spec (k : ℕ) :
    (orbit k).a ^ 3 + (orbit k).b ^ 3 = 9 * (orbit k).d ^ 3 ∧
    (orbit k).a % 4 = 3 ∧ (orbit k).b % 4 = 1 ∧
    ∃ e : ℤ, Odd e ∧ (orbit k).d = 2 ^ (k + 1) * e := by
  induction k with
  | zero =>
      refine ⟨by norm_num [orbit], by norm_num [orbit], by norm_num [orbit],
        219, ⟨109, by norm_num⟩, by norm_num [orbit]⟩
  | succ k ih =>
      rcases ih with ⟨hc, ha, hb, e, he, hd⟩
      have hdiff : ((orbit k).a ^ 3 - (orbit k).b ^ 3) % 4 = 2 := by
        norm_num [Int.sub_emod, Int.mul_emod, pow_succ, pow_zero, mul_one, ha, hb]
      have hex : ∃ f : ℤ, Odd f ∧ (orbit k).a ^ 3 - (orbit k).b ^ 3 = 2 * f := by
        refine ⟨((orbit k).a ^ 3 - (orbit k).b ^ 3) / 2, ?_, ?_⟩
        · refine ⟨((orbit k).a ^ 3 - (orbit k).b ^ 3) / 4, ?_⟩
          omega
        · omega
      rcases hex with ⟨f, hf, hdiff'⟩
      refine ⟨?_, ?_, ?_, e * f, he.mul hf, ?_⟩
      · change ((orbit k).a * ((orbit k).a ^ 3 + 2 * (orbit k).b ^ 3)) ^ 3 +
          (-(orbit k).b * (2 * (orbit k).a ^ 3 + (orbit k).b ^ 3)) ^ 3 = _
        rw [tangent_identity, hc]
        change 9 * (orbit k).d ^ 3 * ((orbit k).a ^ 3 - (orbit k).b ^ 3) ^ 3 =
          9 * ((orbit k).d * ((orbit k).a ^ 3 - (orbit k).b ^ 3)) ^ 3
        ring
      · change ((orbit k).a * ((orbit k).a ^ 3 + 2 * (orbit k).b ^ 3)) % 4 = 3
        norm_num [Int.mul_emod, Int.add_emod, pow_succ, pow_zero, mul_one, ha, hb]
      · change (-(orbit k).b * (2 * (orbit k).a ^ 3 + (orbit k).b ^ 3)) % 4 = 1
        have hp : ((orbit k).b * (2 * (orbit k).a ^ 3 + (orbit k).b ^ 3)) % 4 = 3 := by
          norm_num [Int.mul_emod, Int.add_emod, pow_succ, pow_zero, mul_one, ha, hb]
        rw [neg_mul]
        omega
      · change (orbit k).d * ((orbit k).a ^ 3 - (orbit k).b ^ 3) = _
        rw [hd, hdiff', pow_succ]
        ring

theorem orbit_a_odd (k : ℕ) : Odd (orbit k).a := by
  refine ⟨(orbit k).a / 2, ?_⟩
  have := (orbit_spec k).2.1
  omega

theorem orbit_b_odd (k : ℕ) : Odd (orbit k).b := by
  refine ⟨(orbit k).b / 2, ?_⟩
  have := (orbit_spec k).2.2.1
  omega

private lemma odd_int_ne_zero {z : ℤ} (h : Odd z) : z ≠ 0 := by
  obtain ⟨t, ht⟩ := h
  omega

theorem orbit_d_ne_zero (k : ℕ) : (orbit k).d ≠ 0 := by
  obtain ⟨e, he, hd⟩ := (orbit_spec k).2.2.2
  rw [hd]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (odd_int_ne_zero he)

def u (k : ℕ) : ℚ := (orbit k).a / (orbit k).d

def v (k : ℕ) : ℚ := (orbit k).b / (orbit k).d

theorem rational_cubes (k : ℕ) : u k ^ 3 + v k ^ 3 = 9 := by
  have hd : ((orbit k).d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (orbit_d_ne_zero k)
  have hc : ((orbit k).a : ℚ) ^ 3 + ((orbit k).b : ℚ) ^ 3 =
      9 * ((orbit k).d : ℚ) ^ 3 := by exact_mod_cast (orbit_spec k).1
  dsimp [u, v]
  field_simp
  simpa only [mul_comm] using hc

theorem u_ne_zero (k : ℕ) : u k ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr (odd_int_ne_zero (orbit_a_odd k)))
    (Int.cast_ne_zero.mpr (orbit_d_ne_zero k))

theorem v_ne_zero (k : ℕ) : v k ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr (odd_int_ne_zero (orbit_b_odd k)))
    (Int.cast_ne_zero.mpr (orbit_d_ne_zero k))

/-- Different powers of two times odd integers cannot be equal. -/
private lemma odd_pow_two_not_eq {m n : ℕ} {x y : ℤ} (hx : Odd x) (hmn : m < n) :
    (2 : ℤ) ^ m * x ≠ 2 ^ n * y := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
  intro h
  have hh : x = 2 * (2 ^ t * y) := by
    apply mul_left_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℤ) ≠ 0))
    calc
      2 ^ m * x = 2 ^ (m + 1 + t) * y := h
      _ = 2 ^ m * (2 * (2 ^ t * y)) := by rw [pow_add, pow_succ]; ring
  obtain ⟨z, hz⟩ := hx
  omega

private lemma odd_pow_two_exponent_unique {m n : ℕ} {x y : ℤ}
    (hx : Odd x) (hy : Odd y) (h : (2 : ℤ) ^ m * x = 2 ^ n * y) : m = n := by
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact False.elim (odd_pow_two_not_eq hx hmn h)
  · exact hmn
  · exact False.elim (odd_pow_two_not_eq hy hmn h.symm)

/-- The first coordinates alone distinguish all the points in the orbit. -/
theorem u_injective : Function.Injective u := by
  intro i j hij
  have hcross : (orbit i).a * (orbit j).d = (orbit j).a * (orbit i).d := by
    have h := (div_eq_div_iff
      (Int.cast_ne_zero.mpr (orbit_d_ne_zero i))
      (Int.cast_ne_zero.mpr (orbit_d_ne_zero j))).mp hij
    exact_mod_cast h
  obtain ⟨e, he, hd⟩ := (orbit_spec i).2.2.2
  obtain ⟨f, hf, hd'⟩ := (orbit_spec j).2.2.2
  have hpow : (2 : ℤ) ^ (i + 1) * ((orbit j).a * e) =
      2 ^ (j + 1) * ((orbit i).a * f) := by
    rw [hd, hd'] at hcross
    nlinarith only [hcross]
  have := odd_pow_two_exponent_unique ((orbit_a_odd j).mul he)
    ((orbit_a_odd i).mul hf) hpow
  omega

def tangentU (x y : ℚ) : ℚ := x * (x ^ 3 + 2 * y ^ 3) / (x ^ 3 - y ^ 3)

def tangentV (x y : ℚ) : ℚ := -y * (2 * x ^ 3 + y ^ 3) / (x ^ 3 - y ^ 3)

theorem rational_step (k : ℕ) :
    u (k + 1) = tangentU (u k) (v k) ∧
    v (k + 1) = tangentV (u k) (v k) := by
  have hd : ((orbit k).d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (orbit_d_ne_zero k)
  have hdiff : (orbit k).a ^ 3 - (orbit k).b ^ 3 ≠ 0 := by
    have h := orbit_d_ne_zero (k + 1)
    change (orbit k).d * ((orbit k).a ^ 3 - (orbit k).b ^ 3) ≠ 0 at h
    exact (mul_ne_zero_iff.mp h).2
  have hdiff' : ((orbit k).a : ℚ) ^ 3 - ((orbit k).b : ℚ) ^ 3 ≠ 0 := by
    exact_mod_cast hdiff
  constructor <;>
    dsimp [u, v, orbit, tangentU, tangentV] <;>
    push_cast <;>
    field_simp

#print axioms orbit_spec
#print axioms u_injective
#print axioms rational_step

end CubeLowerBound
