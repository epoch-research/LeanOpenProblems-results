import FormalConjecturesUtil
import Mathlib

/-! Three-root Sidon collisions as positive Pythagorean triples. -/
namespace Erdos773Triangles

theorem even_sq_sub (x : ℤ) : Even (x ^ 2 - x) := by
  have h := Int.even_mul_succ_self (x - 1)
  convert h using 1; ring

/-- A nontrivial 3-term AP of squares determines a positive Pythagorean triple.
    This is an injection in the sense that `a = u-v` and `c = u+v`. -/
theorem square_ap_to_pythagorean (a b c : ℤ) (ha : 0 < a) (hac : a < c)
    (heq : a ^ 2 + c ^ 2 = 2 * b ^ 2) :
    ∃ u v : ℤ, 0 < v ∧ v < u ∧ a = u - v ∧ c = u + v ∧
      PythagoreanTriple u v b := by
  obtain ⟨k, hk⟩ := (even_sq_sub a).add (even_sq_sub c)
  have hsumEven : Even (a + c) := by
    refine ⟨b ^ 2 - k, ?_⟩
    nlinarith [heq, hk]
  obtain ⟨u, hu⟩ := hsumEven
  refine ⟨u, u - a, by omega, by omega, by ring, by omega, ?_⟩
  have hc : c = 2 * u - a := by omega
  rw [hc] at heq
  unfold PythagoreanTriple
  nlinarith [heq]

/-- For `q³ ≥ NL` and `L ≤ N`, the other needed bound `q² ≥ L` follows. -/
theorem square_bound_of_cubic (N L q : ℕ) (hL : L ≤ N) (hq : 0 < q)
    (hc : N * L ≤ q ^ 3) : L ≤ q ^ 2 := by
  by_contra hn
  have hlt : q ^ 2 < L := by omega
  have hpow : (q ^ 2) ^ 2 < L ^ 2 := Nat.pow_lt_pow_left hlt (by decide)
  have hNL : L ^ 2 ≤ N * L := by nlinarith [Nat.mul_le_mul_right L hL]
  have hqpow : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq (by decide)
  have h4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
  omega

/-- Ordinary ceiling cube root (not `Nat.ceilRoot`, which uses divisibility). -/
def ceilCube (n : ℕ) : ℕ :=
  let r := Nat.nthRoot 3 n
  if r ^ 3 = n then r else r + 1

theorem le_ceilCube_cubed (n : ℕ) : n ≤ ceilCube n ^ 3 := by
  dsimp only [ceilCube]
  split_ifs with h
  · omega
  · exact (Nat.lt_pow_nthRoot_add_one (by decide : (3 : ℕ) ≠ 0) n).le

theorem ceilCube_le (n : ℕ) : ceilCube n ≤ Nat.nthRoot 3 n + 1 := by
  dsimp only [ceilCube]
  split_ifs <;> omega

theorem ceilCube_pos (n : ℕ) (hn : 0 < n) : 0 < ceilCube n := by
  have h := le_ceilCube_cubed n
  by_contra hn'
  have h0 : ceilCube n = 0 := by omega
  rw [h0] at h
  norm_num at h
  omega

/-- `ceilCube` is the least natural whose cube bounds the input. -/
theorem ceilCube_minimal (n q : ℕ) (hq : n ≤ q ^ 3) : ceilCube n ≤ q := by
  dsimp only [ceilCube]
  have hfloor : Nat.nthRoot 3 n ^ 3 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
  split_ifs with heq
  · by_contra hn
    have hrq : q < Nat.nthRoot 3 n := by omega
    have hp := Nat.pow_lt_pow_left hrq (by decide : (3 : ℕ) ≠ 0)
    omega
  · by_contra hn
    have hqle : q ≤ Nat.nthRoot 3 n := by omega
    have hp := Nat.pow_le_pow_left hqle 3
    omega

/-- The exact arithmetic behind the independent-sampling deletion method. -/
theorem alteration_arithmetic (N L q : ℕ) (hL : L ≤ N) (hq : 0 < q)
    (hc : N * L ≤ q ^ 3) :
    7 * (N : ℚ) / (32 * q) ≤
      (N : ℚ) / (4 * q) - ((N : ℚ) * L) / (4 * q) ^ 3 -
        (4 * (N : ℚ) ^ 2 * L) / (4 * q) ^ 4 := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
  have hqne : (q : ℚ) ≠ 0 := ne_of_gt hq0
  have hsq : (L : ℚ) ≤ (q : ℚ) ^ 2 := by
    exact_mod_cast square_bound_of_cubic N L q hL hq hc
  have hcu : (N : ℚ) * L ≤ (q : ℚ) ^ 3 := by exact_mod_cast hc
  have hterm1 : 0 ≤ (q : ℚ) * ((q : ℚ) ^ 2 - L) := by positivity
  have hterm2 : 0 ≤ (q : ℚ) ^ 3 - (N : ℚ) * L := sub_nonneg.mpr hcu
  have hnum : 0 ≤ (N : ℚ) * ((q : ℚ) * ((q : ℚ) ^ 2 - L) +
      ((q : ℚ) ^ 3 - (N : ℚ) * L)) :=
    mul_nonneg (by positivity) (add_nonneg hterm1 hterm2)
  have hfrac : 0 ≤ ((N : ℚ) * ((q : ℚ) * ((q : ℚ) ^ 2 - L) +
      ((q : ℚ) ^ 3 - (N : ℚ) * L))) / (64 * (q : ℚ) ^ 4) := by
    exact div_nonneg hnum (by positivity)
  have hid : (N : ℚ) / (4 * q) - ((N : ℚ) * L) / (4 * q) ^ 3 -
      (4 * (N : ℚ) ^ 2 * L) / (4 * q) ^ 4 - 7 * (N : ℚ) / (32 * q) =
      ((N : ℚ) * ((q : ℚ) * ((q : ℚ) ^ 2 - L) +
        ((q : ℚ) ^ 3 - (N : ℚ) * L))) / (64 * (q : ℚ) ^ 4) := by
    field_simp; ring
  linarith

end Erdos773Triangles
