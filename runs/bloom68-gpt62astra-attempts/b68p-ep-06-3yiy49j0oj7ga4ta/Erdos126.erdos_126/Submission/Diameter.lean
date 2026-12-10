import Mathlib

/-! # Reduced heights, their diameter, and caps for valuations of pair sums -/

namespace Erdos126

open Finset

/-- The larger coordinate of the pair after dividing out its gcd. -/
def ht (a b : ℕ) : ℕ := max (a / Nat.gcd a b) (b / Nat.gcd a b)

theorem ht_symm (a b : ℕ) : ht a b = ht b a := by
  rw [ht, ht, Nat.gcd_comm b a, max_comm]

private theorem rat_height {a b : ℕ} (hb : 0 < b) :
    Height.mulHeight₁ ((a : ℚ) / b) = (ht a b : ℝ) := by
  simp [Rat.mulHeight₁_eq_max, Rat.natCast_div_eq_divInt, Rat.num_mkRat, Rat.den_mkRat,
    hb.ne', Int.natAbs_ediv_of_nonneg (Int.natCast_nonneg a), ht, Nat.gcd_comm b a]

/-- Multiply the ratios `a/c` and `c/b` and use submultiplicativity of rational height. -/
theorem ht_triangle {a b c : ℕ} (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ht a b ≤ ht a c * ht c b := by
  have h := Height.mulHeight₁_mul_le ((a : ℚ) / c) ((c : ℚ) / b)
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [div_mul_div_cancel₀ hc', rat_height hb, rat_height hc] at h
  exact_mod_cast h

private theorem two_le_ht_of_ne {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    2 ≤ ht a b := by
  by_contra! h
  have ⟨ha₁, hb₁⟩ := max_le_iff.mp (show ht a b ≤ 1 by omega)
  have := Nat.div_gcd_pos_of_pos_left b ha
  have := Nat.div_gcd_pos_of_pos_right a hb
  exact hne ((Nat.eq_of_dvd_of_div_eq_one (Nat.gcd_dvd_left a b) (by omega)).symm.trans
    (Nat.eq_of_dvd_of_div_eq_one (Nat.gcd_dvd_right a b) (by omega)))

/-- The height diameter is attained, and distinct positive elements force it to be at least two. -/
theorem exists_height_max {A : Finset ℕ} (hpos : ∀ y ∈ A, 0 < y) (hcard : 2 ≤ A.card) :
    ∃ U : ℕ, 2 ≤ U ∧ (∀ a ∈ A, ∀ b ∈ A, ht a b ≤ U) ∧ (∃ a ∈ A, ∃ b ∈ A, ht a b = U) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have hp := mk_mem_product ha hb
  obtain ⟨⟨x, z⟩, hxz, hmax⟩ := (A ×ˢ A).exists_max_image (fun p ↦ ht p.1 p.2) ⟨(a, b), hp⟩
  obtain ⟨hx, hz⟩ := mem_product.mp hxz
  exact ⟨ht x z, (two_le_ht_of_ne (hpos a ha) (hpos b hb) hab).trans (hmax (a, b) hp),
    fun i hi j hj ↦ hmax (i, j) (mk_mem_product hi hj), x, hx, z, hz, rfl⟩

/-- The excess power in `x` relative to `y` divides the numerator of the reduced ratio. -/
private theorem pow_excess_le_num {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (q : ℕ) :
    q ^ (x.factorization q - y.factorization q) ≤ x / x.gcd y := by
  simpa only [Nat.factorization_div (Nat.gcd_dvd_left x y), Nat.factorization_gcd hx.ne' hy.ne',
    Finsupp.tsub_apply, Finsupp.inf_apply, ← Nat.sub_eq_sub_min] using
    Nat.ordProj_le q (Nat.div_gcd_pos_of_pos_left y hx).ne'

/-- Compare `a+b` to `a`, then `a` to `y`. Their reduced numerators are bounded by
`2*U` and `U` respectively; replacing `y` by `2*y` only decreases the excess. -/
private theorem pair_excess_pow_le {a b y q U : ℕ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y)
    (hq : q.Prime) (hU : 2 ≤ U) (hab : ht a b ≤ U) (hay : ht a y ≤ U) :
    q ^ ((a + b).factorization q - (2 * y).factorization q) ≤ U ^ 3 := by
  obtain ⟨haU, hbU⟩ := max_le_iff.mp hab
  have hsum : q ^ ((a + b).factorization q - a.factorization q) ≤ 2 * U := calc
    _ ≤ (a + b) / (a + b).gcd a := pow_excess_le_num (add_pos ha hb) ha q
    _ = a / a.gcd b + b / a.gcd b := by
      rw [Nat.gcd_self_add_left, Nat.gcd_comm b a, Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)]
    _ ≤ 2 * U := by omega
  have hrel : q ^ (a.factorization q - y.factorization q) ≤ U :=
    (pow_excess_le_num ha hy q).trans ((le_max_left _ _).trans hay)
  have hy₂ : y.factorization q ≤ (2 * y).factorization q :=
    Nat.factorization_le_factorization_mul_right (by decide : 2 ≠ 0) q
  calc
    _ ≤ q ^ (((a + b).factorization q - a.factorization q) +
        (a.factorization q - y.factorization q)) := Nat.pow_le_pow_right hq.pos (by omega)
    _ = _ := pow_add q _ _
    _ ≤ 2 * U * U := Nat.mul_le_mul hsum hrel
    _ ≤ U ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right U (Nat.mul_le_mul_right U hU)

/-- A cap for all pair sums, with logarithmic excess uniformly bounded at every diagonal.
No assumption on the prime support of the sums is required. -/
theorem exists_caps {A S : Finset ℕ} {U : ℕ} (hprime : ∀ q ∈ S, q.Prime)
    (hpos : ∀ y ∈ A, 0 < y) (hU : 2 ≤ U) (hbound : ∀ a ∈ A, ∀ b ∈ A, ht a b ≤ U) :
    ∃ cap : ℕ → ℕ,
      (∀ y ∈ A, ∀ z ∈ A, y ≠ z → ∀ q ∈ S, (y + z).factorization q ≤ cap q) ∧
      (∀ y ∈ A, ∀ q ∈ S, ((cap q - (2 * y).factorization q : ℕ) : ℝ) * Real.log q ≤
        3 * Real.log U) := by
  let v (q : ℕ) (p : ℕ × ℕ) := (p.1 + p.2).factorization q
  let cap (q : ℕ) := (A ×ˢ A).sup (v q)
  refine ⟨cap, ?_, ?_⟩
  · intro y hy z hz _ q _
    exact le_sup (f := v q) (mk_mem_product hy hz)
  · intro y hy q hq
    obtain ⟨⟨a, b⟩, hab, heq⟩ := (A ×ˢ A).exists_mem_eq_sup ⟨(y, y), mk_mem_product hy hy⟩ (v q)
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    change cap q = (a + b).factorization q at heq
    have hp := pair_excess_pow_le (hpos a ha) (hpos b hb) (hpos y hy) (hprime q hq) hU
      (hbound a ha b hb) (hbound a ha y hy)
    rw [heq, ← Real.log_pow (q : ℝ)]
    calc
      _ ≤ Real.log ((U : ℝ) ^ 3) :=
        Real.log_le_log (pow_pos (by exact_mod_cast (hprime q hq).pos) _) (by exact_mod_cast hp)
      _ = _ := by rw [Real.log_pow, Nat.cast_ofNat]

end Erdos126
