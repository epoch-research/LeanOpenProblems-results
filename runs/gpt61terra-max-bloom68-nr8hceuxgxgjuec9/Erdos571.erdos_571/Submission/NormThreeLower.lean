import Submission.NormThree
import Submission.SquareLower
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Exact-exponent lower bound for K₃,₃

The quadratic norm construction in `Submission.NormThree` is combined with
Bertrand's postulate and the existing graph-padding lemma. No result about the
upper bound or an arbitrary rooted tree is assumed here.
-/

open Finset Asymptotics Filter
open scoped BigOperators Classical

namespace E571NormLower

abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

lemma K33_no_isolated : ∀ a, ∃ b, K33.Adj a b := by
  intro a
  cases a with
  | inl a => exact ⟨Sum.inr 0, by simp [K33]⟩
  | inr a => exact ⟨Sum.inl 0, by simp [K33]⟩

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) := Classical.decEq _

set_option maxHeartbeats 1200000 in
/-- The exact prime-field graph gives an extremal lower bound at every larger size. -/
theorem prime_edge_le_extremal (p n : ℕ) (hp : p.Prime)
    (hn : 2 * (p ^ 2 * (p - 1)) ≤ n) :
    (p ^ 2 * (p - 1)) * (p ^ 2 - 1) ≤ SimpleGraph.extremalNumber n K33 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have ht := E571NormCore.prime_quadratic_norm_graph p
  have hcard : Fintype.card (E571NormCore.TaggedVertex (ZMod p) (GaloisField p 2)) ≤ n := by
    rw [ht.2.2.1]
    exact hn
  have h := E571SquareLower.edge_le_extremal_of_card_le K33_no_isolated ht.2.1 hcard
  rw [ht.2.2.2] at h
  exact h

/-- A prime gives a graph fitting into n vertices and is comparable to n^(1/3). -/
theorem exists_comparable_prime (n : ℕ) (hn : 16 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 * p ^ 3 ≤ n ∧ n ≤ 16 * p ^ 3 := by
  let k := Nat.nthRoot 3 (n / 16)
  have hkdiv : 1 ≤ n / 16 := Nat.div_pos hn (by decide)
  have hk : 0 < k := by
    have : 1 ≤ k := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by simpa using hkdiv)
    omega
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hklo : k ^ 3 ≤ n / 16 := Nat.pow_nthRoot_le (Or.inl (by decide : 3 ≠ 0))
  have hkhi : n / 16 < (k + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (n / 16)
  have hdivlo := Nat.mul_div_le n 16
  have hdivhi := Nat.div_add_mod n 16
  have hmod := Nat.mod_lt n (by decide : 0 < 16)
  have hp3 : p ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left hpk 3
  have hk3 : (k + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega : k + 1 ≤ p) 3
  refine ⟨p, hp, ?_, ?_⟩ <;> nlinarith

/-- The exact edge count is at least a quarter of p⁵. -/
theorem prime_fifth_le_four_extremal (p n : ℕ) (hp : p.Prime)
    (hn : 2 * p ^ 3 ≤ n) :
    p ^ 5 ≤ 4 * SimpleGraph.extremalNumber n K33 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_sq : 2 ≤ p ^ 2 := by
    have : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
    omega
  have hp_sub : p ≤ 2 * (p - 1) := by omega
  have hp_sq_sub : p ^ 2 ≤ 2 * (p ^ 2 - 1) := by omega
  have hsmall : 2 * (p ^ 2 * (p - 1)) ≤ n := by
    have h1 : p - 1 ≤ p := Nat.sub_le _ _
    calc
      _ ≤ 2 * (p ^ 2 * p) := by gcongr
      _ = 2 * p ^ 3 := by ring
      _ ≤ n := hn
  have hedges := prime_edge_le_extremal p n hp hsmall
  calc
    p ^ 5 = p ^ 2 * p * p ^ 2 := by ring
    _ ≤ p ^ 2 * (2 * (p - 1)) * (2 * (p ^ 2 - 1)) := by gcongr
    _ = 4 * ((p ^ 2 * (p - 1)) * (p ^ 2 - 1)) := by ring
    _ ≤ 4 * SimpleGraph.extremalNumber n K33 := by gcongr

/-- Explicit polynomial form of the exact-exponent lower bound. -/
theorem fifth_le_cube_extremal (n : ℕ) (hn : 16 ≤ n) :
    n ^ 5 ≤ 67108864 * (SimpleGraph.extremalNumber n K33) ^ 3 := by
  obtain ⟨p, hp, hsmall, hlarge⟩ := exists_comparable_prime n hn
  have hedges := prime_fifth_le_four_extremal p n hp hsmall
  calc
    n ^ 5 ≤ (16 * p ^ 3) ^ 5 := Nat.pow_le_pow_left hlarge 5
    _ = 1048576 * (p ^ 5) ^ 3 := by ring
    _ ≤ 1048576 * (4 * SimpleGraph.extremalNumber n K33) ^ 3 := by gcongr
    _ = 67108864 * (SimpleGraph.extremalNumber n K33) ^ 3 := by ring

/-- A constant-factor lower bound at the exact exponent 5/3. -/
theorem rpow_le_extremal (n : ℕ) (hn : 16 ≤ n) :
    (n : ℝ) ^ ((5 : ℝ) / 3) ≤ 512 * (SimpleGraph.extremalNumber n K33 : ℝ) := by
  have hpoly : (n : ℝ) ^ 5 ≤
      67108864 * (SimpleGraph.extremalNumber n K33 : ℝ) ^ 3 := by
    exact_mod_cast fifth_le_cube_extremal n hn
  have hrpow : ((n : ℝ) ^ ((5 : ℝ) / 3)) ^ 3 = (n : ℝ) ^ 5 := by
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n) (5 / 3) 3]
    norm_num [Real.rpow_natCast]
  have hx : 0 ≤ (n : ℝ) ^ ((5 : ℝ) / 3) := Real.rpow_nonneg (by positivity) _
  have he : 0 ≤ (SimpleGraph.extremalNumber n K33 : ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ hx (show 0 ≤ 512 * (SimpleGraph.extremalNumber n K33 : ℝ) by positivity)
    (by decide : 3 ≠ 0)).mp
  rw [hrpow]
  nlinarith [pow_nonneg he 3]

/-- The lower bound is uniform over all sufficiently large n. -/
theorem rpow_five_thirds_isBigO :
    (fun n : ℕ => (n : ℝ) ^ ((5 : ℝ) / 3)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n K33 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 512 ?_
  filter_upwards [Filter.eventually_ge_atTop 16] with n hn
  have hx : (0 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n K33 : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg he] using rpow_le_extremal n hn

end E571NormLower
