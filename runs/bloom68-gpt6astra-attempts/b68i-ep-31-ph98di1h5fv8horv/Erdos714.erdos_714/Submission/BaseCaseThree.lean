import Submission.QuadraticNormGraph
import Submission.ExtremalPadding
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# The exponent-five-thirds lower bound for `K₃,₃`

Bipartite quadratic norm graphs over odd prime fields, padded by isolated
vertices, give a lower bound with constant `1/4096` for every `n ≥ 128`.
Bertrand's postulate selects an odd prime with `2q³ ≤ n < 16q³`.

This establishes only the `r = 3` base case.
-/

namespace Erdos714BaseCase

open SimpleGraph Filter

/-- A prime size for which `2q³` vertices fit, with `n < 16q³`. The cutoff also
ensures the prime is odd, so a nonsquare exists in its prime field. -/
theorem exists_prime_size_three (n : ℕ) (hn : 128 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ 2 * q ^ 3 ≤ n ∧ n < 16 * q ^ 3 := by
  let m := Nat.nthRoot 3 (n / 16)
  have hm : 2 ≤ m := by
    apply (Nat.le_nthRoot_iff (by norm_num)).mpr
    omega
  obtain ⟨q, hq, hmq, hqm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨q, hq, by omega, ?_, ?_⟩
  · have hpow : m ^ 3 ≤ n / 16 := Nat.pow_nthRoot_le (Or.inl (by norm_num))
    have hdiv : 16 * (n / 16) ≤ n := Nat.mul_div_le n 16
    have hpow' : q ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left hqm 3
    nlinarith
  · have hdiv : n / 16 < q ^ 3 := (Nat.nthRoot_lt_iff (by norm_num)).mp hmq
    have hlt : n < q ^ 3 * 16 := (Nat.div_lt_iff_lt_mul (by norm_num)).mp hdiv
    simpa [Nat.mul_comm] using hlt

/-- A simple rational constant suffices for the exponent `5/3`. -/
theorem rpow_bound_three {x y : ℝ} (hx : 0 ≤ x) (hy : 2 ≤ y)
    (hxy : x ≤ 16 * y ^ 3) :
    (1 / 4096 : ℝ) * x ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤
      y ^ 2 * (y - 1) * (y ^ 2 - 1) := by
  have hy0 : 0 ≤ y := by linarith
  have hbound : x ≤ (4 * y) ^ 3 := by nlinarith [pow_nonneg hy0 3]
  have hp : x ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤ (4 * y) ^ 5 := by
    calc
      x ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤
          ((4 * y) ^ 3) ^ ((2 : ℝ) - 1 / (3 : ℝ)) :=
        Real.rpow_le_rpow hx hbound (by norm_num)
      _ = (4 * y) ^ 5 := by
        rw [← Real.rpow_natCast_mul (by positivity)]
        norm_num
  have h₁ : y / 2 ≤ y - 1 := by linarith
  have h₂ : y ^ 2 / 2 ≤ y ^ 2 - 1 := by nlinarith
  have hm := mul_le_mul h₁ h₂ (by positivity : 0 ≤ y ^ 2 / 2)
    (by linarith : 0 ≤ y - 1)
  have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg y)
  nlinarith

/-- The quadratic norm construction over a prime field, padded to any
`n ≥ 2q³`. Its actual vertex count is `2q²(q-1)`. -/
theorem prime_norm_le_extremalNumber (q n : ℕ) (hq : q.Prime) (hodd : 2 < q)
    (hqn : 2 * q ^ 3 ≤ n) :
    q ^ 2 * (q - 1) * (q ^ 2 - 1) ≤
      extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  let : Fact (∀ r : ZMod q, r ^ 2 ≠ d + 0 * r) := ⟨by
    intro r hr
    apply hd
    apply (isSquare_iff_exists_sq d).mpr
    exact ⟨r, by simpa using hr.symm⟩⟩
  have hcard : Fintype.card (QuadraticNormGraph.Vertex (ZMod q) d) ≤ n := by
    rw [QuadraticNormGraph.card_vertex, ZMod.card]
    calc
      2 * q ^ 2 * (q - 1) ≤ 2 * q ^ 2 * q := Nat.mul_le_mul_left _ (Nat.sub_le q 1)
      _ = 2 * q ^ 3 := by ring
      _ ≤ n := hqn
  have hH (u : Fin 3 ⊕ Fin 3) :
      ∃ v, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v := by
    cases u with
    | inl i => exact ⟨.inr 0, by simp [completeBipartiteGraph]⟩
    | inr i => exact ⟨.inl 0, by simp [completeBipartiteGraph]⟩
  have hb := card_edges_le_extremalNumber_of_no_isolated hH
    (QuadraticNormGraph.free (ZMod q) d) hcard
  simpa only [QuadraticNormGraph.card_edges, ZMod.card] using hb

/-- An explicit lower bound for every `n ≥ 128`. -/
theorem lower_bound_three (n : ℕ) (hn : 128 ≤ n) :
    (1 / 4096 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
  obtain ⟨q, hq, hodd, hfit, hsize⟩ := exists_prime_size_three n hn
  have hreal : (n : ℝ) ≤ 16 * (q : ℝ) ^ 3 := by exact_mod_cast hsize.le
  have hqreal : 2 ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq1
  have he : ((q ^ 2 * (q - 1) * (q ^ 2 - 1) : ℕ) : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
    exact_mod_cast prime_norm_le_extremalNumber q n hq hodd hfit
  push_cast [Nat.cast_sub hq1, Nat.cast_sub hq2] at he
  exact (rpow_bound_three (by positivity) hqreal hreal).trans he

/-- The `r = 3` base case, with explicit positive constant `c = 1/4096`. -/
theorem base_case_three :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ ((2 : ℝ) - 1 / (3 : ℝ)) ≤
        (SimpleGraph.extremalNumber n
          (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
  refine ⟨1 / 4096, by norm_num, ?_⟩
  exact Filter.eventually_atTop.mpr ⟨128, fun n hn => lower_bound_three n hn⟩

end Erdos714BaseCase
