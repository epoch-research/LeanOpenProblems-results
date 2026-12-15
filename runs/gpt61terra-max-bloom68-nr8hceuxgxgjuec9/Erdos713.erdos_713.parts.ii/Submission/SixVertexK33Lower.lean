import Submission.SixVertexK33Norm
import Submission.SixVertexK33Upper

/-!
# A norm-graph `K₃,₃` lower bound

For a finite quadratic field extension, Frobenius is an involution and
`x * x^|K|` is the field norm.  The explicitly indexed bipartite norm graph
is `K₃,₃`-free and has `Ω(n^(5/3))` edges along an unbounded sequence of
orders.  The constants are deliberately non-sharp.  This is the quadratic
case of the norm-graph construction; see Alon--Rónyai--Szabó, and the
Füredi--Simonovits survey arXiv:1306.5167.
-/

open SimpleGraph Filter Asymptotics
open Erdos713SixVertexNorm Erdos713SixVertexK33Norm

namespace Erdos713SixVertexK33Lower

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- The finite-field Frobenius, regarded as a field automorphism. -/
noncomputable def finiteConj : L ≃+* L :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv

@[simp] theorem finiteConj_apply (x : L) : finiteConj K L x = x ^ Fintype.card K := by
  exact FiniteField.frobeniusAlgEquivOfAlgebraic_apply K L x

/-- On a quadratic extension, Frobenius is an involution. -/
theorem finiteConj_involutive (hdeg : Module.finrank K L = 2) (x : L) :
    finiteConj K L (finiteConj K L x) = x := by
  have hcard : Fintype.card L = (Fintype.card K)^2 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L), hdeg]
  rw [finiteConj_apply, finiteConj_apply, ← pow_mul, ← pow_two, ← hcard]
  exact FiniteField.pow_card x

/-- On a quadratic extension, `x * Frobenius(x)` is the algebraic norm. -/
theorem finiteConj_norm (hdeg : Module.finrank K L = 2) (x : L) :
    algebraMap K L (Algebra.norm K x) = conjNorm (finiteConj K L) x := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hdeg]
  simp [Finset.prod_range_succ, conjNorm, finiteConj_apply, Nat.card_eq_fintype_card]

open scoped Classical in
/-- The quadratic norm graph has exactly `q²(q−1)(q²−1)` edges. -/
theorem finiteConj_graph_edge_card (hdeg : Module.finrank K L = 2) :
    (graph (K := K) (finiteConj K L)).edgeFinset.card =
      (Fintype.card K)^2 * (Fintype.card K - 1) * ((Fintype.card K)^2 - 1) := by
  rw [graph_edge_card (K := K) (finiteConj K L) (finiteConj_norm K L hdeg)]
  rw [Module.card_eq_pow_finrank (K := K) (V := L), hdeg]

open scoped Classical in
/-- The quadratic norm graph has exactly `2q²(q−1)` vertices. -/
theorem finiteConj_graph_vertex_card (hdeg : Module.finrank K L = 2) :
    Fintype.card (Vertex K L) = 2 * (Fintype.card K)^2 * (Fintype.card K - 1) := by
  rw [vertex_card, Module.card_eq_pow_finrank (K := K) (V := L), hdeg]

open scoped Classical in
/-- A `K₃,₃`-free host built from any finite quadratic extension. -/
theorem extremal_lower_quadratic (hdeg : Module.finrank K L = 2) :
    (Fintype.card K)^2 * (Fintype.card K - 1) * ((Fintype.card K)^2 - 1) ≤
      extremalNumber (2 * (Fintype.card K)^2 * (Fintype.card K - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  have hcard : Fintype.card L = (Fintype.card K)^2 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L), hdeg]
  have hfree := graph_K33_free (K := K) (finiteConj K L) (finiteConj_involutive K L hdeg)
  have hgraph := SimpleGraph.card_edgeFinset_le_extremalNumber
    (G := graph (K := K) (finiteConj K L))
    (H := completeBipartiteGraph (Fin 3) (Fin 3)) hfree
  have he := graph_edge_lower (K := K) (finiteConj K L) (finiteConj_norm K L hdeg)
  rw [vertex_card, hcard] at hgraph
  rw [hcard] at he
  exact he.trans hgraph

/-- For every prime, there is such a host with the indicated number of
vertices and edges. -/
theorem extremal_lower_prime (p : ℕ) (hp : p.Prime) :
    p^2 * (p - 1) * (p^2 - 1) ≤
      extremalNumber (2 * p^2 * (p - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let L := GaloisField p 2
  let : Fintype L := Fintype.ofFinite L
  have hdeg : Module.finrank (ZMod p) L = 2 := GaloisField.finrank p (by decide)
  have h := extremal_lower_quadratic (ZMod p) L hdeg
  simpa only [ZMod.card] using h

/-- A simple integer form of the norm-graph edge lower bound. -/
theorem prime_fifth_le_four_extremal (p : ℕ) (hp : p.Prime) :
    p^5 ≤ 4 * extremalNumber (2 * p^2 * (p - 1))
      (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_sq : p ≤ p^2 := Nat.le_self_pow (by decide) p
  have h1 : p ≤ 2 * (p - 1) := by omega
  have h2 : p^2 ≤ 2 * (p^2 - 1) := by omega
  have hmul : p^5 ≤ 4 * (p^2 * (p - 1) * (p^2 - 1)) := by
    calc
      p^5 = p^2 * p * p^2 := by ring
      _ ≤ p^2 * (2 * (p - 1)) * (2 * (p^2 - 1)) := by gcongr
      _ = 4 * (p^2 * (p - 1) * (p^2 - 1)) := by ring
  exact hmul.trans (Nat.mul_le_mul_left 4 (extremal_lower_prime p hp))

/-- A non-sharp real-power estimate for the size of the construction. -/
theorem rpow_five_thirds_bound (x : ℝ) (hx : 0 ≤ x) :
    (2 * x^3) ^ (5 / 3 : ℝ) ≤ 4 * x^5 := by
  have h2 : (2 : ℝ) ^ (5 / 3 : ℝ) ≤ 4 := by
    calc
      (2 : ℝ) ^ (5 / 3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have heq : (2 * x^3) ^ (5 / 3 : ℝ) = (2 : ℝ) ^ (5 / 3 : ℝ) * x^5 := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hx _)]
    rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx]
    norm_num
  rw [heq]
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hx _)

/-- A uniform positive `n^(5/3)` lower constant on each prime-based order. -/
theorem extremal_lower_prime_real (p : ℕ) (hp : p.Prime) :
    (1 / 16 : ℝ) * ((2 * p^2 * (p - 1) : ℕ) : ℝ) ^ (5 / 3 : ℝ) ≤
      (extremalNumber (2 * p^2 * (p - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
  have hnat : (p : ℝ)^5 ≤ 4 * (extremalNumber (2 * p^2 * (p - 1))
      (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
    exact_mod_cast prime_fifth_le_four_extremal p hp
  have hn : 2 * p^2 * (p - 1) ≤ 2 * p^3 := by
    calc
      2 * p^2 * (p - 1) ≤ 2 * p^2 * p := by gcongr; omega
      _ = 2 * p^3 := by ring
  have hn' : ((2 * p^2 * (p - 1) : ℕ) : ℝ) ≤ 2 * (p : ℝ)^3 := by
    exact_mod_cast hn
  have hpow := Real.rpow_le_rpow (show (0 : ℝ) ≤ ((2 * p^2 * (p - 1) : ℕ) : ℝ) by positivity)
    hn' (by norm_num : (0 : ℝ) ≤ 5 / 3)
  have hbound := rpow_five_thirds_bound (p : ℝ) (by positivity)
  linarith

/-- The lower-bound subsequence is unbounded. -/
theorem extremal_lower_unbounded (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N ≤ 2 * p^2 * (p - 1) ∧
      (1 / 16 : ℝ) * ((2 * p^2 * (p - 1) : ℕ) : ℝ) ^ (5 / 3 : ℝ) ≤
        (extremalNumber (2 * p^2 * (p - 1))
          (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p, hp, ?_, extremal_lower_prime_real p hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hp_sq : p ≤ p^2 := Nat.le_self_pow (by decide) p
  have hmul : p^2 ≤ p^2 * (p - 1) := by
    calc
      p^2 = p^2 * 1 := by simp
      _ ≤ p^2 * (p - 1) := Nat.mul_le_mul_left _ (by omega)
  have hmul2 : p^2 * (p - 1) ≤ 2 * p^2 * (p - 1) := by nlinarith
  omega

/-- The norm-graph lower subsequence rules out little-o of `n^(5/3)`. -/
theorem extremal_not_littleO :
    ¬ Asymptotics.IsLittleO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  intro h
  have hbound := h.bound (c := (1 / 32 : ℝ)) (by norm_num)
  rw [Filter.eventually_atTop] at hbound
  obtain ⟨N, hN⟩ := hbound
  obtain ⟨p, hp, hpN, hlow⟩ := extremal_lower_unbounded N
  have hpos : 0 < (((2 * p^2 * (p - 1) : ℕ) : ℝ) ^ (5 / 3 : ℝ)) := by
    apply Real.rpow_pos_of_pos
    have hp0 : 0 < p := hp.pos
    have hpm : 0 < p - 1 := by have := hp.two_le; omega
    exact_mod_cast (show 0 < 2 * p^2 * (p - 1) by positivity)
  have hhigh := hN (2 * p^2 * (p - 1)) hpN
  simp only [Real.norm_eq_abs] at hhigh
  rw [abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (extremalNumber (2 * p^2 * (p - 1))
        (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ)), abs_of_pos hpos] at hhigh
  linarith

/-- Every power upper bound for `K₃,₃` has exponent at least `5/3`. -/
theorem exponent_ge_five_thirds_of_isBigO (a : ℝ)
    (hbig : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (n : ℝ)^a)) : (5 / 3 : ℝ) ≤ a := by
  by_contra h
  have ha : a < (5 / 3 : ℝ) := lt_of_not_ge h
  exact extremal_not_littleO
    (hbig.trans_isLittleO (Erdos713C4Upper.natCast_rpow_isLittleO_of_lt ha))

/-- Together with the independently proved upper bound, this determines any
positive equivalent power for `K₃,₃`. -/
theorem power_exponent {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : a = 5 / 3 := by
  apply le_antisymm (Erdos713SixVertexK33.exponent_le_five_thirds hc heq)
  apply exponent_ge_five_thirds_of_isBigO
  exact heq.isBigO.trans (Asymptotics.isBigO_const_mul_self c (fun n : ℕ => (n : ℝ)^a) atTop)

/-- The Erdős 713 rationality conclusion for the `K₃,₃` forbidden graph. -/
theorem rationality {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have ha := power_exponent hc heq
  exact ⟨5 / 3, by norm_num [ha]⟩

end Erdos713SixVertexK33Lower
