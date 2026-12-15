import Submission.WengerPentagon
import Submission.SquareLower

/-!
# An all-n C₁₀ lower bound from the five-coordinate Wenger graph

Bertrand's postulate supplies a prime comparable with the fifth root of `n`.
The checked `C₁₀`-free finite-field graph is then embedded in `Fin n`, padding
with isolated vertices.  This file formalizes the lower bound only; the
Bondy–Simonovits matching upper bound is not assumed or formalized here.
-/

open Finset Asymptotics Filter

namespace E571WengerPentagonLower

abbrev C10 : SimpleGraph (Fin 10) := SimpleGraph.cycleGraph 10

lemma C10_no_isolated : ∀ a : Fin 10, ∃ b, C10.Adj a b := by decide

/-- The prime-field graph fits in any `n ≥ 2p⁵` and contributes `p⁶` edges. -/
theorem prime_sixth_le_extremal (p n : ℕ) (hp : p.Prime) (hn : 2*p^5 ≤ n) :
    p^6 ≤ SimpleGraph.extremalNumber n C10 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (E571WengerPentagon.Vertices (ZMod p)) ≤ n := by
    simpa only [E571WengerPentagon.card_vertices, ZMod.card] using hn
  have h := E571SquareLower.edge_le_extremal_of_card_le C10_no_isolated
    (E571WengerPentagon.incidenceGraph_decagon_free (ZMod p)) hcard
  simpa only [E571WengerPentagon.card_edges, ZMod.card] using h

/-- A prime whose fifth power is comparable to `n` and whose graph fits. -/
theorem exists_comparable_prime (n : ℕ) (hn : 64 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2*p^5 ≤ n ∧ n ≤ 64*p^5 := by
  let k := Nat.nthRoot 5 (n / 64)
  have hkdiv : 1 ≤ n / 64 := Nat.div_pos hn (by decide)
  have hk : 0 < k := by
    have : 1 ≤ k := (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr (by simpa using hkdiv)
    omega
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hklo : k ^ 5 ≤ n / 64 := Nat.pow_nthRoot_le (Or.inl (by decide : 5 ≠ 0))
  have hkhi : n / 64 < (k + 1) ^ 5 := Nat.lt_pow_nthRoot_add_one (by decide : 5 ≠ 0) (n / 64)
  have hdivlo := Nat.mul_div_le n 64
  have hdivhi := Nat.div_add_mod n 64
  have hmod := Nat.mod_lt n (by decide : 0 < 64)
  have hp5 : p ^ 5 ≤ (2 * k) ^ 5 := Nat.pow_le_pow_left hpk 5
  have hk5 : (k + 1) ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left (by omega : k + 1 ≤ p) 5
  refine ⟨p, hp, ?_, ?_⟩ <;> nlinarith

/-- Polynomial form of the exact-exponent lower bound. -/
theorem sixth_le_fifth_extremal (n : ℕ) (hn : 64 ≤ n) :
    n^6 ≤ 1099511627776 * (SimpleGraph.extremalNumber n C10)^5 := by
  obtain ⟨p, hp, hsmall, hlarge⟩ := exists_comparable_prime n hn
  have hedges := prime_sixth_le_extremal p n hp hsmall
  calc
    n^6 ≤ (64*p^5)^6 := Nat.pow_le_pow_left hlarge 6
    _ = 68719476736 * (p^6)^5 := by ring
    _ ≤ 1099511627776 * (SimpleGraph.extremalNumber n C10)^5 := by
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hedges 5)

/-- Explicit constant-factor lower bound at exponent `6/5`. -/
theorem rpow_le_extremal (n : ℕ) (hn : 64 ≤ n) :
    (n : ℝ) ^ ((6 : ℝ) / 5) ≤ 256 * (SimpleGraph.extremalNumber n C10 : ℝ) := by
  have hpoly : (n : ℝ)^6 ≤ 1099511627776 * (SimpleGraph.extremalNumber n C10 : ℝ)^5 := by
    exact_mod_cast sixth_le_fifth_extremal n hn
  have hrpow : ((n : ℝ) ^ ((6 : ℝ) / 5))^5 = (n : ℝ)^6 := by
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n) (6/5) 5]
    norm_num [Real.rpow_natCast]
  have hx : 0 ≤ (n : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_nonneg (by positivity) _
  have he : 0 ≤ (SimpleGraph.extremalNumber n C10 : ℝ) := by positivity
  apply (pow_le_pow_iff_left₀ hx (show 0 ≤ 256 * (SimpleGraph.extremalNumber n C10 : ℝ) by positivity)
    (by decide : 5 ≠ 0)).mp
  rw [hrpow]
  nlinarith [pow_nonneg he 5]

theorem rpow_six_fifths_isBigO :
    (fun n : ℕ => (n : ℝ) ^ ((6 : ℝ) / 5)) =O[atTop]
      (fun n : ℕ => (SimpleGraph.extremalNumber n C10 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 256 ?_
  filter_upwards [Filter.eventually_ge_atTop 64] with n hn
  have hx : (0 : ℝ) ≤ (n : ℝ) ^ ((6 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have he : (0 : ℝ) ≤ (SimpleGraph.extremalNumber n C10 : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg he] using rpow_le_extremal n hn

open Classical in
/-- For every large `n` a single `n`-vertex bipartite `C₁₀`-free graph has
    the polynomial form of the desired `n^(6/5)` edge count. -/
theorem exists_dense_decagon_free_graph (n : ℕ) (hn : 64 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ C10.Free G ∧
      n^6 ≤ 1099511627776 * (#G.edgeFinset)^5 := by
  classical
  obtain ⟨p, hp, hsmall, hlarge⟩ := exists_comparable_prime n hn
  let : Fact p.Prime := ⟨hp⟩
  let I := E571WengerPentagon.incidenceGraph (ZMod p)
  have hcard : Fintype.card (E571WengerPentagon.Vertices (ZMod p)) ≤ n := by
    simpa only [E571WengerPentagon.card_vertices, ZMod.card] using hsmall
  let e : E571WengerPentagon.Vertices (ZMod p) ↪ Fin n :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  let G : SimpleGraph (Fin n) := I.map e
  have hb : G.IsBipartite := (E571WengerPentagon.incidenceGraph_isBipartite (ZMod p)).map e
  have hf : C10.Free G := E571SquareLower.free_map_of_no_isolated C10_no_isolated
    (E571WengerPentagon.incidenceGraph_decagon_free (ZMod p)) e
  have hedges : Nat.card G.edgeSet = p^6 := by
    have hx := SimpleGraph.card_edgeFinset_map e I
    have hy := E571WengerPentagon.card_edges (ZMod p)
    rw [ZMod.card] at hy
    simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hx hy
    exact hx.trans hy
  refine ⟨G, hb, hf, ?_⟩
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, hedges]
  calc
    n^6 ≤ (64*p^5)^6 := Nat.pow_le_pow_left hlarge 6
    _ = 68719476736 * (p^6)^5 := by ring
    _ ≤ 1099511627776 * (p^6)^5 := Nat.mul_le_mul_right _ (by decide)

#print axioms E571WengerPentagonLower.prime_sixth_le_extremal
#print axioms E571WengerPentagonLower.rpow_six_fifths_isBigO
#print axioms E571WengerPentagonLower.exists_dense_decagon_free_graph

end E571WengerPentagonLower
