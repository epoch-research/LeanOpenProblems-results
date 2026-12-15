import Submission.Hex

/-! ## A hexagon-free incidence graph of order `2p³` and size `p⁴` -/

open Finset Filter SimpleGraph Asymptotics

namespace Erdos713
namespace HexLower

variable {K : Type*} [Field K]

/-- A point `(x,y,z)` on the curve indexed by `(a,b,c)`. -/
def Inc (p l : K × K × K) : Prop :=
  p.2.1 + l.2.1 = p.1 * l.1 ∧ p.2.2 + l.2.2 = p.1 ^ 2 * l.1

def graph (K : Type*) [Field K] : SimpleGraph ((K × K × K) ⊕ (K × K × K)) where
  Adj u v := match u, v with
    | .inl p, .inr l => Inc p l
    | .inr l, .inl p => Inc p l
    | _, _ => False
  symm := by constructor; rintro (p|p) (l|l) h <;> exact h
  loopless := by constructor; rintro (p|p) h <;> exact h

lemma point_ne {p q l : K × K × K} (hpl : Inc p l) (hql : Inc q l) (hpq : p ≠ q) :
    p.1 ≠ q.1 := by
  intro h
  obtain ⟨hy, hz⟩ := hpl
  rw [h, ← hql.1] at hy
  rw [h, ← hql.2] at hz
  exact hpq (Prod.ext h (Prod.ext (add_right_cancel hy) (add_right_cancel hz)))

lemma slope_ne {p l n : K × K × K} (hpl : Inc p l) (hpn : Inc p n) (hln : l ≠ n) :
    l.1 ≠ n.1 := by
  intro h
  obtain ⟨hb, hc⟩ := hpl
  rw [h, ← hpn.1] at hb
  rw [h, ← hpn.2] at hc
  exact hln (Prod.ext h (Prod.ext (add_left_cancel hb) (add_left_cancel hc)))

/-- Eliminate two of the three slope differences in the Vandermonde system
by taking the combination corresponding to `(X - x_q)(X - x_r)`. -/
lemma no_triangle {p q r l m n : K × K × K}
    (hpl : Inc p l) (hql : Inc q l) (hqm : Inc q m)
    (hrm : Inc r m) (hrn : Inc r n) (hpn : Inc p n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hln : l ≠ n) : False := by
  have h : (p.1 - q.1) * (p.1 - r.1) * (l.1 - n.1) = 0 := by
    linear_combination
      (q.1 + r.1) * (hpl.1 - hql.1 + hqm.1 - hrm.1 + hrn.1 - hpn.1) -
      (hpl.2 - hql.2 + hqm.2 - hrm.2 + hrn.2 - hpn.2)
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (point_ne hpl hql hpq))
    (sub_ne_zero.mpr (point_ne hpn hrn hpr))) (sub_ne_zero.mpr (slope_ne hpl hpn hln)) h

lemma no_cycle {p q r l m n : (K × K × K) ⊕ (K × K × K)}
    (hpl : (graph K).Adj p l) (hql : (graph K).Adj q l) (hqm : (graph K).Adj q m)
    (hrm : (graph K).Adj r m) (hrn : (graph K).Adj r n) (hpn : (graph K).Adj p n)
    (hpq : p ≠ q) (hpr : p ≠ r) (hlm : l ≠ m) (hln : l ≠ n) : False := by
  cases p <;> cases l <;> try exact hpl
  all_goals cases q <;> try exact hql
  all_goals cases m <;> try exact hqm
  all_goals cases r <;> try exact hrm
  all_goals cases n <;> try exact hrn
  · exact no_triangle hpl hql hqm hrm hrn hpn (fun h => hpq (congrArg Sum.inl h))
      (fun h => hpr (congrArg Sum.inl h)) (fun h => hln (congrArg Sum.inr h))
  · exact no_triangle hpl hpn hrn hrm hqm hql (fun h => hln (congrArg Sum.inl h))
      (fun h => hlm (congrArg Sum.inl h)) (fun h => hpq (congrArg Sum.inr h))

lemma free (K : Type*) [Field K] : hexGraph.Free (graph K) := by
  rintro ⟨f⟩
  have he (i j : Fin 3) (h : i ≠ j) : (graph K).Adj (f (.inl i)) (f (.inr j)) :=
    f.toHom.map_adj ((hex_edge i j).mpr h)
  refine no_cycle (he 0 2 (by decide)) (he 1 2 (by decide)) (he 1 0 (by decide))
    (he 2 0 (by decide)) (he 2 1 (by decide)) (he 0 1 (by decide)) ?_ ?_ ?_ ?_
  all_goals exact f.injective.ne (by decide)

open scoped Classical in
/-- On either side, the first coordinate parametrizes the neighbors bijectively. -/
lemma degree [Fintype K] (v : (K × K × K) ⊕ (K × K × K)) :
    (graph K).degree v = Fintype.card K := by
  rw [← card_neighborSet_eq_degree]
  refine Fintype.card_congr (Equiv.ofBijective (fun w => Sum.elim Prod.fst Prod.fst w.val) ?_)
  constructor
  · rintro ⟨u, hu⟩ ⟨w, hw⟩ h
    apply Subtype.ext
    cases v <;> cases u <;> cases w <;> try exact False.elim hu
    all_goals try exact False.elim hw
    · by_contra hne
      exact slope_ne hu hw (fun he => hne (congrArg Sum.inr he)) h
    · by_contra hne
      exact point_ne hu hw (fun he => hne (congrArg Sum.inl he)) h
  · intro t
    cases v with
    | inl p =>
      refine ⟨⟨.inr (t, p.1 * t - p.2.1, p.1 ^ 2 * t - p.2.2), ⟨?_, ?_⟩⟩, rfl⟩ <;> simp
    | inr l =>
      refine ⟨⟨.inl (t, t * l.1 - l.2.1, t ^ 2 * l.1 - l.2.2), ⟨?_, ?_⟩⟩, rfl⟩ <;> simp

lemma card_vertices (K : Type*) [Fintype K] :
    Fintype.card ((K × K × K) ⊕ (K × K × K)) = 2 * Fintype.card K ^ 3 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  ring

open scoped Classical in
lemma card_edges (K : Type*) [Field K] [Fintype K] :
    #(graph K).edgeFinset = Fintype.card K ^ 4 := by
  have h := (graph K).sum_degrees_eq_twice_card_edges
  simp_rw [degree, sum_const, card_univ, smul_eq_mul, card_vertices] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) (h.symm.trans (by ring))

lemma bound_field (K : Type*) [Field K] [Fintype K] :
    Fintype.card K ^ 4 ≤ extremalNumber (2 * Fintype.card K ^ 3) hexGraph := by
  classical
  have h := card_edgeFinset_le_extremalNumber (free K)
  rwa [card_edges, card_vertices] at h

end HexLower

/-- Compare the growth rates along the orders `2p³`, for primes `p`. -/
theorem lower_exponent_hex {q : ℕ} {H : SimpleGraph (Fin q)} {c α : ℝ}
    (h : hexGraph ⊑ H) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ)^α)) :
    4 ≤ α * 3 := by
  suffices (4 : ℝ) ≤ α * ((3 : ℕ) : ℝ) by simpa
  apply lower_of_monomial hc hf (C := 1/16) (by norm_num)
  rw [frequently_atTop]
  intro N
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes N
  have hn : N ≤ p ^ 3 := hp.trans (Nat.le_self_pow (by decide) _)
  refine ⟨2 * p ^ 3, by omega, ?_⟩
  let : Fact p.Prime := ⟨hprime⟩
  have he := HexLower.bound_field (ZMod p)
  rw [ZMod.card] at he
  have he' := he.trans (h.extremalNumber_le (n := 2 * p ^ 3))
  have he'' : ((p : ℝ) ^ 4) ^ 3 ≤ (extremalNumber (2 * p ^ 3) H : ℝ) ^ 3 := by
    exact_mod_cast Nat.pow_le_pow_left he' 3
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  linarith

end Erdos713
