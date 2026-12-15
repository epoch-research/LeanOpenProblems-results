import Submission.LowerDensityPower
import Submission.CanonicalTree
import Submission.Linear

/-!
# Canonical examples and conversion of the integral lower bound

This file specializes the preceding lower construction to the explicit
balanced rooted trees with `a < b`, and converts the polynomial inequality
to a real-power lower bound. No upper bound is asserted.
-/

open Finset Filter Asymptotics
open scoped Classical
open E571CanonicalGraph E571CanonicalTree

namespace E571LowerDensity

/-- Convert the all-integral padding inequality to a real exponent. A
possibly non-optimal but explicit constant `C` is used. -/
theorem rpow_le_of_integral_power_bound (n E b e C : ℕ)
    (hb : 0 < b) (hC : 0 < C) (hbound : n^e ≤ C * E^b) :
    (n : ℝ)^((e : ℝ) / b) ≤ (C : ℝ) * E := by
  have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hexp : ((e : ℝ) / b) * b = e := by field_simp
  have hpow : ((n : ℝ)^((e : ℝ) / b))^b = (n : ℝ)^e := by
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n) ((e : ℝ)/b) b]
    rw [hexp, Real.rpow_natCast]
  have hboundR : (n : ℝ)^e ≤ (C : ℝ) * (E : ℝ)^b := by exact_mod_cast hbound
  have hCpow : (C : ℝ) ≤ (C : ℝ)^b := by
    exact_mod_cast Nat.le_self_pow (show b ≠ 0 by omega) C
  have hnonneg : (0 : ℝ) ≤ (E : ℝ)^b := by positivity
  have hright : (C : ℝ) * (E : ℝ)^b ≤ ((C : ℝ) * E)^b := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hCpow hnonneg
  have hx : (0 : ℝ) ≤ (n : ℝ)^((e : ℝ)/b) := Real.rpow_nonneg (by positivity) _
  have hy : (0 : ℝ) ≤ (C : ℝ) * E := by positivity
  apply (pow_le_pow_iff_left₀ hx hy (show b ≠ 0 by omega)).mp
  rw [hpow]
  exact hboundR.trans hright

/-- The canonical path-with-root-leaves tree supplies a concrete bipartite
fixed power with the integral lower exponent `2-a/b`. The power is fixed
before `n` varies. -/
theorem canonical_tree_power_lower (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∃ p N : ℕ, 0 < p ∧
      (standardPowerGraph (tree a b ha hab) (nonroots a (b-a)) p).IsBipartite ∧
      ∀ n ≥ N,
        n^(2*b-a) ≤ (2^b * (2^(b+1))^(2*b-a)) *
          (SimpleGraph.extremalNumber n
            (standardPowerGraph (tree a b ha hab) (nonroots a (b-a)) p))^b := by
  classical
  have hbpos : 0 < b := by omega
  have hU : (nonroots a (b-a)).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [tree_nonroots_count] using ha
  have hsize : (nonroots a (b-a)).card < 2*b := by
    rw [tree_nonroots_count]
    omega
  have hcard : 1 < Fintype.card (Vertex a (b-a)) := by
    rw [tree_vertex_count a b ha hab]
    omega
  letI : Nontrivial (Vertex a (b-a)) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hno : ∀ w : Vertex a (b-a), ∃ w', (tree a b ha hab).Adj w w' :=
    (tree_isTree a b ha hab).connected.preconnected.exists_adj_of_nontrivial
  obtain ⟨p, N, hp, hN⟩ := balanced_power_extremal_lower_exists_degree
    (tree a b ha hab) (nonroots a (b-a)) b (tree_balancedDensity a b ha hab)
    (tree_edge_count a b ha hab) hbpos hsize hU hno
  refine ⟨p, N, hp, standardPowerGraph_bipartite _ _ _ (tree_isTree a b ha hab).isBipartite, ?_⟩
  intro n hn
  simpa only [tree_nonroots_count] using hN n hn

/-- For every rational `1 < α < 2`, one fixed finite bipartite graph has
extremal number `Ω(n^α)`. This is explicitly a lower bound, not a matching
upper bound. The graph is the standard power of the canonical balanced tree. -/
theorem rational_bipartite_extremal_lower (α : ℚ) (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧
      (fun n : ℕ => (n : ℝ)^(α : ℝ)) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ)) := by
  classical
  obtain ⟨a, b, ha, hab, hα⟩ := rational_parameters α hα₁ hα₂
  obtain ⟨p, N, hp, hbip, hN⟩ := canonical_tree_power_lower a b ha hab
  let T := tree a b ha hab
  let U := nonroots a (b-a)
  let P := standardPowerGraph T U p
  let m := Fintype.card (StandardPowerVertex U p)
  let ι : StandardPowerVertex U p ≃ Fin m := Fintype.equivFin _
  let H : SimpleGraph (Fin m) := P.map ι.toEmbedding
  have hH : H.IsBipartite := hbip.map ι.toEmbedding
  have hiso : P ≃g H := SimpleGraph.Iso.map ι P
  have hex (n : ℕ) : SimpleGraph.extremalNumber n P = SimpleGraph.extremalNumber n H :=
    SimpleGraph.extremalNumber_congr rfl hiso
  let e := 2*b-a
  let C := 2^b * (2^(b+1))^e
  have hC : 0 < C := by dsimp [C]; positivity
  have hb : 0 < b := by omega
  have hαR : (e : ℝ)/(b : ℝ) = (α : ℝ) := by
    have hαR' : (2 : ℝ) - (a : ℝ)/(b : ℝ) = (α : ℝ) := by
      simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
        congrArg (fun z : ℚ => (z : ℝ)) hα
    have hle : a ≤ 2*b := by omega
    dsimp [e]
    rw [Nat.cast_sub hle, Nat.cast_mul]
    push_cast
    rw [← hαR']
    have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    field_simp
  refine ⟨m, H, hH, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hpoly : n^e ≤ C * (SimpleGraph.extremalNumber n H)^b := by
    rw [← hex n]
    exact hN n hn
  have hreal := rpow_le_of_integral_power_bound n (SimpleGraph.extremalNumber n H) b e C hb hC hpoly
  rw [hαR] at hreal
  have hnnonneg : (0 : ℝ) ≤ (n : ℝ)^(α : ℝ) := Real.rpow_nonneg (by positivity) _
  have henonneg : (0 : ℝ) ≤ SimpleGraph.extremalNumber n H := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hnnonneg, abs_of_nonneg henonneg] using hreal

/-- The lower-bound half of the rational-exponent statement on the whole
interval `[1,2)`. The endpoint `1` uses the already-checked matching/path
witness; the open interval uses the finite-field rooted-power construction.
No matching upper bound is claimed here. -/
theorem rational_bipartite_extremal_lower_closed (α : ℚ) (hα₁ : 1 ≤ α) (hα₂ : α < 2) :
    ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), H.IsBipartite ∧
      (fun n : ℕ => (n : ℝ)^(α : ℝ)) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n H : ℝ)) := by
  rcases lt_or_eq_of_le hα₁ with hlt | heq
  · exact rational_bipartite_extremal_lower α hlt hα₂
  · subst α
    refine ⟨3, LinearWitness.H, LinearWitness.H_bipartite, ?_⟩
    simpa using LinearWitness.linear_theta.2

#print axioms rpow_le_of_integral_power_bound
#print axioms canonical_tree_power_lower
#print axioms rational_bipartite_extremal_lower
#print axioms rational_bipartite_extremal_lower_closed

end E571LowerDensity
