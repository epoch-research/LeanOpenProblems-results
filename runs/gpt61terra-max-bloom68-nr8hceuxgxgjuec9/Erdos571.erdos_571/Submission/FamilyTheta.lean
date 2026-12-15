import Submission.RootedPowerLower
import Submission.TreeCountGraphCanonical
import Submission.LowerDensityCanonical

/-!
# Rational exponents for finite graph-distinct overlap families

For each `0 < a < b`, the forbidden family is the *actual* set of exact
unions of `p` distinct graph copies of the canonical balanced tree, sharing
its roots but otherwise allowed to overlap.  Its extremal number maximizes
edges over graphs avoiding **every** member.  The lower and upper bounds
below concern this same family; neither is a single-forbidden-graph upper
bound.  Arbitrary overlaps need not preserve bipartiteness, so we only assert
that the disjoint power is a bipartite member of the family.
-/

open Finset Filter Asymptotics
open E571CanonicalGraph E571CanonicalTree E571TreeCount

namespace E571FamilyTheta

/-- The nonroot set in the lower-bound construction has precisely the root
set used in the counting upper bound as its complement. -/
theorem canonical_nonroots_compl (a b : ℕ) :
    (nonroots a (b-a))ᶜ = roots a (b-a) := by
  rw [← roots_compl_nonroots a (b-a)]
  simp

/-- The exponent in the integral lower bound is the canonical exponent. -/
theorem canonical_exponent (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    (((2*b-a : ℕ) : ℝ) / b) = 2 - (a : ℝ)/b := by
  have hab' : a ≤ 2*b := by omega
  have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  rw [Nat.cast_sub hab', Nat.cast_mul]
  push_cast
  field_simp

/-- Every family member is an exact union of `p` injective copies, with
coincident roots, distinct vertex/edge signatures, no extra vertices or
edges, and at most `p * (b+1)` vertices. -/
theorem canonical_family_member_exact (a b : ℕ) (ha : 0 < a) (hab : a < b) (p : ℕ)
    (K : PackedGraphs (p * Fintype.card (Vertex a (b-a))))
    (hK : K ∈ graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p) :
    K.1.val ≤ p * (b+1) ∧
      ∃ fs : Fin p → (Vertex a (b-a) ↪ Fin K.1.val),
        Function.Injective (fun i => graphSignature (tree a b ha hab) (fs i)) ∧
        (∀ i j w, w ∈ roots a (b-a) → fs i w = fs j w) ∧
        (∀ x, ∃ i w, fs i w = x) ∧
        K.2 = overlapGraph (tree a b ha hab) fs := by
  refine ⟨?_, hK⟩
  have hsize := K.1.isLt
  have hcard := congrArg (fun n : ℕ => p * n) (tree_vertex_count a b ha hab)
  omega

/-- A positive fixed power of the canonical tree gives a finite, nonempty
family whose extremal number satisfies the integral lower bound.  The
specific disjoint-power member is bipartite; this says nothing about the
other overlap unions. -/
theorem canonical_family_integral_lower (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∃ p N : ℕ, 0 < p ∧
      (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p).Finite ∧
      (∃ K ∈ graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p,
        K.2.IsBipartite) ∧
      ∀ n ≥ N, n^(2*b-a) ≤ (2^b * (2^(b+1))^(2*b-a)) *
        (graphDistinctExtremalNumber (tree a b ha hab) (roots a (b-a)) p n)^b := by
  classical
  have hb : 0 < b := by omega
  have hU : (nonroots a (b-a)).Nonempty := by
    apply Finset.card_pos.mp
    simpa only [tree_nonroots_count] using ha
  have hsize : (nonroots a (b-a)).card < 2*b := by
    rw [tree_nonroots_count]
    omega
  have hcard : 1 < Fintype.card (Vertex a (b-a)) := by
    rw [tree_vertex_count a b ha hab]
    omega
  have : Nontrivial (Vertex a (b-a)) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hno : ∀ w : Vertex a (b-a), ∃ w', (tree a b ha hab).Adj w w' :=
    (tree_isTree a b ha hab).connected.preconnected.exists_adj_of_nontrivial
  have hbip : (tree a b ha hab).IsBipartite := (tree_isTree a b ha hab).isBipartite
  obtain ⟨p, N, hp, _, hN⟩ :=
    E571RootedPower.balanced_family_and_power_extremal_lower_exists_degree
      (tree a b ha hab) (nonroots a (b-a)) b (tree_balancedDensity a b ha hab)
      (tree_edge_count a b ha hab) hb hsize hU hno hbip
  refine ⟨p, N, hp, graphDistinctFamily_finite _ _ _, ?_, ?_⟩
  · refine ⟨E571RootedPower.packed (tree a b ha hab) (nonroots a (b-a)) p hp, ?_, ?_⟩
    · rw [← canonical_nonroots_compl a b]
      exact E571RootedPower.packed_mem_graphDistinctFamily _ _ p hp (Or.inr hU)
    · exact E571RootedPower.packed_bipartite _ _ p hp hbip
  · intro n hn
    simpa only [tree_nonroots_count, canonical_nonroots_compl] using (hN n hn).1

/-- For every positive `a < b`, one fixed positive power yields the finite
family exponent `2-a/b`.  The integral lower estimate, actual finiteness,
and existence of a bipartite member are retained in the conclusion. -/
theorem canonical_family_theta (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∃ p N : ℕ, 0 < p ∧
      (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p).Finite ∧
      (∃ K ∈ graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p,
        K.2.IsBipartite) ∧
      (∀ n ≥ N, n^(2*b-a) ≤ (2^b * (2^(b+1))^(2*b-a)) *
        (graphDistinctExtremalNumber (tree a b ha hab) (roots a (b-a)) p n)^b) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (graphDistinctExtremalNumber (tree a b ha hab)
          (roots a (b-a)) p n : ℝ))
        (fun n : ℕ => (n : ℝ)^(2 - (a : ℝ)/b)) := by
  obtain ⟨p, N, hp, hfinite, hmember, hN⟩ := canonical_family_integral_lower a b ha hab
  let e := 2*b-a
  let C := 2^b * (2^(b+1))^e
  have hb : 0 < b := by omega
  have hC : 0 < C := by dsimp [C]; positivity
  have hpow : (fun n : ℕ => (n : ℝ)^(2 - (a : ℝ)/b)) =O[atTop]
      (fun n : ℕ => (graphDistinctExtremalNumber (tree a b ha hab)
        (roots a (b-a)) p n : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hpoly : n^e ≤ C *
        (graphDistinctExtremalNumber (tree a b ha hab) (roots a (b-a)) p n)^b := hN n hn
    have hreal := E571LowerDensity.rpow_le_of_integral_power_bound n
      (graphDistinctExtremalNumber (tree a b ha hab) (roots a (b-a)) p n) b e C hb hC hpoly
    rw [show (e : ℝ)/b = 2 - (a : ℝ)/b from canonical_exponent a b ha hab] at hreal
    have hnnonneg : (0 : ℝ) ≤ (n : ℝ)^(2 - (a : ℝ)/b) :=
      Real.rpow_nonneg (by positivity) _
    have henonneg : (0 : ℝ) ≤
        (graphDistinctExtremalNumber (tree a b ha hab) (roots a (b-a)) p n : ℝ) :=
      Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnnonneg, abs_of_nonneg henonneg] using hreal
  exact ⟨p, N, hp, hfinite, hmember, hN,
    ⟨canonical_graphDistinctExtremalNumber_isBigO_of_pos a b ha hab p hp, hpow⟩⟩

/-- Finite-family Bukh–Conlon rational-exponent theorem on `(1,2)`.
The parameters are fixed before `n` varies, and the forbidden family is
exactly `graphDistinctFamily` of the canonical tree with its canonical roots.
No assertion is made that all its members are bipartite or that one member
has the same extremal upper bound. -/
theorem rational_family_theta (α : ℚ) (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∃ (a b : ℕ) (ha : 0 < a) (hab : a < b) (p : ℕ),
      0 < p ∧ 2 - (a : ℚ)/b = α ∧
      (graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p).Finite ∧
      (∃ K ∈ graphDistinctFamily (tree a b ha hab) (roots a (b-a)) p,
        K.2.IsBipartite) ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (graphDistinctExtremalNumber (tree a b ha hab)
          (roots a (b-a)) p n : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ)) := by
  obtain ⟨a, b, ha, hab, hα⟩ := rational_parameters α hα₁ hα₂
  obtain ⟨p, _, hp, hfinite, hmember, _, htheta⟩ := canonical_family_theta a b ha hab
  have hαR : (2 : ℝ) - (a : ℝ)/(b : ℝ) = (α : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      congrArg (fun z : ℚ => (z : ℝ)) hα
  exact ⟨a, b, ha, hab, p, hp, hα, hfinite, hmember, hαR ▸ htheta⟩

end E571FamilyTheta
