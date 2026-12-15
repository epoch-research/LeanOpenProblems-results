import Submission.SixVertexK33Upper

/-!
# An elementary Kővári–Sós–Turán upper bound for `K₃,ₜ`

We reuse the ordered-triple common-neighbour count from the `K₃,₃` case.
For three distinct vertices, `K₃,ₜ`-freeness bounds the number of common
neighbours by `t - 1`.  The three possible equalities between the vertices
account for at most `3n³` further terms.  The power-mean inequality then gives
`8e³ ≤ (t - 1 + 3)n⁵` for every finite host graph.

Copies are ordinary (not necessarily induced).  All statements include `t = 0`
and `n = 0`; in particular, the extremal-number proof also handles the empty
family of free graphs.  This file is independent of `Submission.Spec`.
-/

open SimpleGraph Filter Asymptotics
open scoped BigOperators

namespace Erdos713SevenVertexK3t

/-- Mathlib's complete bipartite graph with parts of sizes `3` and `t`. -/
abbrev K3t (t : ℕ) := completeBipartiteGraph (Fin 3) (Fin t)

open scoped Classical in
/-- Distinct vertices in a `K₃,ₜ`-free graph have strictly fewer than `t`
common neighbours.  For `t = 0` this says that there are no three distinct
vertices in such a graph. -/
theorem common3_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (hfree : (K3t t).Free G) {u v w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (Erdos713SixVertexK33.common3 G u v w).card < t := by
  classical
  by_contra hn
  have hlarge : t ≤ (Erdos713SixVertexK33.common3 G u v w).card := Nat.le_of_not_gt hn
  obtain ⟨right, hsub, hcard⟩ := Finset.exists_subset_card_eq hlarge
  apply hfree
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨{u, v, w}, right, ?_, ?_, ?_⟩
  · simp [huv, huw, hvw]
  · simpa using hcard
  · intro x hx y hy
    have hY := (Erdos713SixVertexK33.mem_common3 G).mp (hsub hy)
    have hx' : x = u ∨ x = v ∨ x = w := by simpa using hx
    rcases hx' with rfl | rfl | rfl
    · exact hY.1
    · exact hY.2.1
    · exact hY.2.2

open scoped Classical in
/-- The sum of cubed degrees is bounded by `(t - 1 + 3)n³`.  The `3n³`
term covers ordered triples with repeated entries. -/
theorem sum_degree_cube_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (hfree : (K3t t).Free G) :
    (∑ x : V, (G.degree x)^3) ≤ (t - 1 + 3) * (Fintype.card V)^3 := by
  classical
  let n := Fintype.card V
  have hpoint (u v w : V) : (Erdos713SixVertexK33.common3 G u v w).card ≤
      (t - 1) + (if u = v then n else 0) + (if u = w then n else 0) +
        (if v = w then n else 0) := by
    have htriv : (Erdos713SixVertexK33.common3 G u v w).card ≤ n := Finset.card_le_univ _
    by_cases huv : u = v
    · simp only [if_pos huv]
      omega
    · by_cases huw : u = w
      · simp only [if_neg huv, if_pos huw]
        omega
      · by_cases hvw : v = w
        · simp only [if_neg huv, if_neg huw, if_pos hvw]
          omega
        · have hsmall := common3_card_lt G t hfree huv huw hvw
          simp only [if_neg huv, if_neg huw, if_neg hvw]
          omega
  rw [← Erdos713SixVertexK33.sum_common3_eq_sum_degree_cube G]
  change (∑ u : V, ∑ v : V, ∑ w : V,
    (Erdos713SixVertexK33.common3 G u v w).card) ≤ (t - 1 + 3) * n^3
  calc
    _ ≤ ∑ u : V, ∑ v : V, ∑ w : V,
          ((t - 1) + (if u = v then n else 0) + (if u = w then n else 0) +
            (if v = w then n else 0)) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      exact Finset.sum_le_sum (fun w _ => hpoint u v w)
    _ = (t - 1 + 3) * n^3 := by
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq,
        n, pow_succ, mul_add, mul_comm, mul_assoc]
      ring

open scoped Classical in
/-- If a finite graph with `n` vertices and `e` edges is `K₃,ₜ`-free, then
`8e³ ≤ (t - 1 + 3)n⁵`. -/
theorem K3t_free_edge_cube_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (hfree : (K3t t).Free G) :
    8 * G.edgeFinset.card^3 ≤ (t - 1 + 3) * (Fintype.card V)^5 := by
  classical
  have hjensen : (∑ x : V, G.degree x)^3 ≤
      (Fintype.card V)^2 * ∑ x : V, (G.degree x)^3 := by
    simpa using (pow_sum_le_card_mul_sum_pow
      (s := Finset.univ) (f := fun x : V => G.degree x) (by intros; omega) 2)
  rw [G.sum_degrees_eq_twice_card_edges] at hjensen
  calc
    8 * G.edgeFinset.card^3 = (2 * G.edgeFinset.card)^3 := by ring
    _ ≤ (Fintype.card V)^2 * ∑ x : V, (G.degree x)^3 := hjensen
    _ ≤ (Fintype.card V)^2 * ((t - 1 + 3) * (Fintype.card V)^3) := by
      gcongr
      exact sum_degree_cube_le G t hfree
    _ = (t - 1 + 3) * (Fintype.card V)^5 := by ring

open scoped Classical in
/-- The cubic edge bound for the extremal number, for all `n` and `t`.
Mathlib defines the extremal number of an empty family as zero. -/
theorem extremal_K3t_cube_le (n t : ℕ) :
    8 * (extremalNumber n (K3t t))^3 ≤ (t - 1 + 3) * n^5 := by
  classical
  have hmono : Monotone (fun m : ℕ => 8 * m^3) := by
    intro a b hab
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hab 3)
  unfold extremalNumber
  change (fun m : ℕ => 8 * m^3)
    (Finset.sup {G : SimpleGraph (Fin n) | (K3t t).Free G}
      (fun G => G.edgeFinset.card)) ≤ _
  calc
    _ = Finset.sup {G : SimpleGraph (Fin n) | (K3t t).Free G}
          (fun G => 8 * G.edgeFinset.card^3) :=
      Finset.apply_sup_eq_sup_comp_of_linearOrder (fun m : ℕ => 8 * m^3) hmono (by simp)
    _ ≤ _ := by
      apply Finset.sup_le
      intro G hG
      have hfree : (K3t t).Free G := by simpa using hG
      simpa only [Fintype.card_fin] using K3t_free_edge_cube_le G t hfree

open scoped Classical in
/-- In particular, the unscaled cubic bound holds with the natural constant
`t - 1 + 3`, depending only on `t`. -/
theorem extremal_K3t_cube_unscaled_le (n t : ℕ) :
    (extremalNumber n (K3t t))^3 ≤ (t - 1 + 3) * n^5 := by
  have h := extremal_K3t_cube_le n t
  have hscale : (extremalNumber n (K3t t))^3 ≤
      8 * (extremalNumber n (K3t t))^3 := by omega
  exact hscale.trans h

open scoped Classical in
/-- The same cubic inequality holds when the forbidden graph is any ordinary
subgraph of `K₃,ₜ`. -/
theorem extremal_subgraph_K3t_cube_le {W : Type*} (H : SimpleGraph W) (n t : ℕ)
    (hsub : H ⊑ K3t t) :
    8 * (extremalNumber n H)^3 ≤ (t - 1 + 3) * n^5 := by
  have hmono : extremalNumber n H ≤ extremalNumber n (K3t t) := hsub.extremalNumber_le
  calc
    8 * (extremalNumber n H)^3 ≤ 8 * (extremalNumber n (K3t t))^3 := by gcongr
    _ ≤ (t - 1 + 3) * n^5 := extremal_K3t_cube_le n t

open scoped Classical in
/-- The real-valued bound, with an explicit cube-root coefficient, valid for
all `n` and `t` and for every graph contained in `K₃,ₜ`. -/
theorem extremal_subgraph_K3t_le_rpow {W : Type*} (H : SimpleGraph W) (n t : ℕ)
    (hsub : H ⊑ K3t t) :
    (extremalNumber n H : ℝ) ≤
      (((t - 1 + 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2) * (n : ℝ) ^ (5 / 3 : ℝ) := by
  have hreal : (8 : ℝ) * (extremalNumber n H : ℝ)^3 ≤
      ((t - 1 + 3 : ℕ) : ℝ) * (n : ℝ)^5 := by
    exact_mod_cast extremal_subgraph_K3t_cube_le H n t hsub
  have hpower : ((n : ℝ) ^ (5 / 3 : ℝ))^3 = (n : ℝ)^5 := by
    calc
      ((n : ℝ) ^ (5 / 3 : ℝ))^3 = ((n : ℝ) ^ (5 / 3 : ℝ)) ^ (3 : ℝ) :=
        (Real.rpow_natCast _ 3).symm
      _ = (n : ℝ) ^ ((5 / 3 : ℝ) * (3 : ℝ)) :=
        (Real.rpow_mul (by positivity) _ _).symm
      _ = (n : ℝ)^5 := by norm_num [Real.rpow_natCast]
  have hcoef : (((t - 1 + 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ))^3 =
      ((t - 1 + 3 : ℕ) : ℝ) := by
    calc
      (((t - 1 + 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ))^3 =
          (((t - 1 + 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
        (Real.rpow_natCast _ 3).symm
      _ = ((t - 1 + 3 : ℕ) : ℝ) ^ ((1 / 3 : ℝ) * (3 : ℝ)) :=
        (Real.rpow_mul (by positivity) _ _).symm
      _ = ((t - 1 + 3 : ℕ) : ℝ) := by norm_num
  have hcub : ((2 : ℝ) * (extremalNumber n H : ℝ))^3 ≤
      (((t - 1 + 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (5 / 3 : ℝ))^3 := by
    rw [mul_pow, mul_pow, hcoef, hpower]
    nlinarith [hreal]
  have hroot := (pow_le_pow_iff_left₀ (by positivity)
    (by positivity : 0 ≤ ((t - 1 + 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) *
      (n : ℝ) ^ (5 / 3 : ℝ)) (by norm_num : 3 ≠ 0)).mp hcub
  nlinarith

open scoped Classical in
/-- An explicit real bound for `K₃,ₜ` itself. -/
theorem extremal_K3t_le_rpow (n t : ℕ) :
    (extremalNumber n (K3t t) : ℝ) ≤
      (((t - 1 + 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2) * (n : ℝ) ^ (5 / 3 : ℝ) :=
  extremal_subgraph_K3t_le_rpow (K3t t) n t (SimpleGraph.IsContained.refl _)

open scoped Classical in
/-- Every fixed graph contained in `K₃,ₜ` has extremal number `O(n^(5/3))`. -/
theorem extremal_subgraph_K3t_isBigO {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hsub : H ⊑ K3t t) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (((t - 1 + 3 : ℕ) : ℝ) ^ (1 / 3 : ℝ) / 2)
    (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using
      extremal_subgraph_K3t_le_rpow H n t hsub

open scoped Classical in
/-- The generalized Kővári–Sós–Turán upper bound for every fixed `t`. -/
theorem extremal_K3t_isBigO (t : ℕ) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n (K3t t) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) :=
  extremal_subgraph_K3t_isBigO (K3t t) t (SimpleGraph.IsContained.refl _)

end Erdos713SevenVertexK3t

/-!
## Axiom audit

Compiling this file prints the transitive axioms of the counting lemmas and
all the stated bounds.  Each uses only `propext`, `Classical.choice`, and
`Quot.sound`; none uses additional axioms or a result from `Submission.Spec`.
-/

#print axioms Erdos713SevenVertexK3t.common3_card_lt
#print axioms Erdos713SevenVertexK3t.sum_degree_cube_le
#print axioms Erdos713SevenVertexK3t.K3t_free_edge_cube_le
#print axioms Erdos713SevenVertexK3t.extremal_K3t_cube_le
#print axioms Erdos713SevenVertexK3t.extremal_K3t_cube_unscaled_le
#print axioms Erdos713SevenVertexK3t.extremal_subgraph_K3t_cube_le
#print axioms Erdos713SevenVertexK3t.extremal_subgraph_K3t_le_rpow
#print axioms Erdos713SevenVertexK3t.extremal_K3t_le_rpow
#print axioms Erdos713SevenVertexK3t.extremal_subgraph_K3t_isBigO
#print axioms Erdos713SevenVertexK3t.extremal_K3t_isBigO

