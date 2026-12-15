import Submission.ThetaFamilyApexCounting

/-!
# An unconditional all-length `O(n^(3/2))` theta upper bound

The result applies more generally to a bipartite graph with at most one
vertex of degree greater than two on one side.  A heavy common-neighborhood
clique would embed the forbidden graph.  Turán's theorem and a double count
of light two-walks therefore give the cubic bound below.  This is not the
sharp Faudree–Simonovits upper bound at lengths `k ≥ 3`.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571ThetaFamilyApex

variable {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
variable (F : SimpleGraph W) [DecidableRel F.Adj]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The heavy graph in any neighborhood is clique-free when the host
avoids a fixed bipartite pattern with only one possible high-degree vertex
on one side. -/
theorem heavy_cliqueFree_of_free
    (L : Finset W) (a : W)
    (hcross : ∀ ⦃x y⦄, F.Adj x y → (x ∈ L ↔ y ∉ L))
    (hdegree : ∀ x, x ∉ L → x ≠ a → F.degree x ≤ 2)
    (hfree : F.Free G) (z : V) :
    ((heavyGraph G (2 * Fintype.card W + 3)).induce (G.neighborSet z)).CliqueFree
      ((Fintype.card W + 1)+1) := by
  classical
  let m := Fintype.card W
  let r := m+2
  let q := 2*m+3
  let H := (heavyGraph G q).induce (G.neighborSet z)
  change H.CliqueFree r
  by_contra hnot
  obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained r).mp hnot
  let b : Fin r → V := fun i => (f i).val
  have hb : Function.Injective b := by
    intro i j hij
    apply f.injective
    exact Subtype.ext hij
  have hz : ∀ i, G.Adj z (b i) := fun i => (f i).property
  have hh : ∀ i j, i ≠ j → q ≤ #(E571ThetaFamilyThreeUpper.common G (b i) (b j)) := by
    intro i j hij
    have he : (SimpleGraph.completeGraph (Fin r)).Adj i j := by
      simpa only [SimpleGraph.completeGraph, SimpleGraph.top_adj] using hij
    have h := f.toHom.map_adj he
    have h' : (heavyGraph G q).Adj (b i) (b j) := h
    exact ((heavyGraph_adj G q (b i) (b j)).mp h').2
  apply hfree
  exact contained_of_heavy_branches F G L a hcross hdegree r q
    (by dsimp [r, m]; omega) (by dsimp [r, q, m]; omega) z b hb hz hh

/-- A uniform integral edge bound for the same class of forbidden patterns. -/
theorem four_edges_sq_le_of_free
    (L : Finset W) (a : W)
    (hcross : ∀ ⦃x y⦄, F.Adj x y → (x ∈ L ↔ y ∉ L))
    (hdegree : ∀ x, x ∉ L → x ≠ a → F.degree x ≤ 2)
    (hfree : F.Free G) :
    4*(#G.edgeFinset)^2 ≤
      (Fintype.card W+1)*(2*Fintype.card W+4)*(Fintype.card V)^3 := by
  have h := four_edges_sq_le_of_heavy_cliqueFree G (2*Fintype.card W+3)
    (Fintype.card W+1) (by omega)
    (fun z => heavy_cliqueFree_of_free F G L a hcross hdegree hfree z)
  simpa only [show 2*Fintype.card W+3+1 = 2*Fintype.card W+4 by omega] using h

/-- The corresponding all-orders real-power bound for host graphs. -/
theorem edges_le_three_halves_of_free
    (L : Finset W) (a : W)
    (hcross : ∀ ⦃x y⦄, F.Adj x y → (x ∈ L ↔ y ∉ L))
    (hdegree : ∀ x, x ∉ L → x ≠ a → F.degree x ≤ 2)
    (hfree : F.Free G) :
    (#G.edgeFinset : ℝ) ≤ ((Fintype.card W+1)*(2*Fintype.card W+4) : ℕ) *
      (Fintype.card V : ℝ)^((3 : ℝ)/2) := by
  let C := (Fintype.card W+1)*(2*Fintype.card W+4)
  have hnat : (#G.edgeFinset)^2 ≤ C*(Fintype.card V)^3 := by
    have h := four_edges_sq_le_of_free F G L a hcross hdegree hfree
    dsimp [C]
    omega
  have h := E571CompleteBipartiteUpper.le_rpow_of_integral_power_bound
    #G.edgeFinset (Fintype.card V) 2 3 C (by decide) hnat
  dsimp [C] at h
  norm_num at h ⊢
  exact h

/-- The same bound holds for the extremal number of any fixed pattern in
this class. -/
theorem extremalNumber_le_three_halves
    (L : Finset W) (a : W)
    (hcross : ∀ ⦃x y⦄, F.Adj x y → (x ∈ L ↔ y ∉ L))
    (hdegree : ∀ x, x ∉ L → x ≠ a → F.degree x ≤ 2) (n : ℕ) :
    (SimpleGraph.extremalNumber n F : ℝ) ≤
      ((Fintype.card W+1)*(2*Fintype.card W+4) : ℕ) * (n : ℝ)^((3 : ℝ)/2) := by
  classical
  have hnonneg : (0 : ℝ) ≤ ((Fintype.card W+1)*(2*Fintype.card W+4) : ℕ) *
      (n : ℝ)^((3 : ℝ)/2) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := (SimpleGraph.extremalNumber_le_iff_of_nonneg (V := Fin n) F hnonneg).mpr (by
    intro H _ hfree
    simpa only [Fintype.card_fin] using
      edges_le_three_halves_of_free F H L a hcross hdegree hfree)
  simpa only [Fintype.card_fin] using h

/-- The upper bound is uniform in the order of the host graph. -/
theorem extremalNumber_isBigO_three_halves
    (L : Finset W) (a : W)
    (hcross : ∀ ⦃x y⦄, F.Adj x y → (x ∈ L ↔ y ∉ L))
    (hdegree : ∀ x, x ∉ L → x ≠ a → F.degree x ≤ 2) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2)) := by
  apply Asymptotics.IsBigO.of_bound ((Fintype.card W+1)*(2*Fintype.card W+4) : ℕ)
  filter_upwards [] with n
  have he : (0 : ℝ) ≤ SimpleGraph.extremalNumber n F := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ (n : ℝ)^((3 : ℝ)/2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  simpa only [Real.norm_eq_abs, abs_of_nonneg he, abs_of_nonneg hn] using
    extremalNumber_le_three_halves F L a hcross hdegree n

/-- Explicit all-orders polynomial bound for a positive-copy theta-free host.
The coefficient is polynomial in the size of the fixed forbidden graph. -/
theorem theta_four_edges_sq_le (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (E571ThetaFamily.theta k hk p).Free G) :
    4*(#G.edgeFinset)^2 ≤
      (3+p*(k-1))*(8+2*p*(k-1))*(Fintype.card V)^3 := by
  have h := four_edges_sq_le_of_free (E571ThetaFamily.theta k hk p) G
    (E571ThetaFamily.evenVertices k hk p) (E571ThetaFamily.lastTerminal k hk p hp)
    (fun ⦃x y⦄ hxy => E571ThetaFamily.evenVertices_cross k hk p (x := x) (y := y) hxy)
    (E571ThetaFamily.odd_degree_le_two_except_last k hk p hp) hfree
  rw [E571ThetaFamily.theta_vertex_count k hk p] at h
  convert h using 1 <;> ring

/-- Each positive-copy theta graph has the unconditional, generally
non-sharp upper bound `O(n^(3/2))`, independent of its length. -/
theorem theta_upper_three_halves_pos (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin k hk p) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2)) := by
  have h := extremalNumber_isBigO_three_halves (E571ThetaFamily.theta k hk p)
    (E571ThetaFamily.evenVertices k hk p) (E571ThetaFamily.lastTerminal k hk p hp)
    (fun ⦃x y⦄ hxy => E571ThetaFamily.evenVertices_cross k hk p (x := x) (y := y) hxy)
    (E571ThetaFamily.odd_degree_le_two_except_last k hk p hp)
  simpa only [E571ThetaFamily.extremalNumber_thetaFin] using h

/-- The same conclusion also includes the zero-copy edge case. -/
theorem theta_upper_three_halves (k : ℕ) (hk : 2 ≤ k) (p : ℕ) :
    (fun n : ℕ => (SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin k hk p) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2)) := by
  by_cases hp : 0 < p
  · exact theta_upper_three_halves_pos k hk p hp
  · have hpzero : p = 0 := by omega
    subst p
    have hcont := E571ThetaFamily.theta_contained k hk (p := 0) (q := 1) (by omega)
    have hdom :
        (fun n : ℕ => (SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin k hk 0) : ℝ)) =O[atTop]
        (fun n : ℕ => (SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin k hk 1) : ℝ)) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [] with n
      have hmono : (SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin k hk 0) : ℝ) ≤
          (SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin k hk 1) : ℝ) := by
        rw [E571ThetaFamily.extremalNumber_thetaFin, E571ThetaFamily.extremalNumber_thetaFin]
        exact_mod_cast hcont.extremalNumber_le
      have h₀ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin k hk 0) :=
        Nat.cast_nonneg _
      have h₁ : (0 : ℝ) ≤ SimpleGraph.extremalNumber n (E571ThetaFamily.thetaFin k hk 1) :=
        Nat.cast_nonneg _
      simpa only [Real.norm_eq_abs, abs_of_nonneg h₀, abs_of_nonneg h₁, one_mul] using hmono
    exact hdom.trans (theta_upper_three_halves_pos k hk 1 (by decide))

end E571ThetaFamilyApex
