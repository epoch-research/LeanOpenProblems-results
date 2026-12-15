import Submission.TreeCountPeel
import Submission.FamilyThetaCut

/-!
# Four-cycle counting around a minimum-degree vertex

The count is for *homomorphic* four-cycles, with repetitions allowed.  The
local hypotheses are consequently stated for the full neighbourhoods; this
makes the double count and its diagonal terms exact.  No extremal hypothesis
or regularity assumption is needed here.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571DensificationCounting

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of common neighbors of `u` and `w`, including the case `u=w`. -/
noncomputable def codeg (u w : V) : ℕ :=
  #(G.neighborFinset u ∩ G.neighborFinset w)

/-- Oriented edges between the two full neighbourhoods. -/
noncomputable def localEdges (u v : V) : ℕ :=
  #(G.interedges (G.neighborFinset u) (G.neighborFinset v))

/-- Two-walks from `u`. -/
noncomputable def walks₂ (u : V) : ℕ := ∑ w : V, codeg G u w

/-- Homomorphic four-cycles with first vertex `u`. -/
noncomputable def cycles₄ (u : V) : ℕ := ∑ w : V, (codeg G u w)^2

theorem codeg_eq_sum (u w : V) : codeg G u w =
    ∑ v ∈ G.neighborFinset u, if G.Adj v w then 1 else 0 := by
  classical
  unfold codeg
  rw [show G.neighborFinset u ∩ G.neighborFinset w =
      (G.neighborFinset u).filter (fun v => G.Adj v w) by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, G.mem_neighborFinset, G.adj_comm w v]]
  exact Finset.card_filter _ _

theorem walks₂_eq_sum_neighbor_degrees (u : V) :
    walks₂ G u = ∑ v ∈ G.neighborFinset u, G.degree v := by
  classical
  unfold walks₂
  simp_rw [codeg_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← Finset.card_filter]
  simpa only [G.neighborFinset_eq_filter] using G.card_neighborFinset_eq_degree v

/-- Count the edges between `N(u)` and `N(v)` by the endpoint in `N(v)`. -/
theorem localEdges_eq_sum_codeg (u v : V) :
    localEdges G u v = ∑ w ∈ G.neighborFinset v, codeg G u w := by
  classical
  unfold localEdges
  rw [show G.interedges (G.neighborFinset u) (G.neighborFinset v) =
      Rel.interedges G.Adj (G.neighborFinset u) (G.neighborFinset v) by rfl]
  rw [Rel.interedges, Finset.card_filter, Finset.sum_product]
  simp_rw [codeg_eq_sum]
  rw [Finset.sum_comm]

/-- Exact double count of closed four-walks through `u`, with diagonals. -/
theorem sum_localEdges_eq_cycles₄ (u : V) :
    (∑ v ∈ G.neighborFinset u, localEdges G u v) = cycles₄ G u := by
  classical
  simp_rw [localEdges_eq_sum_codeg]
  unfold cycles₄
  -- Expand both incidence restrictions over the whole vertex type and swap.
  have h : (∑ v ∈ G.neighborFinset u, ∑ w ∈ G.neighborFinset v, codeg G u w) =
      ∑ w : V, ∑ v ∈ G.neighborFinset u,
        if G.Adj v w then codeg G u w else 0 := by
    calc
      _ = ∑ v ∈ G.neighborFinset u, ∑ w : V,
          if G.Adj v w then codeg G u w else 0 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Finset.sum_filter]
        simp only [G.neighborFinset_eq_filter]
      _ = _ := by rw [Finset.sum_comm]
  rw [h]
  apply Finset.sum_congr rfl
  intro w hw
  rw [codeg_eq_sum]
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul, pow_two]

/-- Cauchy–Schwarz: `n` times the closed-four-walk count is at least the
square of the two-walk count. -/
theorem walks₂_sq_le (u : V) :
    (walks₂ G u)^2 ≤ Fintype.card V * cycles₄ G u := by
  unfold walks₂ cycles₄
  simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V))
    (f := fun w : V => codeg G u w))

/-- A local density bound at the neighborhoods of a minimum-degree vertex
forces `D*d ≤ C*n`.  This is the numerical core of the Erdős–Simonovits
four-cycle argument.  `D` and `C` can be arbitrary nonnegative real numbers. -/
theorem min_degree_le_of_local_density (u : V) (d : ℕ) (C D : ℝ)
    (hd : 0 < d) (hu : G.degree u = d) (hmin : ∀ v, d ≤ G.degree v)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hlocal : ∀ v ∈ G.neighborFinset u,
      D * (localEdges G u v : ℝ) ≤ C * (G.degree u : ℝ) * (G.degree v : ℝ)) :
    D * d ≤ C * (Fintype.card V : ℝ) := by
  classical
  let S : ℝ := walks₂ G u
  let Q : ℝ := cycles₄ G u
  let n : ℝ := Fintype.card V
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hminsum : d^2 ≤ walks₂ G u := by
    rw [walks₂_eq_sum_neighbor_degrees]
    have h := Finset.sum_le_sum (s := G.neighborFinset u)
      (f := fun _ => d) (g := fun v => G.degree v) (fun v _ => hmin v)
    simpa [G.card_neighborFinset_eq_degree, hu, pow_two, mul_comm] using h
  have hS : (d : ℝ)^2 ≤ S := by
    dsimp [S]
    exact_mod_cast hminsum
  have hSpos : 0 < S := lt_of_lt_of_le (sq_pos_of_pos hdR) hS
  have hCS : S^2 ≤ n*Q := by
    dsimp [S, Q, n]
    exact_mod_cast walks₂_sq_le G u
  have hsum : D*Q ≤ C*(d : ℝ)*S := by
    have hh := Finset.sum_le_sum (s := G.neighborFinset u)
      (f := fun v => D * (localEdges G u v : ℝ))
      (g := fun v => C * (G.degree u : ℝ) * (G.degree v : ℝ)) hlocal
    rw [← Finset.mul_sum] at hh
    simp only [← Finset.mul_sum] at hh
    have hcyc : (∑ v ∈ G.neighborFinset u, (localEdges G u v : ℝ)) = Q := by
      dsimp [Q]
      exact_mod_cast sum_localEdges_eq_cycles₄ G u
    have hwalk : (∑ v ∈ G.neighborFinset u, (G.degree v : ℝ)) = S := by
      dsimp [S]
      exact_mod_cast (walks₂_eq_sum_neighbor_degrees G u).symm
    rw [hcyc, hwalk, hu] at hh
    exact hh
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hprod : (D*S)*S ≤ (C*n*(d : ℝ))*S := by
    calc
      (D*S)*S = D*S^2 := by ring
      _ ≤ D*(n*Q) := mul_le_mul_of_nonneg_left hCS hD
      _ = n*(D*Q) := by ring
      _ ≤ n*(C*(d : ℝ)*S) := mul_le_mul_of_nonneg_left hsum hn
      _ = (C*n*(d : ℝ))*S := by ring
  have hDS : D*S ≤ C*n*(d : ℝ) := le_of_mul_le_mul_right hprod hSpos
  have hdd : (D*(d : ℝ))*(d : ℝ) ≤ (C*n)*(d : ℝ) := by
    calc
      (D*(d : ℝ))*(d : ℝ) = D*(d : ℝ)^2 := by ring
      _ ≤ D*S := mul_le_mul_of_nonneg_left hS hD
      _ ≤ (C*n)*(d : ℝ) := hDS
  have hh := le_of_mul_le_mul_right hdd hdR
  simpa [n] using hh

end E571DensificationCounting
