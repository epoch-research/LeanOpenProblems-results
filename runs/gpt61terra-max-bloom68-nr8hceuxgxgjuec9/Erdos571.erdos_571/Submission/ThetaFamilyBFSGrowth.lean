import Submission.ThetaFamilyBFSPaths

/-!
# Breadth-first growth from rooted-layer sparsity

In a bipartite graph, shortest-path levels have edges only between
consecutive levels.  The rooted-layer bound forces each of the first `k`
levels to grow rapidly when the minimum degree is large.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ThetaFamilyBFS

open E571ThetaFamily

section Finite
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (root : V)
variable (S : Set V)
variable (hcut : ∀ ⦃x y⦄, G.Adj x y → (x ∈ S ↔ y ∉ S))

include hcut in
/-- Every vertex in a distance layer has the color determined by the
parity of its distance from the root. -/
theorem level_cut_parity {i : ℕ} {v : V} (hv : v ∈ level G root i) :
    v ∈ S ↔ (i % 2 = 0 ↔ root ∈ S) := by
  have h := path_cut_parity G S i (path G root i v)
    (fun u w huw => path_adj G root hv u w huw) hcut ⟨i, by omega⟩
  simpa only [path_end, path_start G root hv] using h

include hcut in
/-- No edge of a bipartite graph stays in one shortest-path layer. -/
theorem level_no_internal_edge {i : ℕ} {v w : V}
    (hv : v ∈ level G root i) (hw : w ∈ level G root i) : ¬G.Adj v w := by
  intro hadj
  have hvp := level_cut_parity G root S hcut hv
  have hwp := level_cut_parity G root S hcut hw
  have h := hcut hadj
  tauto

include hcut in
/-- A neighbor of a vertex in level `i` is in level `i+1`, or in level
`i-1` when `i` is positive. -/
theorem neighbor_mem_adjacent_levels {i : ℕ} {v w : V}
    (hv : v ∈ level G root i) (hvw : G.Adj v w) :
    w ∈ level G root (i+1) ∨ (0 < i ∧ w ∈ level G root (i-1)) := by
  obtain ⟨hrv, hdv⟩ := (mem_level G root).mp hv
  have hrw : G.Reachable root w := hrv.trans hvw.reachable
  have hd := hvw.diff_dist_adj (u := root)
  rw [hdv] at hd
  rcases hd with h | h | h
  · have hw : w ∈ level G root i := (mem_level G root).mpr ⟨hrw,h⟩
    exact False.elim (level_no_internal_edge G root S hcut hv hw hvw)
  · exact Or.inl ((mem_level G root).mpr ⟨hrw,h⟩)
  · by_cases hi : i = 0
    · have hw : w ∈ level G root i := (mem_level G root).mpr ⟨hrw, by omega⟩
      exact False.elim (level_no_internal_edge G root S hcut hv hw hvw)
    · exact Or.inr ⟨by omega, (mem_level G root).mpr ⟨hrw,h⟩⟩

/-- The previous layer is empty at the root. -/
noncomputable def previous (i : ℕ) : Finset V :=
  if i = 0 then ∅ else level G root (i-1)

@[simp] theorem previous_zero : previous G root 0 = ∅ := by simp [previous]

@[simp] theorem previous_succ (i : ℕ) : previous G root (i+1) = level G root i := by
  simp [previous]

include hcut in
/-- Every neighbor is counted in one of the two adjacent layers. -/
theorem degree_le_adjacent_layer_neighbors {i : ℕ} {v : V} (hv : v ∈ level G root i) :
    G.degree v ≤ ((level G root (i+1)).filter fun w => G.Adj v w).card +
      ((previous G root i).filter fun w => G.Adj v w).card := by
  let N₁ := (level G root (i+1)).filter fun w => G.Adj v w
  let N₀ := (previous G root i).filter fun w => G.Adj v w
  have hsub : G.neighborFinset v ⊆ N₁ ∪ N₀ := by
    intro w hw
    have hadj := (G.mem_neighborFinset v w).mp hw
    rcases neighbor_mem_adjacent_levels G root S hcut hv hadj with h | ⟨hi,h⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hadj⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨?_, hadj⟩
      simpa [previous, show i ≠ 0 by omega] using h
  calc
    G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
    _ ≤ (N₁ ∪ N₀).card := Finset.card_le_card hsub
    _ ≤ N₁.card + N₀.card := Finset.card_union_le _ _

include hcut in
/-- Summing the minimum degree over a whole level counts only forward and
backward between-layer edges. -/
theorem min_degree_le_adjacent_layer_edges (d i : ℕ) (hmin : ∀ v, d ≤ G.degree v) :
    d*(level G root i).card ≤
      (G.interedges (level G root i) (level G root (i+1))).card +
      (G.interedges (level G root i) (previous G root i)).card := by
  have hd : d*(level G root i).card ≤ ∑ v ∈ level G root i, G.degree v := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := level G root i) (fun v _ => hmin v)
  calc
    _ ≤ ∑ v ∈ level G root i, G.degree v := hd
    _ ≤ ∑ v ∈ level G root i,
        (((level G root (i+1)).filter fun w => G.Adj v w).card +
          ((previous G root i).filter fun w => G.Adj v w).card) :=
      Finset.sum_le_sum (fun v hv => degree_le_adjacent_layer_neighbors G root S hcut hv)
    _ = _ := by rw [Finset.sum_add_distrib, ← interedges_card_eq_sum_left,
      ← interedges_card_eq_sum_left]

include hcut in
/-- The first layer contains all neighbors of the root. -/
theorem min_degree_le_first_layer (d : ℕ) (hmin : ∀ v, d ≤ G.degree v) :
    d ≤ (level G root 1).card := by
  have hr : root ∈ level G root 0 := by rw [level_zero]; simp
  have hsub : G.neighborFinset root ⊆ level G root 1 := by
    intro w hw
    have hadj := (G.mem_neighborFinset root w).mp hw
    rcases neighbor_mem_adjacent_levels G root S hcut hr hadj with h | ⟨hi,_⟩
    · simpa using h
    · omega
  exact (hmin root).trans ((G.card_neighborFinset_eq_degree root).symm.le.trans
    (Finset.card_le_card hsub))

/-- The coefficient used in the rooted-layer estimate grows with depth. -/
theorem layerConstant_mono (k p : ℕ) (hp : 0 < p) : Monotone (layerConstant k p) := by
  apply monotone_nat_of_le_succ
  intro t
  have hh := Nat.le_mul_of_pos_left (layerConstant k p t) hp
  simp only [layerConstant]
  omega

theorem layerConstant_pos (k p : ℕ) (hp : 0 < p) (t : ℕ) : 0 < layerConstant k p t := by
  induction t with
  | zero => simp [layerConstant]
  | succ t ih =>
    simp only [layerConstant]
    have hh : 0 < p * layerConstant k p t := Nat.mul_pos hp ih
    omega

/-- The general rooted-layer theorem specialized to consecutive BFS levels. -/
theorem consecutive_level_edges_le (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (t : ℕ) (ht : t < k) :
    (G.interedges (level G root t) (level G root (t+1))).card ≤
      layerConstant k p t * ((level G root t).card+(level G root (t+1)).card) := by
  apply rooted_layer_interedges_le G k hk p hp hfree t (by omega)
  · exact level_disjoint G root (by omega)
  · exact layerPaths G root t

include hcut in
/-- If the previous level is no larger than the current one, then the next
level is at least as large and captures a fixed fraction of the degree
expansion. -/
theorem growth_of_previous_le (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (d : ℕ) (hmin : ∀ v, d ≤ G.degree v)
    (hd : 4*layerConstant k p k ≤ d) (j : ℕ) (hj : 0 < j) (hjk : j < k)
    (hprev : (level G root (j-1)).card ≤ (level G root j).card) :
    (level G root j).card ≤ (level G root (j+1)).card ∧
      d*(level G root j).card ≤ (4*layerConstant k p k)*(level G root (j+1)).card := by
  let C := layerConstant k p k
  let a := (level G root j).card
  let b := (level G root (j+1)).card
  let c := (level G root (j-1)).card
  have hC : 0 < C := layerConstant_pos k p hp k
  have hfwd := consecutive_level_edges_le G root k hk p hp hfree j hjk
  have hback : (G.interedges (level G root (j-1)) (level G root j)).card ≤
      layerConstant k p (j-1) * ((level G root (j-1)).card+(level G root j).card) := by
    simpa only [show j-1+1 = j by omega] using
      consecutive_level_edges_le G root k hk p hp hfree (j-1) (by omega)
  have hFcoef : layerConstant k p j ≤ C := layerConstant_mono k p hp (by omega)
  have hBcoef : layerConstant k p (j-1) ≤ C := layerConstant_mono k p hp (by omega)
  have hF : (G.interedges (level G root j) (level G root (j+1))).card ≤ C*(a+b) :=
    hfwd.trans (Nat.mul_le_mul_right _ hFcoef)
  have hB : (G.interedges (level G root (j-1)) (level G root j)).card ≤ C*(c+a) :=
    hback.trans (Nat.mul_le_mul_right _ hBcoef)
  have hc := min_degree_le_adjacent_layer_edges G root S hcut d j hmin
  have hprevEq : previous G root j = level G root (j-1) := by
    simp [previous, show j ≠ 0 by omega]
  rw [hprevEq, interedges_card_comm G (level G root j) (level G root (j-1))] at hc
  have hcount : d*a ≤ C*(3*a+b) := by
    calc
      _ ≤ C*(a+b)+C*(c+a) := hc.trans (Nat.add_le_add hF hB)
      _ ≤ C*(a+b)+C*(a+a) := Nat.add_le_add_left (Nat.mul_le_mul_left C (by omega)) _
      _ = C*(3*a+b) := by ring
  have hfour : (4*C)*a ≤ d*a := Nat.mul_le_mul_right a hd
  have hCab : C*a ≤ C*b := by nlinarith
  have hab : a ≤ b := Nat.le_of_mul_le_mul_left hCab hC
  refine ⟨hab, ?_⟩
  calc
    d*a ≤ C*(3*a+b) := hcount
    _ ≤ C*(4*b) := Nat.mul_le_mul_left C (by omega)
    _ = (4*C)*b := by ring

include root hcut in
/-- A theta-free bipartite graph of minimum degree at least `4C` has
`d^k ≤ (4C)^k |V|`, where `C` depends only on `k,p`. -/
theorem min_degree_power_le (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (d : ℕ) (hmin : ∀ v, d ≤ G.degree v)
    (hd : 4*layerConstant k p k ≤ d) :
    d^k ≤ (4*layerConstant k p k)^k * Fintype.card V := by
  let C := layerConstant k p k
  have hC : 0 < C := layerConstant_pos k p hp k
  have hL0 : (level G root 0).card = 1 := by simp [level_zero]
  have hfirst : d ≤ (level G root 1).card := min_degree_le_first_layer G root S hcut d hmin
  have hstep : ∀ j : ℕ, j < k →
      (level G root j).card ≤ (level G root (j+1)).card ∧
        d*(level G root j).card ≤ (4*C)*(level G root (j+1)).card := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨?_, ?_⟩
      · rw [hL0]
        exact (show 1 ≤ d by omega).trans hfirst
      · rw [hL0, Nat.mul_one]
        exact hfirst.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*C))
    | succ j ih =>
      intro hj
      have hprev := (ih (by omega)).1
      have hprev' : (level G root (j+1-1)).card ≤ (level G root (j+1)).card := by
        simpa using hprev
      exact growth_of_previous_le G root S hcut k hk p hp hfree d hmin hd (j+1)
        (by omega) hj hprev'
  have hgrowth : ∀ i : ℕ, i ≤ k →
      d^i ≤ (4*C)^i * (level G root i).card := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp [hL0]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hlocal := (hstep i (by omega)).2
      calc
        d^(i+1) = d^i*d := by rw [pow_succ]
        _ ≤ ((4*C)^i * (level G root i).card)*d := Nat.mul_le_mul_right d hprev
        _ = (4*C)^i * (d*(level G root i).card) := by ring
        _ ≤ (4*C)^i * ((4*C)*(level G root (i+1)).card) :=
          Nat.mul_le_mul_left _ hlocal
        _ = (4*C)^(i+1) * (level G root (i+1)).card := by rw [pow_succ]; ring
  exact (hgrowth k le_rfl).trans (Nat.mul_le_mul_left _ (level_card_le G root k))

end Finite
end E571ThetaFamilyBFS
