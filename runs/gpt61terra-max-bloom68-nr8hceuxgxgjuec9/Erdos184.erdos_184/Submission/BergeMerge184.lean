import Mathlib

/-!
# Finite K5 and incidence-barrier certificates

This file is supplementary to `BergeMerge184Research.md`. It does not import
or edit `Spec.lean`, and does not prove or disprove Erdős Problem 184. The
infinite graph and finite-field constructions in the note are not
formalized here. The first theorems prove general finite incidence-overlap
double counts and a Cauchy-based dense barrier, and check two algebraic steps.
The remaining theorems certify the explicit K5 partitions and finite
intersection pattern.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

open scoped BigOperators

namespace BergeMerge184

/-- A lower vertex load and upper pairwise intersection force a piece count. -/
theorem incidence_overlap_bound {V P : Type*} [Fintype V] [Fintype P]
    [DecidableEq V] [DecidableEq P] (piece : P → Finset V) (m b : ℕ)
    (hload : ∀ v, m ≤ ((Finset.univ : Finset P).filter fun i => v ∈ piece i).card)
    (hoverlap : ∀ i j, i ≠ j → (piece i ∩ piece j).card ≤ b) :
    Fintype.card V * (m * (m-1)) ≤
      (Fintype.card P * (Fintype.card P - 1)) * b := by
  let r : V → P × P → Prop := fun v p => v ∈ piece p.1 ∧ v ∈ piece p.2
  let T : Finset (P × P) := (Finset.univ : Finset P).offDiag
  have hl : ∀ v ∈ (Finset.univ : Finset V), m * (m-1) ≤
      (T.bipartiteAbove r v).card := by
    intro v hv
    let L : Finset P := (Finset.univ : Finset P).filter fun i => v ∈ piece i
    have heq : T.bipartiteAbove r v = L.offDiag := by
      ext ⟨i,j⟩
      simp [T, L, r, Finset.bipartiteAbove, Finset.mem_offDiag,
        and_left_comm, and_comm]
    rw [heq, Finset.offDiag_card, ← Nat.mul_sub_one]
    simpa using Nat.mul_le_mul (hload v) (Nat.sub_le_sub_right (hload v) 1)
  have hu : ∀ p ∈ T, ((Finset.univ : Finset V).bipartiteBelow r p).card ≤ b := by
    intro ⟨i,j⟩ hp
    have hij : i ≠ j := (Finset.mem_offDiag.mp hp).2.2
    have heq : (Finset.univ : Finset V).bipartiteBelow r (i,j) = piece i ∩ piece j := by
      ext v
      simp [Finset.bipartiteBelow, r]
    rw [heq]
    exact hoverlap i j hij
  have h := Finset.card_mul_le_card_mul r hl hu
  simp only [Finset.card_univ] at h
  dsimp [T] at h
  rw [Finset.offDiag_card, Finset.card_univ, ← Nat.mul_sub_one] at h
  simpa using h

/-- Exact ordered-pair form used for K_(2m,2m) after verifying its loads. -/
theorem incidence_overlap_four_m {V P : Type*} [Fintype V] [Fintype P]
    [DecidableEq V] [DecidableEq P] (piece : P → Finset V) (m b : ℕ)
    (hn : Fintype.card V = 4 * m)
    (hload : ∀ v, m ≤ ((Finset.univ : Finset P).filter fun i => v ∈ piece i).card)
    (hoverlap : ∀ i j, i ≠ j → (piece i ∩ piece j).card ≤ b) :
    4 * m * m * (m - 1) ≤ (Fintype.card P * (Fintype.card P - 1)) * b := by
  have h := incidence_overlap_bound piece m b hload hoverlap
  rw [hn] at h
  convert h using 1; ring


section MeanIncidence

variable {V P : Type*} [Fintype V] [Fintype P] [DecidableEq V]

def load (piece : P → Finset V) (v : V) : ℕ :=
  ((Finset.univ : Finset P).filter fun i => v ∈ piece i).card

/-- Ordered intersection incidences bounded using the pairwise cap. -/
theorem incidence_sum_bound (piece : P → Finset V) (b : ℕ)
    (hcap : ∀ i j, i ≠ j → (piece i ∩ piece j).card ≤ b) :
    (∑ v : V, (load piece v) * (load piece v - 1)) ≤
      Fintype.card P * (Fintype.card P - 1) * b := by
  let r : V → P × P → Prop := fun v p => v ∈ piece p.1 ∧ v ∈ piece p.2
  let T : Finset (P × P) := (Finset.univ : Finset P).offDiag
  have heq : ∀ v : V, (T.bipartiteAbove r v).card =
       load piece v * (load piece v - 1) := by
    intro v
    let L : Finset P := (Finset.univ : Finset P).filter fun i => v ∈ piece i
    have hf : T.bipartiteAbove r v = L.offDiag := by
      ext ⟨i,j⟩
      simp [T, L, r, Finset.bipartiteAbove, Finset.mem_offDiag,
        and_left_comm, and_comm]
    rw [hf, Finset.offDiag_card, ← Nat.mul_sub_one]
    rfl
  have hu : ∀ p ∈ T, ((Finset.univ : Finset V).bipartiteBelow r p).card ≤ b := by
    intro ⟨i,j⟩ hp
    have hij : i ≠ j := (Finset.mem_offDiag.mp hp).2.2
    have heq : (Finset.univ : Finset V).bipartiteBelow r (i,j) = piece i ∩ piece j := by
      ext v
      simp [Finset.bipartiteBelow, r]
    rw [heq]
    exact hcap i j hij
  calc
    (∑ v : V, load piece v * (load piece v - 1)) =
        ∑ v : V, (T.bipartiteAbove r v).card := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (heq v).symm
    _ = ∑ p ∈ T, ((Finset.univ : Finset V).bipartiteBelow r p).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _p ∈ T, b := Finset.sum_le_sum hu
    _ = Fintype.card P * (Fintype.card P - 1) * b := by
      simp [T, Finset.offDiag_card, ← Nat.mul_sub_one]

/-- Cauchy and double counting with varying vertex loads. -/
theorem incidence_mean_bound (piece : P → Finset V) (b : ℕ)
    (hcap : ∀ i j, i ≠ j → (piece i ∩ piece j).card ≤ b) :
    (∑ v : V, load piece v)^2 ≤ Fintype.card V *
      (Fintype.card P * (Fintype.card P - 1) * b + ∑ v : V, load piece v) := by
  have hsum := incidence_sum_bound piece b hcap
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (Finset.univ : Finset V)
    (fun _ => 1) (load piece)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] at hcs
  have heq : (∑ v : V, (load piece v)^2) =
      (∑ v : V, load piece v * (load piece v - 1)) + ∑ v : V, load piece v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have hp : load piece v ≤ load piece v * load piece v := by nlinarith
    rw [Nat.mul_sub_one, Nat.sub_add_cancel hp, pow_two]
  rw [heq] at hcs
  calc
    (∑ v : V, load piece v)^2 ≤ Fintype.card V *
        ((∑ v : V, load piece v * (load piece v - 1)) + ∑ v : V, load piece v) := hcs
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right hsum _)

/-- Algebraic conversion from a squared-incidence bound to an edge count. -/
theorem mean_bound_to_edges (M n I B : ℕ)
    (hn : n ≤ M) (hM : M ≤ I) (h : I^2 ≤ n * (B + I)) :
    M * (M - n) ≤ n * B := by
  have hnI : n ≤ I := le_trans hn hM
  have hprod : I * n ≤ I * I := Nat.mul_le_mul_left I hnI
  have heq : I * (I-n) + n*I = I^2 := by
    rw [Nat.mul_sub_left_distrib, mul_comm n I, Nat.sub_add_cancel hprod, pow_two]
  have hb : I * (I-n) ≤ n * B := by nlinarith
  exact (Nat.mul_le_mul hM (Nat.sub_le_sub_right hM n)).trans hb

/-- Finite dense-incidence barrier, without a minimum-load assumption. -/
theorem dense_incidence_cap (piece : P → Finset V) (M b : ℕ)
    (hn : Fintype.card V ≤ M) (hM : M ≤ ∑ v : V, load piece v)
    (hcap : ∀ i j, i ≠ j → (piece i ∩ piece j).card ≤ b) :
    M * (M - Fintype.card V) ≤ Fintype.card V *
      (Fintype.card P * (Fintype.card P - 1) * b) := by
  exact mean_bound_to_edges M (Fintype.card V) _ _ hn hM
    (incidence_mean_bound piece b hcap)

end MeanIncidence

/-- Abstract inequality used in the global `Q(D) ≤ Q₀` barrier. The premise
`S² ≤ N(S+2Q)` is supplied mathematically by Cauchy--Schwarz. -/
theorem incidence_barrier_algebra (S Q N Q₀ : ℝ)
    (hN : 0 ≤ N) (hQ : Q ≤ Q₀)
    (hS : 2 * Q₀ ≤ S) (hCS : S ^ 2 ≤ N * (S + 2 * Q)) :
    Q₀ ≤ N := by
  by_contra h
  have hNlt : N < Q₀ := lt_of_not_ge h
  have hpos : 0 < Q₀ := lt_of_le_of_lt hN hNlt
  have h₁ : 0 ≤ (S - 2 * Q₀) * (S + Q₀) :=
    mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 < (Q₀ - N) * (S + 2 * Q₀) :=
    mul_pos (by linarith) (by linarith)
  have h₃ : 0 ≤ N * (Q₀ - Q) := mul_nonneg hN (by linarith)
  nlinarith

/-- Algebraic extraction of the exact piece-count estimate from the
    centered-rank inequality, for a nonnegative square root `r` of `n+1`. -/
theorem centered_rank_to_count (M I k n r : ℝ)
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hr : 0 ≤ r) (hrsq : r ^ 2 = n + 1)
    (hM : M ≤ I) (hRank : (I-k)^2 ≤ (n+1)*(n+k)^2) :
    M ≤ (1+r)*k+r*n := by
  have hrank' : (I-k)^2 ≤ (r*(n+k))^2 := by
    calc
      (I-k)^2 ≤ (n+1)*(n+k)^2 := hRank
      _ = r^2*(n+k)^2 := by rw [hrsq]
      _ = (r*(n+k))^2 := by ring
  have hrnk : 0 ≤ r*(n+k) := mul_nonneg hr (by linarith)
  have hIK : I-k ≤ r*(n+k) := by
    by_contra h
    have ha : 0 < (I-k) - r*(n+k) := by linarith
    have hb : 0 < (I-k) + r*(n+k) := by linarith
    have hh := mul_pos ha hb
    nlinarith
  nlinarith

abbrev Vertex := Fin 5
abbrev Edge := Vertex × Vertex

def mkEdge (u v : Vertex) : Edge := if u ≤ v then (u, v) else (v, u)

def cycleEdges (xs : List Vertex) : Finset Edge :=
  ((xs.zip (xs.drop 1 ++ xs.take 1)).map fun p => mkEdge p.1 p.2).toFinset

def completeEdges : Finset Edge :=
  Finset.univ.filter fun e => e.1.val < e.2.val

def triangleA : List Vertex := [0, 1, 2]
def triangleB : List Vertex := [0, 3, 4]
def squareC : List Vertex := [1, 3, 2, 4]
def hamiltonA : List Vertex := [0, 1, 2, 3, 4]
def hamiltonB : List Vertex := [0, 2, 4, 1, 3]

theorem k5_edge_count : completeEdges.card = 10 := by decide

theorem k5_cycles_simple :
    triangleA.Nodup ∧ triangleB.Nodup ∧ squareC.Nodup ∧
      hamiltonA.Nodup ∧ hamiltonB.Nodup := by decide

theorem k5_three_cycle_partition :
    ([triangleA, triangleB, squareC] : List (List Vertex)).Pairwise
      (fun a b => Disjoint (cycleEdges a) (cycleEdges b)) ∧
    cycleEdges triangleA ∪ cycleEdges triangleB ∪ cycleEdges squareC = completeEdges := by
  decide

theorem k5_two_cycle_partition :
    Disjoint (cycleEdges hamiltonA) (cycleEdges hamiltonB) ∧
      cycleEdges hamiltonA ∪ cycleEdges hamiltonB = completeEdges := by
  decide

theorem k5_input_overlap_pattern :
    (triangleA.toFinset ∩ triangleB.toFinset).card = 1 ∧
    (triangleA.toFinset ∩ squareC.toFinset).card = 2 ∧
    (triangleB.toFinset ∩ squareC.toFinset).card = 2 := by
  decide

/-- Every pair of 3-vertex supports on five vertices meeting in exactly one
vertex has two vertices left after deleting the intersection. In any
three-cycle partition of K5, degree four makes the square support exactly
this complement. -/
theorem k5_three_support_pattern : ∀ A B : Finset Vertex,
    A.card = 3 → B.card = 3 → (A ∩ B).card = 1 →
    (A ∩ (Finset.univ \ (A ∩ B))).card = 2 ∧
    (B ∩ (Finset.univ \ (A ∩ B))).card = 2 := by
  decide

/-- The three triangle edges induced by a 3-element support. -/
def supportEdges (A : Finset Vertex) : Finset Edge :=
  completeEdges.filter fun e => e.1 ∈ A ∧ e.2 ∈ A

/-- Any two edge-disjoint triangles on five vertices meet exactly once. -/
theorem k5_disjoint_triangle_intersection : ∀ A B : Finset Vertex,
    A.card = 3 → B.card = 3 → Disjoint (supportEdges A) (supportEdges B) →
    (A ∩ B).card = 1 := by
  decide

def supportLoad (A B C : Finset Vertex) (v : Vertex) : ℕ :=
  (if v ∈ A then 1 else 0) + (if v ∈ B then 1 else 0) +
    (if v ∈ C then 1 else 0)

/-- If every vertex belongs to exactly two of three pieces, the support of
    the third is the complement of the first two supports' intersection. -/
theorem third_support_is_complement (A B C : Finset Vertex)
    (h : ∀ v, supportLoad A B C v = 2) :
    C = Finset.univ \ (A ∩ B) := by
  ext v
  specialize h v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> by_cases hc : v ∈ C <;>
    simp_all [supportLoad]

/-- The full support conclusion for any three-piece K5 cycle partition,
    under its exact degree-two incidence and triangle-edge hypotheses. -/
theorem k5_any_three_piece_overlap (A B C : Finset Vertex)
    (ha : A.card = 3) (hb : B.card = 3)
    (hdisj : Disjoint (supportEdges A) (supportEdges B))
    (hload : ∀ v, supportLoad A B C v = 2) :
    (A ∩ B).card = 1 ∧ (A ∩ C).card = 2 ∧ (B ∩ C).card = 2 := by
  have hab := k5_disjoint_triangle_intersection A B ha hb hdisj
  have hc := third_support_is_complement A B C hload
  rw [hc]
  exact ⟨hab, (k5_three_support_pattern A B ha hb hab).1,
    (k5_three_support_pattern A B ha hb hab).2⟩

#print axioms incidence_overlap_bound
#print axioms incidence_overlap_four_m
#print axioms incidence_sum_bound
#print axioms incidence_mean_bound
#print axioms mean_bound_to_edges
#print axioms dense_incidence_cap
#print axioms incidence_barrier_algebra
#print axioms centered_rank_to_count
#print axioms k5_edge_count
#print axioms k5_cycles_simple
#print axioms k5_three_cycle_partition
#print axioms k5_two_cycle_partition
#print axioms k5_input_overlap_pattern
#print axioms k5_three_support_pattern
#print axioms k5_disjoint_triangle_intersection
#print axioms third_support_is_complement
#print axioms k5_any_three_piece_overlap

end BergeMerge184
