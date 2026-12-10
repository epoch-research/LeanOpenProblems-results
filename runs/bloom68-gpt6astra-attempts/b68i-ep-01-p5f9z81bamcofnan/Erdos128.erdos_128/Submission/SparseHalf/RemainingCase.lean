import Submission.SparseHalf.SparseHalfLargeIndependence

/-!
# Verified reductions for the remaining sparse-half case

These results do not assert the unrestricted conjecture. They show that a
counterexample must have all independent sets smaller than two fifths of its
vertices, and must have more than `2*n^2/25` edges. The former condition also
bounds every vertex degree.
-/

set_option autoImplicit false

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

/-- The exact strict density premise appearing in the original conjecture. -/
def DenseHalves (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
    50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2

/-- The desired sparse subset, with the floor convention and unordered edges. -/
def SparseFloorHalf (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
    50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2

/-- Every independent set in a hypothetical counterexample is strictly small. -/
theorem independent_set_small_of_counterexample
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (hdense : DenseHalves G)
    (I : Set V) (hI : G.IsIndepSet I) :
    5 * I.ncard < 2 * Fintype.card V := by
  by_contra h
  exact triangle_of_dense_halves_of_large_independent G
    ⟨I, hI, Nat.le_of_not_gt h⟩ hdense hG

/-- In particular, no vertex of a counterexample has degree at least `2*n/5`. -/
theorem degree_small_of_counterexample
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hdense : DenseHalves G) (v : V) :
    5 * G.degree v < 2 * Fintype.card V := by
  classical
  have h := independent_set_small_of_counterexample G hG hdense (G.neighborSet v)
    (G.isIndepSet_neighborSet_of_triangleFree hG v)
  rwa [← G.coe_neighborFinset v, Set.ncard_coe_finset,
    G.card_neighborFinset_eq_degree] at h

/-- Exact energy of the full unit-capacity vertex set. -/
lemma energy_one (G : SimpleGraph V) :
    energy G (fun _ : V ↦ 1) = (G.edgeSet.ncard : ℝ) := by
  classical
  have h : energy G (fun _ : V ↦ 1) = (∑ v, (G.degree v : ℝ)) / 2 := by
    simp only [energy, bilin, mul_one]
    simp_rw [sum_coeff_eq_degree]
  rw [h, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  have hc : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [hc]
  push_cast
  ring

/-- A uniformly selected fractional half, followed by exact rounding. -/
theorem quarter_edge_half (G : SimpleGraph V) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      4 * (G.induce S).edgeSet.ncard ≤ G.edgeSet.ncard := by
  have hm : mass (fun _ : V ↦ (1 : ℝ)/2) = (Fintype.card V : ℝ)/2 := by
    simp [mass, div_eq_mul_inv]
  obtain ⟨S, hS, he⟩ := round_half_to_floor G (fun _ : V ↦ (1 : ℝ)/2)
    (fun _ ↦ by norm_num) hm
  have henergy : energy G (fun _ : V ↦ (1 : ℝ)/2) = (G.edgeSet.ncard : ℝ)/4 := by
    calc
      energy G (fun _ : V ↦ (1 : ℝ)/2) =
          energy G (fun _ : V ↦ ((1 : ℝ)/2)*1) := by congr 1; ext; ring
      _ = ((1 : ℝ)/2)^2 * energy G (fun _ : V ↦ 1) := energy_smul G _ _
      _ = _ := by rw [energy_one]; ring
  rw [energy_indicator, henergy] at he
  have hi : 4 * (G.induce (S : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hr : (4 : ℝ) * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
        (G.edgeSet.ncard : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨(S : Set V), by simpa using hS, hi⟩

/-- The elementary low-edge-density case of the conjecture needs no triangle-free
assumption. -/
theorem sparse_floor_half_of_few_edges (G : SimpleGraph V)
    (he : 25 * G.edgeSet.ncard ≤ 2 * Fintype.card V ^ 2) :
    SparseFloorHalf G := by
  obtain ⟨S, hS, hq⟩ := quarter_edge_half G
  exact ⟨S, hS, by omega⟩

/-- A hypothetical counterexample necessarily lies above the elementary density
threshold. -/
theorem many_edges_of_dense_halves (G : SimpleGraph V) (hdense : DenseHalves G) :
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard := by
  by_contra h
  obtain ⟨S, hS, he⟩ := sparse_floor_half_of_few_edges G (Nat.le_of_not_gt h)
  exact (hdense S (by omega)).not_ge he

/-- Exact reduction: only the class with no independent set of size `2*n/5`
remains to be proved. No existence hypothesis is hidden in this equivalence. -/
theorem sparse_half_iff_small_independence (G : SimpleGraph V) :
    (G.CliqueFree 3 → SparseFloorHalf G) ↔
      (G.CliqueFree 3 →
        (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
        SparseFloorHalf G) := by
  constructor
  · exact fun h hG _ ↦ h hG
  · intro h hG
    classical
    by_cases hsmall : ∀ I : Set V, G.IsIndepSet I →
        5 * I.ncard < 2 * Fintype.card V
    · exact h hG hsmall
    · push Not at hsmall
      obtain ⟨I, hI, hi⟩ := hsmall
      exact sparse_floor_half_of_independent_two_fifths G hG ⟨I, hI, hi⟩

end SparseHalf
