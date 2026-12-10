import Submission.E713.MildSampling

/-! # Isolating high-degree vertices at the same order

The handshaking bound controls how many vertices are high. To bound the cost of
isolating them, use `MildProof.incidentEdges_le_suborder`: sampling from their
complement counts internal edges just once and uses the extremal bound at `2j`,
where `j` is the number of high vertices. No density-record hypothesis is used.
-/

namespace E713.TrimProof
open Finset SimpleGraph MildProof
noncomputable section

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num), Real.rpow_one]

variable {V : Type*} [Fintype V]

open Classical in
/-- The cutoff is tested in the original graph, before any edge is removed. -/
def high (G : SimpleGraph V) (d : ℝ) : Finset V :=
  univ.filter fun v ↦ d < (G.degree v : ℝ)

/-- Delete the incident edges, not the vertices. -/
def prune (G : SimpleGraph V) (d : ℝ) : SimpleGraph V :=
  G.deleteEdges (incidentEdges G (high G d) : Set (Sym2 V))

lemma prune_le (G : SimpleGraph V) (d : ℝ) : prune G d ≤ G := G.deleteEdges_le _

open Classical in
lemma prune_degree (G : SimpleGraph V) {d : ℝ} (hd : 0 ≤ d) (v : V) :
    ((prune G d).degree v : ℝ) ≤ d := by
  by_cases hv : v ∈ high G d
  · have h : (prune G d).IsIsolated v := by
      intro w hw
      obtain ⟨hadj, hnot⟩ := deleteEdges_adj.mp hw
      exact hnot (mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, fun hdis ↦
        disjoint_left.mp hdis (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v w)) hv⟩)
    simpa only [h.degree_eq_zero, Nat.cast_zero] using hd
  · have h : (G.degree v : ℝ) ≤ d := by simpa [high] using hv
    exact (Nat.cast_le.mpr (degree_le_of_le (v := v) (prune_le G d))).trans h

open Classical in
lemma cost_eq (G : SimpleGraph V) (d : ℝ) :
    (G.edgeFinset.card : ℝ) - (prune G d).edgeFinset.card = (incidentEdges G (high G d)).card := by
  have hs : incidentEdges G (high G d) ⊆ G.edgeFinset := filter_subset _ _
  rw [prune, edgeFinset_deleteEdges, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  ring

open Classical in
lemma high_card_mul (G : SimpleGraph V) (d : ℝ) :
    ((high G d).card : ℝ) * d ≤ 2 * (G.edgeFinset.card : ℝ) := by
  calc
    _ = ∑ _v ∈ high G d, d := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ high G d, (G.degree v : ℝ) := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
    _ ≤ ∑ v : V, (G.degree v : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = _ := by exact_mod_cast G.sum_degrees_eq_twice_card_edges

variable {n : ℕ}

open Classical in
/-- The hereditary bound gives a cost of at most `4 C n √j` for any `j`-set
occupying at most half the vertices. The empty set costs zero even at order zero. -/
theorem incident_bound {G : SimpleGraph (Fin n)} (hf : J.Free G) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ m : ℕ, (extremalNumber m J : ℝ) ≤ C * (m : ℝ) ^ ((3 : ℝ) / 2))
    (s : Finset (Fin n)) (hs : 2 * s.card ≤ n) :
    ((incidentEdges G s).card : ℝ) ≤ 4 * C * n * Real.sqrt s.card := by
  by_cases hj : s.card = 0
  · simp [card_eq_zero.mp hj, incidentEdges]
  have hjpos : (0 : ℝ) < s.card := by exact_mod_cast Nat.pos_of_ne_zero hj
  have hsamp := incidentEdges_le_suborder hf s (by simpa using hs)
  rw [Fintype.card_fin] at hsamp
  have hpow : (((2 * s.card : ℕ) : ℝ) ^ ((3 : ℝ) / 2)) ≤ 4 * s.card * Real.sqrt s.card := by
    push_cast
    rw [rpow_three_halves (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * s.card) * (2 * Real.sqrt s.card) := by
        gcongr
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      _ = _ := by ring
  apply le_of_mul_le_mul_left (a := (s.card : ℝ)) _ hjpos
  calc
    _ ≤ (n : ℝ) * (extremalNumber (2 * s.card) J : ℝ) := by exact_mod_cast hsamp
    _ ≤ n * (C * (4 * s.card * Real.sqrt s.card)) :=
      mul_le_mul_of_nonneg_left ((bound _).trans (mul_le_mul_of_nonneg_left hpow hC)) (by positivity)
    _ = _ := by ring

end
end E713.TrimProof
