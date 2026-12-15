import Submission.Pentagon

/-! Necessary conditions in terms of the cardinalities in the original problem. -/

open Finset
noncomputable section
namespace Erdos128
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem uniform_edges (G : SimpleGraph V) : E G (uniform V) (uniform V) =
    2 * G.edgeSet.ncard * (10 / (Fintype.card V : ℝ)) ^ 2 := by
  classical
  have he : (G.induce Set.univ).edgeSet.ncard = G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    exact G.induceUnivIso.card_edgeFinset_eq
  have hp : pick (fun _ : V => (10 : ℝ) / Fintype.card V) Set.univ = uniform V := by
    funext i; simp [pick, uniform]
  rw [← hp, E_pick_const, he]

/-- A triangle-free counterexample would have strictly between 9% and 20%
of the square of its order in edges, independence ratio below 2/5, and
minimum degree at most 3/8 of its order. -/
theorem counterexample_range (cf : G.CliqueFree 3)
    (hd : ∀ s : Set V, 2 * s.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce s).edgeSet.ncard > Fintype.card V ^ 2) :
    9 * Fintype.card V ^ 2 < 100 * G.edgeSet.ncard ∧
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 ∧
    (∀ s : Set V, G.IsIndepSet s → 5 * s.ncard < 2 * Fintype.card V) ∧
    (∃ i, 8 * (G.neighborSet i).ncard ≤ 3 * Fintype.card V) := by
  classical
  have B := bad_of_counterexample cf hd
  obtain ⟨i, hi⟩ := B.low_vertex
  have : Nonempty V := ⟨i⟩
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have he := uniform_edges G
  have he' : E G (uniform V) (uniform V) * (Fintype.card V : ℝ)^2 =
      200 * (G.edgeSet.ncard : ℝ) := by rw [he]; field_simp; ring
  refine ⟨?_, ?_, ?_, i, ?_⟩
  · have h₁ := mul_lt_mul_of_pos_right B.lower18 (sq_pos_of_pos hn)
    rw [he'] at h₁
    have h : 9 * (Fintype.card V : ℝ)^2 < 100 * (G.edgeSet.ncard : ℝ) := by linarith
    exact_mod_cast h
  · have h₁ := mul_lt_mul_of_pos_right B.upper (sq_pos_of_pos hn)
    rw [he'] at h₁
    have h : 5 * (G.edgeSet.ncard : ℝ) < (Fintype.card V : ℝ)^2 := by linarith
    exact_mod_cast h
  · intro s hs
    have h := B.independent s hs
    unfold uniform at h; rw [mass_pick_const] at h
    field_simp at h
    have h' : 5 * (s.ncard : ℝ) < 2 * (Fintype.card V : ℝ) := by linarith
    exact_mod_cast h'
  · have h : nb G (uniform V) i = (G.neighborSet i).ncard * (10 / (Fintype.card V : ℝ)) := by
      simpa [nb, mass, pick, uniform] using mass_pick_const (10 / (Fintype.card V : ℝ)) (G.neighborSet i)
    rw [h] at hi; field_simp at hi
    have h' : 8 * ((G.neighborSet i).ncard : ℝ) ≤ 3 * (Fintype.card V : ℝ) := by linarith
    exact_mod_cast h'

end Erdos128
