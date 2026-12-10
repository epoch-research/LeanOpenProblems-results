import FormalConjecturesUtil

/-! # Degree trimming under a second moment bound -/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Erdos713.BoolNet

/-- First moment on the part above a positive cutoff is bounded by the second
moment on the whole set divided by the cutoff. -/
theorem sum_high_le_second_moment {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) {D : ℝ} (hD : 0 < D) :
    (∑ i ∈ s.filter (fun i => D < d i), d i) ≤ (∑ i ∈ s, (d i)^2) / D := by
  rw [le_div_iff₀ hD, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ s.filter (fun i => D < d i), (d i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hi', hi''⟩ := Finset.mem_filter.mp hi
      simpa [sq] using mul_le_mul_of_nonneg_left hi''.le (hd i hi')
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by
      intro i hi hi'; exact sq_nonneg _)

/-- Integral version which needs no positivity assumption on the cutoff. -/
theorem mul_sum_high_le_second_moment_nat {ι : Type*} (s : Finset ι)
    (d : ι → ℕ) (D : ℕ) :
    D * (∑ i ∈ s.filter (fun i => D < d i), d i) ≤ ∑ i ∈ s, (d i)^2 := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ s.filter (fun i => D < d i), (d i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [sq] using Nat.mul_le_mul_right (d i) (Finset.mem_filter.mp hi).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by simp)

/-- Deleting the edges touching a prescribed set isolates its vertices. The
number of deleted edges is at most the sum of their original degrees. -/
theorem exists_isolate_set {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ v ∈ S, J.degree v = 0) ∧
      G.edgeFinset.card ≤ J.edgeFinset.card + ∑ v ∈ S, G.degree v := by
  classical
  let E := S.biUnion fun v => G.incidenceFinset v
  let J := G.deleteEdges (E : Set (Sym2 V))
  let _ : DecidableRel J.Adj := fun _ _ => Classical.propDecidable _
  have hs : E ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp he
    exact G.incidenceFinset_subset v hve
  have hecard : E.card ≤ ∑ v ∈ S, G.degree v := by
    simpa [E] using (Finset.card_biUnion_le (s := S) (t := fun v => G.incidenceFinset v))
  refine ⟨J, deleteEdges_le _, ?_, ?_⟩
  · intro v hv
    apply (J.degree_eq_zero v).2
    intro w hadj
    obtain ⟨hw, hn⟩ := deleteEdges_adj.mp hadj
    apply hn
    exact Finset.mem_biUnion.mpr ⟨v, hv, (G.mem_incidenceFinset v _).2 <|
      G.mk'_mem_incidenceSet_iff.2 ⟨hw, Or.inl rfl⟩⟩
  · have heq : J.edgeFinset.card = G.edgeFinset.card - E.card := by
      rw [show J.edgeFinset = G.edgeFinset \ E from edgeFinset_deleteEdges E,
        Finset.card_sdiff_of_subset hs]
    have := Finset.card_le_card hs
    omega

/-- Prune a graph on the same vertex set, isolating its high-degree vertices,
with the edge loss estimated by its degree second moment. -/
theorem exists_degreeTrim_of_moment {V : Type*} [Fintype V] (G : SimpleGraph V)
    {D B : ℝ} (hD : 0 < D) (hmom : ∑ v, (G.degree v : ℝ)^2 ≤ B) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ v, (J.degree v : ℝ) ≤ D) ∧
      (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + B / D := by
  classical
  let S := Finset.univ.filter (fun v => D < (G.degree v : ℝ))
  obtain ⟨J,hJ,hiso,he⟩ := exists_isolate_set G S
  refine ⟨J,hJ,?_,?_⟩
  · intro v
    by_cases hv : v ∈ S
    · simpa [hiso v hv] using hD.le
    · have hdv : (G.degree v : ℝ) ≤ D := by simpa [S] using hv
      exact le_trans (by exact_mod_cast (degree_le_of_le (v := v) hJ)) hdv
  · have hsum : (∑ v ∈ S, (G.degree v : ℝ)) ≤ B / D :=
      (sum_high_le_second_moment Finset.univ (fun v => (G.degree v : ℝ))
        (by intros; positivity) hD).trans (div_le_div_of_nonneg_right hmom hD.le)
    have hcast : (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + ∑ v ∈ S, (G.degree v : ℝ) :=
      by exact_mod_cast he
    linarith

/-- Graph trimming at the natural `sqrt(t*n)` scale; `n*sqrt n` is `n^(3/2)`.
A preliminary edge deletion can be charged independently against this bound. -/
theorem exists_scaled_degreeTrim {n : ℕ} (G : SimpleGraph (Fin n))
    {t K M : ℝ} (hn : 0 < n) (ht : 0 < t) (hM : 0 < M)
    (hmom : ∑ v, (G.degree v : ℝ)^2 ≤ K * t * (n : ℝ)^2) :
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧
      (∀ v, (J.degree v : ℝ) ≤ M * Real.sqrt (t * n)) ∧
      (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card +
        (K/M) * Real.sqrt t * n * Real.sqrt n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD : 0 < M * Real.sqrt (t * n) := by positivity
  obtain ⟨J,hJ,hd,he⟩ := exists_degreeTrim_of_moment G hD hmom
  refine ⟨J,hJ,hd,?_⟩
  convert he using 2
  rw [eq_div_iff hD.ne', Real.sqrt_mul ht.le]
  field_simp
  rw [Real.sq_sqrt ht.le, Real.sq_sqrt hn'.le]
  ring

/-- Charge any initial deletion, then isolate the high-degree vertices of the
residual graph. Both operations retain the ambient vertex type. -/
theorem exists_scaled_degreeTrim_after {n : ℕ} {G I : SimpleGraph (Fin n)}
    (hIG : I ≤ G) {A t K M : ℝ} (hn : 0 < n) (ht : 0 < t) (hM : 0 < M)
    (hdel : (G.edgeFinset.card : ℝ) ≤ I.edgeFinset.card + A)
    (hmom : ∑ v, (I.degree v : ℝ)^2 ≤ K * t * (n : ℝ)^2) :
    ∃ J : SimpleGraph (Fin n), J ≤ I ∧ J ≤ G ∧
      (∀ v, (J.degree v : ℝ) ≤ M * Real.sqrt (t * n)) ∧
      (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + A +
        (K/M) * Real.sqrt t * n * Real.sqrt n := by
  obtain ⟨J,hJ,hd,he⟩ := exists_scaled_degreeTrim I hn ht hM hmom
  exact ⟨J,hJ,hJ.trans hIG,hd,by linarith⟩

end Erdos713.BoolNet
