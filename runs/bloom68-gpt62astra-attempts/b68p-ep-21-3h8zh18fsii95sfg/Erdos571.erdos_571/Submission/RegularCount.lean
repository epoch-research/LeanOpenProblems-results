import Submission.Words

/-! Directed edge counts on vertex sets, for the almost-regular reduction. -/
namespace TurEx.Regular
open Finset SimpleGraph
open scoped Classical

variable {W : Type} (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Degree into `s`, including when the vertex is not in `s`. -/
def degIn (s : Finset W) (v : W) : ℕ := (s.filter (G.Adj v)).card

/-- Number of directed edges from `s` into `t`. In particular `mass G s s`
counts the edges of the subgraph on `s` twice. We compare these counts to real powers. -/
noncomputable def mass (s t : Finset W) : ℝ := (G.interedges s t).card

lemma mass_nonneg (s t : Finset W) : 0 ≤ mass G s t := Nat.cast_nonneg _

lemma mass_sum (s t : Finset W) : mass G s t = ∑ v ∈ s, (degIn G t v : ℝ) := by
  simp only [mass, interedges_def, degIn, card_filter, sum_product, Nat.cast_sum]

lemma mass_comm (s t : Finset W) : mass G s t = mass G t s := by
  unfold mass
  have := G.symm
  exact_mod_cast Rel.card_interedges_comm (r := G.Adj) s t

lemma mass_mono {s₁ s₂ t₁ t₂ : Finset W} (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) :
    mass G s₁ t₁ ≤ mass G s₂ t₂ := by
  unfold mass
  exact_mod_cast card_le_card (G.interedges_mono hs ht)

lemma mass_le_mul (s t : Finset W) : mass G s t ≤ (s.card : ℝ) * t.card := by
  unfold mass
  exact_mod_cast G.card_interedges_le_mul s t

@[simp] lemma mass_empty (t : Finset W) : mass G ∅ t = 0 := by simp [mass_sum]

@[simp] lemma mass_singleton (v : W) (t : Finset W) : mass G {v} t = degIn G t v := by
  simp [mass_sum]

lemma mass_univ [Fintype W] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  unfold mass
  rw [interedges_def, univ_product_univ]
  exact_mod_cast G.two_mul_card_edgeFinset.symm

lemma degIn_mono {s t : Finset W} (h : s ⊆ t) (v : W) : degIn G s v ≤ degIn G t v :=
  card_le_card (filter_subset_filter _ h)

lemma degree_induced [Fintype W] (s : Finset W) (v : s) :
    (G.induce (s : Set W)).degree v = degIn G s v := by
  classical
  unfold SimpleGraph.degree degIn
  refine Finset.card_bij (fun w _ ↦ (w : W)) ?_ ?_ ?_
  · intro w hw
    exact mem_filter.mpr ⟨w.property, (mem_neighborFinset (G.induce (s : Set W)) v w).mp hw⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · intro w hw
    obtain ⟨hw, hadj⟩ := mem_filter.mp hw
    exact ⟨⟨w, hw⟩, (mem_neighborFinset _ _ _).mpr hadj, rfl⟩

/-- Deleting `b` loses at most twice the mass from `b` into the old set. -/
lemma mass_delete {b s : Finset W} (hb : b ⊆ s) :
    mass G s s ≤ mass G (s \ b) (s \ b) + 2 * mass G b s := by
  have split (t : Finset W) : mass G (s \ b) t + mass G b t = mass G s t := by
    simp only [mass_sum, sum_sdiff hb]
  have h₁ := split s
  have h₂ := split (s \ b)
  rw [mass_comm G s (s \ b)] at h₂
  linarith [mass_mono G (Subset.rfl (s := b)) (sdiff_subset (s := s) (t := b))]

end TurEx.Regular
