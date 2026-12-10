import Submission.Base

/-! Counting oriented edges in induced subgraphs. -/

namespace T571.Regularize

open Finset SimpleGraph
open scoped Classical

variable {X : Type} (G : SimpleGraph X)

/-- Number of neighbors in a given vertex set. -/
noncomputable def into (s : Finset X) (x : X) : ℕ := (s.filter (G.Adj x)).card

/-- Oriented edges from `s` to `t`, counted with real coefficients. -/
noncomputable def arcs (s t : Finset X) : ℝ := ∑ x ∈ s, (into G t x : ℝ)

lemma arcs_nonneg (s t : Finset X) : 0 ≤ arcs G s t := by
  unfold arcs
  positivity

@[simp] lemma arcs_empty (t : Finset X) : arcs G ∅ t = 0 := by simp [arcs]
@[simp] lemma arcs_singleton (x : X) (t : Finset X) : arcs G {x} t = into G t x := by
  simp [arcs]

lemma arcs_swap (s t : Finset X) : arcs G s t = arcs G t s := by
  unfold arcs into
  norm_cast
  simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, G.adj_comm] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := s) (t := t))

lemma into_mono {s t : Finset X} (hst : s ⊆ t) (x : X) : into G s x ≤ into G t x :=
  Finset.card_le_card (filter_subset_filter _ hst)

lemma arcs_mono {s s' t t' : Finset X} (hs : s ⊆ s') (ht : t ⊆ t') :
    arcs G s t ≤ arcs G s' t' := by
  calc
    arcs G s t ≤ arcs G s t' := sum_le_sum fun x _ ↦ by exact_mod_cast into_mono G ht x
    _ ≤ arcs G s' t' := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity

lemma arcs_sdiff {s h : Finset X} (hh : h ⊆ s) (t : Finset X) :
    arcs G (s \ h) t + arcs G h t = arcs G s t := Finset.sum_sdiff hh

/-- Removing `h` costs at most twice the number of arcs out of `h`. -/
lemma delete_bound {s h : Finset X} (hh : h ⊆ s) :
    arcs G s s ≤ arcs G (s \ h) (s \ h) + 2 * arcs G h s := by
  have h₁ := arcs_sdiff G hh s
  have h₂ := arcs_sdiff G hh (s \ h)
  rw [arcs_swap G (s \ h) s] at h₁
  have h₃ : arcs G h (s \ h) ≤ arcs G h s := arcs_mono G (Subset.rfl) sdiff_subset
  linarith

lemma degree_induced (s : Finset X) (v : (s : Set X))
    [Fintype ((G.induce (s : Set X)).neighborSet v)] :
    (G.induce (s : Set X)).degree v = into G s v := by
  rw [← card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ (s : Set X)))]
  unfold into
  congr 1
  ext y
  rw [mem_map, mem_filter]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, (SimpleGraph.mem_neighborFinset (G.induce (s : Set X)) v z).mp hz⟩
  · rintro ⟨hy, hAdj⟩
    exact ⟨⟨y, hy⟩, (SimpleGraph.mem_neighborFinset (G.induce (s : Set X)) v _).mpr hAdj, rfl⟩

lemma arcs_univ [Fintype X] : arcs G univ univ = 2 * (ec G : ℝ) := by
  unfold arcs into ec
  simp_rw [← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Inclusion of the induced colored subgraph preserves a fit, including its global flip. -/
lemma fits_of_induce (D : Diagram) (c : X → Bool) (s : Finset X)
    (h : D.Fits (G.induce (s : Set X)) (fun x ↦ c x.val)) : D.Fits G c := by
  obtain ⟨f, hf, u, hu⟩ := h
  exact ⟨f.trans (Function.Embedding.subtype _), hf, u, hu⟩

/-- Sample exactly `k` elements without decreasing the average weight. When some
weight is below `a`, discard it and recurse; otherwise every `k`-sample works. -/
lemma sample {s : Finset X} (w : X → ℝ) (k : ℕ) (a : ℝ) (hk : k ≤ s.card)
    (ha : (s.card : ℝ) * a ≤ ∑ x ∈ s, w x) :
    ∃ t ⊆ s, t.card = k ∧ (k : ℝ) * a ≤ ∑ x ∈ t, w x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases heq : s.card = k
    · exact ⟨s, Subset.rfl, heq, heq ▸ ha⟩
    by_cases hall : ∀ x ∈ s, a ≤ w x
    · obtain ⟨t, hts, htk⟩ := exists_subset_card_eq hk
      refine ⟨t, hts, htk, ?_⟩
      simpa [htk, nsmul_eq_mul] using t.card_nsmul_le_sum w a (fun x hx ↦ hall x (hts hx))
    push Not at hall
    obtain ⟨x, hx, hw⟩ := hall
    have hc := card_erase_add_one hx
    have hc' : ((s.erase x).card : ℝ) + 1 = s.card := by exact_mod_cast hc
    have herase : ((s.erase x).card : ℝ) * a ≤ ∑ y ∈ s.erase x, w y := by
      rw [← hc', add_mul, one_mul, ← sum_erase_add s w hx] at ha
      linarith
    obtain ⟨t, ht, htk, htavg⟩ := ih (s.erase x) (erase_ssubset hx) (by omega) herase
    exact ⟨t, ht.trans (erase_subset ..), htk, htavg⟩

end T571.Regularize
