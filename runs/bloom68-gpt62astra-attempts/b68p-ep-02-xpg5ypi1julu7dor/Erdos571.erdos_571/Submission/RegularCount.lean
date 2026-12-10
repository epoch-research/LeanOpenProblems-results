import Submission.Common

/-! Directed edge counts for the almost-regularization argument.  Counting both orientations
makes it possible to do all the pruning on vertex finsets of the original graph. -/

namespace E571.Regular
open Finset SimpleGraph

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbors in `t`, whether or not the vertex itself belongs to `t`. -/
def degIn (t : Finset V) (v : V) : ℕ := (t.filter (G.Adj v)).card

/-- Number of directed edges from `s` to `t`, viewed as a real number. -/
def mass (s t : Finset V) : ℝ := (G.interedges s t).card

lemma mass_nonneg (s t : Finset V) : 0 ≤ mass G s t := Nat.cast_nonneg _

@[simp] lemma mass_empty (t : Finset V) : mass G ∅ t = 0 := by simp [mass]

lemma mass_comm (s t : Finset V) : mass G s t = mass G t s := by
  have := G.symm
  exact congrArg Nat.cast (Rel.card_interedges_comm (r := G.Adj) s t)

lemma mass_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    mass G s t ≤ mass G s' t' :=
  Nat.cast_le.mpr (card_le_card (G.interedges_mono hs ht))

lemma mass_le_mul (s t : Finset V) : mass G s t ≤ (s.card : ℝ) * t.card := by
  unfold mass
  exact_mod_cast G.card_interedges_le_mul s t

lemma mass_univ [Fintype V] : mass G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  unfold mass
  exact_mod_cast (by simpa [G.interedges_def] using G.two_mul_card_edgeFinset.symm :
    (G.interedges univ univ).card = 2 * G.edgeFinset.card)

lemma mass_eq_sum (s t : Finset V) : mass G s t = ∑ v ∈ s, (degIn G t v : ℝ) := by
  unfold mass
  norm_cast
  simp only [degIn, G.interedges_def, card_filter, sum_product]

lemma degIn_mono {s t : Finset V} (h : s ⊆ t) (v : V) : degIn G s v ≤ degIn G t v :=
  card_le_card (filter_subset_filter _ h)

private lemma mass_cover_left {s u t : Finset V} [DecidableEq V] (hs : s ⊆ u ∪ t)
    (a : Finset V) : mass G s a ≤ mass G u a + mass G t a := by
  have sub : G.interedges s a ⊆ G.interedges u a ∪ G.interedges t a := by
    intro e he
    obtain ⟨hx, hy, hxy⟩ := G.mem_interedges_iff.mp he
    rcases mem_union.mp (hs hx) with hu | ht
    · exact mem_union_left _ (G.mem_interedges_iff.mpr ⟨hu,hy,hxy⟩)
    · exact mem_union_right _ (G.mem_interedges_iff.mpr ⟨ht,hy,hxy⟩)
  unfold mass
  exact_mod_cast (card_le_card sub).trans (card_union_le ..)

/-- Removing `u` costs at most twice the mass from `u` into the current vertex set. -/
lemma mass_remove [DecidableEq V] {s t u : Finset V} (ht : t ⊆ s) (hs : s ⊆ t ∪ u) :
    mass G s s ≤ mass G t t + 2 * mass G u s := by
  have h₁ := mass_cover_left G hs s
  have h₂ := mass_cover_left G hs t
  rw [mass_comm G s t] at h₂
  have h₃ := mass_mono G (Subset.rfl : u ⊆ u) ht
  linarith

/-- If the directed edge count exceeds `2*c` per vertex, the induced graph has a nonempty
`c`-core. Maximize an edge surplus; erasing any vertex cannot increase it. -/
lemma prune (l : Finset V) (c : ℝ) (hl : 2 * c * l.card < mass G l l) :
    ∃ t ⊆ l, t.Nonempty ∧ ∀ v ∈ t, c ≤ degIn G t v := by
  classical
  let f (t : Finset V) := mass G t t - 2 * c * t.card
  obtain ⟨t, ht, hmax⟩ := exists_max_image l.powerset f l.powerset_nonempty
  have htl := mem_powerset.mp ht
  have hf : 0 < f t := (sub_pos.mpr hl).trans_le (hmax l (mem_powerset.mpr Subset.rfl))
  have hne : t.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    simp [h, f] at hf
  refine ⟨t, htl, hne, ?_⟩
  intro v hv
  have he := hmax (t.erase v) (mem_powerset.mpr ((erase_subset v t).trans htl))
  have hcov : t ⊆ t.erase v ∪ {v} := by grind
  have hm := mass_remove G (erase_subset v t) hcov
  rw [mass_eq_sum G {v}, sum_singleton] at hm
  have hcard : ((t.erase v).card : ℝ) + 1 = t.card := by
    exact_mod_cast card_erase_add_one hv
  dsimp only [f] at he
  nlinarith [congrArg (fun z : ℝ ↦ 2*c*z) hcard]

open scoped Classical in
/-- Relabel an induced graph on a vertex finset by `Fin`, preserving its degrees and
retaining the actual copy map into the original graph. -/
lemma relabel [Fintype V] (s : Finset V) :
    ∃ H : SimpleGraph (Fin s.card), H ⊑ G ∧
      ∀ i, H.degree i = degIn G s (s.equivFin.symm i) := by
  classical
  let J := G.induce (s : Set V)
  let e := s.equivFin.symm
  let φ := SimpleGraph.Iso.comap e J
  let _ : DecidableRel (J.comap e).Adj := fun _ _ ↦ Classical.propDecidable _
  refine ⟨J.comap e, φ.isContained.trans (Copy.induce G (s : Set V)).isContained, ?_⟩
  intro i
  refine (φ.degree_eq i).symm.trans ?_
  change (G.induce (s : Set V)).degree (e i) = _
  have h := congrArg Finset.card (G.map_neighborFinset_induce (s := (s : Set V)) (e i))
  rw [card_map, card_neighborFinset_eq_degree, toFinset_coe] at h
  trans (G.neighborFinset (e i) ∩ s).card
  · convert! h using 2
  apply congrArg Finset.card
  ext v
  simp [e, and_comm]

end E571.Regular
