import Submission.StarWindowPeelingBudget

/-!
# Original full-star planning graphs and terminal core gaps

The planning graph keeps exactly the original edges incident with the eligible
set, on its closed support. Neither ambient evenness nor ambient connectedness
is used. Bad eligible labels will be excluded only from sampling, not from this
reference graph. Helpers have no ambient degree restriction.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph of all ORIGINAL star edges at `P`, restricted to `Ω`. -/
def fullStarGraph (Ω P : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∈ Ω ∧ w ∈ Ω ∧ (v ∈ P ∨ w ∈ P)
  symm := ⟨by intro v w h; exact ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨by intro v h; exact G.irrefl h.1⟩

instance (Ω P : Finset V) : DecidableRel (fullStarGraph G Ω P).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

lemma fullStarGraph_le (Ω P : Finset V) : fullStarGraph G Ω P ≤ G := fun _ _ h => h.1

lemma fullStarGraph_adj_eligible (Ω P : Finset V) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) {v w : V} (hv : v ∈ P) :
    (fullStarGraph G Ω P).Adj v w ↔ G.Adj v w := by
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, hP hv, hclosed v hv w h, Or.inl hv⟩

lemma fullStarGraph_neighbor_eligible (Ω P : Finset V) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) {v : V} (hv : v ∈ P) :
    (fullStarGraph G Ω P).neighborFinset v = G.neighborFinset v := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, fullStarGraph_adj_eligible G Ω P hP hclosed hv]

lemma fullStarGraph_degree_eligible (Ω P : Finset V) (hP : P ⊆ Ω)
    (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω) {v : V} (hv : v ∈ P) :
    (fullStarGraph G Ω P).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    fullStarGraph_neighbor_eligible G Ω P hP hclosed hv,
    SimpleGraph.card_neighborFinset_eq_degree]

lemma fullStarGraph_helper_independent (Ω P : Finset V) {v w : V}
    (hv : v ∉ P) (hw : w ∉ P) : ¬(fullStarGraph G Ω P).Adj v w := by
  rintro ⟨_, _, _, h | h⟩
  · exact hv h
  · exact hw h

lemma degree_induce_eq_degreeWithin (U : Finset V) (v : (↑U : Set V)) :
    (G.induce (↑U : Set V)).degree v = degreeWithin G U v := by
  have h := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce (G := G) v)
  simp only [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree, Finset.toFinset_coe] at h
  convert h using 1
  · congr 1
    exact Subsingleton.elim _ _
  · rfl

lemma boundary_induce_eq_cut (U : Finset V) (S : Finset (↑U : Set V)) :
    boundarySize (G.induce (↑U : Set V)) S =
      (cutEdges G U (S.image Subtype.val)).card := by
  classical
  rw [card_cutEdges, boundarySize]
  apply Finset.card_bij (fun e _ => ((e.1 : V), (e.2 : V)))
  · intro e he
    have he' := Rel.mem_interedges_iff.mp he
    apply Rel.mem_interedges_iff.mpr
    refine ⟨Finset.mem_image.mpr ⟨e.1, he'.1, rfl⟩, ?_, he'.2.2⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨e.2.property, ?_⟩
    intro him
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp him
    have heq' : w = e.2 := Subtype.ext heq
    exact (Finset.mem_compl.mp he'.2.1) (heq' ▸ hw)
  · intro e he f hf heq
    exact Prod.ext (Subtype.ext (Prod.mk.inj heq).1) (Subtype.ext (Prod.mk.inj heq).2)
  · intro e he
    have he' := Rel.mem_interedges_iff.mp he
    obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp he'.1
    let w : (↑U : Set V) := ⟨e.2, (Finset.mem_sdiff.mp he'.2.1).1⟩
    refine ⟨(v, w), ?_, ?_⟩
    · apply Rel.mem_interedges_iff.mpr
      refine ⟨hv, Finset.mem_compl.mpr ?_, ?_⟩
      · intro hw
        exact (Finset.mem_sdiff.mp he'.2.1).2 (Finset.mem_image.mpr ⟨w, hw, rfl⟩)
      · change G.Adj (v : V) e.2
        simpa only [hev] using he'.2.2
    · exact Prod.ext hev rfl

lemma IsCore.cardExpansion {d a : ℝ} {U : Finset V} (h : IsCore G d a U) :
    CardExpansion (G.induce (↑U : Set V)) a := by
  classical
  intro S hsmall
  have hcard : (S.image Subtype.val).card = S.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hSU : S.image Subtype.val ⊆ U := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact w.property
  have htype : Fintype.card (↑U : Set V) = U.card := Fintype.card_coe U
  have hs : 2 * (S.image Subtype.val).card ≤ U.card := by
    simpa only [hcard, htype] using hsmall
  simpa only [boundary_induce_eq_cut, hcard] using h.expansion _ hSU hs

/-- Terminal cut tests are discharged by the proved finite Cheeger theorem. -/
theorem IsCore.hasGap {d a N : ℝ} {U : Finset V} (h : IsCore G d a U)
    (ha : 0 ≤ a) (hN : 0 < N) (horder : (U.card : ℝ) ≤ N) :
    HasGap (G.induce (↑U : Set V)) (a ^ 2 / (2 * N)) := by
  classical
  apply hasGap_of_cardExpansion _ ha hN (h.cardExpansion G)
  intro v
  have htype : Fintype.card (↑U : Set V) = U.card := Fintype.card_coe U
  have hdeg : ((G.induce (↑U : Set V)).degree v : ℝ) < U.card := by
    exact_mod_cast (by simpa only [htype] using
      (G.induce (↑U : Set V)).degree_lt_card_verts v)
  exact hdeg.le.trans horder

lemma HasGap.eq_of_energy_zero {γ : ℝ} (hgap : HasGap G γ) (hγ : 0 < γ)
    (f : V → ℝ) (he : energy G f = 0) (v w : V) : f v = f w := by
  have hv : variance Finset.univ f = 0 := by
    have h := hgap f
    rw [he] at h
    have hnonneg := variance_nonneg Finset.univ f
    nlinarith
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun x (_ : x ∈ (Finset.univ : Finset V)) => sq_nonneg (f x - setMean Finset.univ f))).mp hv
  have hv' := hh v (Finset.mem_univ _)
  have hw' := hh w (Finset.mem_univ _)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hv')).trans
    (sub_eq_zero.mp (sq_eq_zero_iff.mp hw')).symm

/-- Positive actual Rayleigh gap forces connectedness on a nonempty finite type. -/
theorem HasGap.connected [Nonempty V] {γ : ℝ} (hgap : HasGap G γ) (hγ : 0 < γ) : G.Connected := by
  classical
  apply SimpleGraph.Connected.mk
  intro u w
  by_contra hn
  let f : V → ℝ := fun v => if G.Reachable u v then 1 else 0
  have he : energy G f = 0 := by
    rw [energy_eq_lapMatrix, SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj]
    intro v z hvz
    have hiff : G.Reachable u v ↔ G.Reachable u z :=
      ⟨fun h => h.trans hvz.reachable, fun h => h.trans hvz.symm.reachable⟩
    simp only [f, hiff]
  have h := hgap.eq_of_energy_zero G hγ f he u w
  simpa [f, hn] using h

/-- Final cores are connected, proved rather than inherited from the planning graph. -/
theorem IsCore.connected {d a : ℝ} {U : Finset V} (h : IsCore G d a U) (ha : 0 < a) :
    (G.induce (↑U : Set V)).Connected := by
  classical
  letI : Nonempty (↑U : Set V) := h.nonempty.to_subtype
  have hN : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr h.nonempty
  exact (h.hasGap G ha.le hN le_rfl).connected _ (by positivity)

end StarWindow
