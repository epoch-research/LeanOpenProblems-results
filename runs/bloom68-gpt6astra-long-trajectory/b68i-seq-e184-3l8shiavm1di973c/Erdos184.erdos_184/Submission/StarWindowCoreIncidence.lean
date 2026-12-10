import Submission.StarWindowCoreGraph

/-!
# Eligible incidence accounting against the original loss ledger

The handshaking charge is at most two per original edge, including edges with
two eligible endpoints. No bound on an ambient helper star appears here.
External eligible degree is measured in the ORIGINAL graph, not in a sampling
subgraph. Whole-core discards will use this same ledger only for retained
anchor incidences.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of edges in an actual original-edge ledger incident with one label. -/
def incidence (L : Finset (Sym2 V)) (v : V) : ℕ := (L.filter fun e => v ∈ e).card

/-- Original neighbors outside one reference support. -/
def externalDegree (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) : ℕ :=
  (G.neighborFinset v \ U).card

lemma sum_incidence (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset (Sym2 V)) (hL : L ⊆ G.edgeFinset) : ∑ v, incidence L v = 2 * L.card := by
  classical
  have hrow (v : V) : incidence L v = ∑ e ∈ L, if v ∈ e then 1 else 0 := by
    simp [incidence]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hcol (e : Sym2 V) : (∑ v : V, if v ∈ e then 1 else 0) = e.toFinset.card := by
    have hset : (Finset.univ.filter fun v => v ∈ e) = e.toFinset := by
      ext v
      simp
    simp only [Finset.sum_boole, hset, Nat.cast_id]
  simp_rw [hcol]
  calc
    (∑ e ∈ L, e.toFinset.card) = ∑ _ ∈ L, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset (hL he))
    _ = _ := by simp [mul_comm]

lemma sum_incidence_real (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset (Sym2 V)) (hL : L ⊆ G.edgeFinset) :
    (∑ v, (incidence L v : ℝ)) = 2 * (L.card : ℝ) := by
  exact_mod_cast sum_incidence G L hL

lemma card_le_incidence {L : Finset (Sym2 V)} {K : Finset V} (v : V)
    (hK : ∀ w ∈ K, s(v, w) ∈ L) : K.card ≤ incidence L v := by
  have hsub : K.image (fun w => s(v, w)) ⊆ L.filter (fun e => v ∈ e) := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr ⟨hK w hw, by simp⟩
  have hinj : Function.Injective (fun w : V => s(v, w)) := by
    intro x y h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  simpa only [incidence, Finset.card_image_of_injective _ hinj] using Finset.card_le_card hsub

lemma degreeWithin_add_external (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : degreeWithin G U v + externalDegree G U v = G.degree v := by
  simpa only [degreeWithin, externalDegree, SimpleGraph.card_neighborFinset_eq_degree] using
    Finset.card_inter_add_card_sdiff (G.neighborFinset v) U

namespace Peeling

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d a : ℝ} {Ω : Finset V}

lemma core_unique (T : Peeling G d a Ω) {U W : Finset V} (hU : U ∈ T.cores)
    (hW : W ∈ T.cores) {v : V} (hvU : v ∈ U) (hvW : v ∈ W) : U = W := by
  by_contra hn
  exact (Finset.disjoint_left.mp (T.cores_disjoint hU hW hn)) hvU hvW

lemma mem_kept_iff (T : Peeling G d a Ω) (v w : V) :
    s(v, w) ∈ T.kept ↔ G.Adj v w ∧ ∃ U ∈ T.cores, v ∈ U ∧ w ∈ U := by
  simp only [kept, Finset.mem_biUnion, mem_internalEdges]
  aesop

lemma mem_kept_at_core (T : Peeling G d a Ω) {U : Finset V} (hU : U ∈ T.cores)
    {v : V} (hv : v ∈ U) (w : V) : s(v, w) ∈ T.kept ↔ G.Adj v w ∧ w ∈ U := by
  rw [T.mem_kept_iff]
  constructor
  · rintro ⟨ha, W, hW, hvW, hw⟩
    have he := T.core_unique hW hU hvW hv
    exact ⟨ha, he ▸ hw⟩
  · rintro ⟨ha, hw⟩
    exact ⟨ha, U, hU, hv, hw⟩

lemma trimmed_not_in_core (T : Peeling G d a Ω) {v : V} (hv : v ∈ T.trimmed)
    {U : Finset V} (hU : U ∈ T.cores) : v ∉ U := by
  intro hvU
  exact (Finset.disjoint_left.mp T.trimmed_disjoint_cores) hv
    (Finset.mem_biUnion.mpr ⟨U, hU, hvU⟩)

lemma loss_subset_edges (T : Peeling G d a Ω) : T.loss ⊆ G.edgeFinset :=
  Finset.sdiff_subset.trans (internalEdges_subset G Ω)

/-- The entire original planning row of a trimmed label is in the loss ledger. -/
lemma trimmed_row_lost (T : Peeling G d a Ω) {v w : V} (hv : v ∈ T.trimmed)
    (hw : w ∈ Ω) (ha : G.Adj v w) : s(v, w) ∈ T.loss := by
  apply Finset.mem_sdiff.mpr
  refine ⟨(mem_internalEdges G Ω v w).mpr ⟨ha, T.trimmed_subset hv, hw⟩, ?_⟩
  intro hk
  obtain ⟨_, U, hU, hvU, _⟩ := (T.mem_kept_iff v w).mp hk
  exact T.trimmed_not_in_core hv hU hvU

/-- An external edge of a surviving core was lost before whole-core discards. -/
lemma external_row_lost (T : Peeling G d a Ω) {U : Finset V} (hU : U ∈ T.cores)
    {v w : V} (hv : v ∈ U) (hw : w ∈ Ω) (hwU : w ∉ U) (ha : G.Adj v w) :
    s(v, w) ∈ T.loss := by
  apply Finset.mem_sdiff.mpr
  refine ⟨(mem_internalEdges G Ω v w).mpr ⟨ha, T.cores_subset U hU hv, hw⟩, ?_⟩
  intro hk
  exact hwU ((T.mem_kept_at_core hU hv w).mp hk).2

end Peeling

variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (Ω P : Finset V) (hP : P ⊆ Ω)
variable (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)

include hP hclosed

/-- A trimmed eligible star is fully paid; helpers are not used in this inequality. -/
lemma eligible_trimmed_degree_le_loss {d a : ℝ}
    (T : Peeling (fullStarGraph G Ω P) d a Ω) {v : V}
    (hvP : v ∈ P) (hvT : v ∈ T.trimmed) : G.degree v ≤ incidence T.loss v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_incidence
  intro w hw
  have ha := (G.mem_neighborFinset v w).mp hw
  exact T.trimmed_row_lost hvT (hclosed v hvP w ha)
    ((fullStarGraph_adj_eligible G Ω P hP hclosed hvP).mpr ha)

/-- Retained or not-yet-discarded eligible external incidences use the OLD loss,
not a fictitious bound on all discarded-core edges. -/
lemma eligible_external_le_loss {d a : ℝ}
    (T : Peeling (fullStarGraph G Ω P) d a Ω) {U : Finset V} (hU : U ∈ T.cores)
    {v : V} (hvP : v ∈ P) (hvU : v ∈ U) : externalDegree G U v ≤ incidence T.loss v := by
  apply card_le_incidence
  intro w hw
  have hw' := Finset.mem_sdiff.mp hw
  have ha := (G.mem_neighborFinset v w).mp hw'.1
  exact T.external_row_lost hU hvU (hclosed v hvP w ha) hw'.2
    ((fullStarGraph_adj_eligible G Ω P hP hclosed hvP).mpr ha)

/-- Exact full-original-star degree deficit, with no erasure of bad anchors. -/
lemma eligible_reference_degree_add_external {U : Finset V} {v : V} (hv : v ∈ P) :
    degreeWithin (fullStarGraph G Ω P) U v + externalDegree G U v = G.degree v := by
  unfold degreeWithin
  rw [fullStarGraph_neighbor_eligible G Ω P hP hclosed hv]
  exact degreeWithin_add_external G U v

end StarWindow
