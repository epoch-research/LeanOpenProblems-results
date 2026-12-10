import Submission.StarWindowHalfRows

/-!
# Two reservoirs at every fixed actual current graph

The public input consists only of a current simple graph, its actual bulk and
terminal rows, its actual induced gap, and the audited numeric gates. The
conclusion is a partition of original bulk labels. It plans reservoirs only;
no ambient edge is executed or permanently deleted by this theorem.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowReservoir
open StarWindow StarWindowPuncture StarWindowInduced StarWindowHalf
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A proved conclusion, NOT an input certificate: complementary current reservoirs
with quarter retention of every actual bulk/terminal access row. -/
structure CurrentPartition (U T : Finset V) (g : ℝ) (U₁ U₂ : Finset V) : Prop where
  terminals_outside : Disjoint U T
  cover : U₁ ∪ U₂ = U
  disjoint : Disjoint U₁ U₂
  nonempty₁ : U₁.Nonempty
  nonempty₂ : U₂.Nonempty
  gap₁ : HasGap (graph H U₁) (g / (2 ^ 14 : ℝ))
  gap₂ : HasGap (graph H U₂) (g / (2 ^ 14 : ℝ))
  rows₁ : ∀ v ∈ U ∪ T, (degreeWithin H U v : ℝ) / 4 ≤ (degreeWithin H U₁ v : ℝ)
  rows₂ : ∀ v ∈ U ∪ T, (degreeWithin H U v : ℝ) / 4 ≤ (degreeWithin H U₂ v : ℝ)

/-- Main local theorem. Both halves come from ONE original half-label sample.
No union is taken over other current graphs, possible histories, or future calls. -/
theorem exists_current_partition (U T : Finset V) (hne : U.Nonempty)
    (hUT : Disjoint U T) {N g : ℝ} (hn : Gates N g)
    (horder : (U.card : ℝ) ≤ N) (hterminals : (T.card : ℝ) ≤ N)
    (hdegree : ∀ v ∈ U, g ≤ (degreeWithin H U v : ℝ))
    (haccess : ∀ t ∈ T, g ≤ (degreeWithin H U t : ℝ))
    (hgap : HasGap (graph H U) g) :
    ∃ U₁ U₂ : Finset V, CurrentPartition H U T g U₁ U₂ := by
  letI : Nonempty (Vertex U) := Finset.nonempty_coe_sort.mpr hne
  let rows : Vertex (U ∪ T) → Finset (Vertex U) := fun v => access H U v
  have ho : (Fintype.card (Vertex U) : ℝ) ≤ N := by
    simpa only [Fintype.card_coe] using horder
  have hd (v : Vertex U) : g ≤ ((graph H U).degree v : ℝ) := by
    rw [degree_induce_eq_degreeWithin]
    exact hdegree v v.2
  have hr (v : Vertex (U ∪ T)) : g ≤ ((rows v).card : ℝ) := by
    dsimp [rows]
    rw [access_card]
    rcases Finset.mem_union.mp v.2 with hv | hv
    · exact hdegree v hv
    · exact haccess v hv
  have hc : (Fintype.card (Vertex (U ∪ T)) : ℝ) ≤ 2 * N := by
    have hcard : ((U ∪ T).card : ℝ) ≤ (U.card : ℝ) + T.card := by
      exact_mod_cast Finset.card_union_le U T
    simpa only [Fintype.card_coe] using (show ((U ∪ T).card : ℝ) ≤ 2 * N by linarith)
  obtain ⟨x, _, hx⟩ := exists_two_half_good (graph H U) hn ho hd hgap rows hr hc
  refine ⟨labels U (selected x), labels U (selected (complement x)), hUT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [selected_complement, ← labels_union, Finset.union_compl, labels_univ]
  · apply labels_disjoint
    rw [selected_complement]
    exact disjoint_compl_right
  · obtain ⟨v⟩ := hx.1.1.nonempty
    exact Finset.nonempty_coe_sort.mp ⟨labelsEquiv U (selected x) v⟩
  · obtain ⟨v⟩ := hx.2.1.nonempty
    exact Finset.nonempty_coe_sort.mp ⟨labelsEquiv U (selected (complement x)) v⟩
  · exact gap_iso (labelsIso H U (selected x)) hx.1.1.gap
  · exact gap_iso (labelsIso H U (selected (complement x))) hx.2.1.gap
  · intro v hv
    have hh := hx.1.2 ⟨v, hv⟩
    change ((access H U v).card : ℝ) / 4 ≤ StarWindowBernoulli.count (access H U v) x at hh
    rwa [access_card, count_access] at hh
  · intro v hv
    have hh := hx.2.2 ⟨v, hv⟩
    change ((access H U v).card : ℝ) / 4 ≤
      StarWindowBernoulli.count (access H U v) (complement x) at hh
    rwa [access_card, count_access] at hh

variable {H} {U T U₁ U₂ : Finset V} {g : ℝ}

lemma CurrentPartition.subset₁ (h : CurrentPartition H U T g U₁ U₂) : U₁ ⊆ U := by
  intro v hv
  rw [← h.cover]
  exact Finset.mem_union_left _ hv

lemma CurrentPartition.subset₂ (h : CurrentPartition H U T g U₁ U₂) : U₂ ⊆ U := by
  intro v hv
  rw [← h.cover]
  exact Finset.mem_union_right _ hv

/-- Exact quarter of the degree in the ACTUAL original current bulk. -/
lemma CurrentPartition.bulk_quarter₁ (h : CurrentPartition H U T g U₁ U₂)
    (v : Vertex U₁) :
    (degreeWithin H U v : ℝ) / 4 ≤ ((graph H U₁).degree v : ℝ) := by
  rw [degree_induce_eq_degreeWithin]
  exact h.rows₁ v (Finset.mem_union_left T (h.subset₁ v.2))

lemma CurrentPartition.bulk_quarter₂ (h : CurrentPartition H U T g U₁ U₂)
    (v : Vertex U₂) :
    (degreeWithin H U v : ℝ) / 4 ≤ ((graph H U₂).degree v : ℝ) := by
  rw [degree_induce_eq_degreeWithin]
  exact h.rows₂ v (Finset.mem_union_left T (h.subset₂ v.2))

/-- The downstream d*/8 minimum follows from the actual current d*/2 bound. -/
lemma CurrentPartition.bulk_eighth₁ (h : CurrentPartition H U T g U₁ U₂) {d : ℝ}
    (hd : ∀ v ∈ U, d / 2 ≤ (degreeWithin H U v : ℝ)) (v : Vertex U₁) :
    d / 8 ≤ ((graph H U₁).degree v : ℝ) := by
  have hq := h.bulk_quarter₁ v
  have hh := hd v (h.subset₁ v.2)
  linarith

lemma CurrentPartition.bulk_eighth₂ (h : CurrentPartition H U T g U₁ U₂) {d : ℝ}
    (hd : ∀ v ∈ U, d / 2 ≤ (degreeWithin H U v : ℝ)) (v : Vertex U₂) :
    d / 8 ≤ ((graph H U₂).degree v : ℝ) := by
  have hq := h.bulk_quarter₂ v
  have hh := hd v (h.subset₂ v.2)
  linarith

/-- Terminal access is measured in the current graph; reference degrees enter
only through a supplied, explicit comparison of that current row. -/
lemma CurrentPartition.terminal_eighth₁ (h : CurrentPartition H U T g U₁ U₂)
    (referenceDegree : V → ℝ)
    (ha : ∀ t ∈ T, referenceDegree t / 2 ≤ (degreeWithin H U t : ℝ))
    (t : V) (ht : t ∈ T) : referenceDegree t / 8 ≤ (degreeWithin H U₁ t : ℝ) := by
  have hq := h.rows₁ t (Finset.mem_union_right U ht)
  have hh := ha t ht
  linarith

lemma CurrentPartition.terminal_eighth₂ (h : CurrentPartition H U T g U₁ U₂)
    (referenceDegree : V → ℝ)
    (ha : ∀ t ∈ T, referenceDegree t / 2 ≤ (degreeWithin H U t : ℝ))
    (t : V) (ht : t ∈ T) : referenceDegree t / 8 ≤ (degreeWithin H U₂ t : ℝ) := by
  have hq := h.rows₂ t (Finset.mem_union_right U ht)
  have hh := ha t ht
  linarith

/-- Positive maintained subtype gaps give the actual connectivity needed by routing. -/
lemma CurrentPartition.connected₁ (h : CurrentPartition H U T g U₁ U₂) (hg : 0 < g) :
    (graph H U₁).Connected := by
  letI : Nonempty (Vertex U₁) := Finset.nonempty_coe_sort.mpr h.nonempty₁
  exact h.gap₁.connected _ (by positivity)

lemma CurrentPartition.connected₂ (h : CurrentPartition H U T g U₁ U₂) (hg : 0 < g) :
    (graph H U₂).Connected := by
  letI : Nonempty (Vertex U₂) := Finset.nonempty_coe_sort.mpr h.nonempty₂
  exact h.gap₂.connected _ (by positivity)

end StarWindowReservoir
