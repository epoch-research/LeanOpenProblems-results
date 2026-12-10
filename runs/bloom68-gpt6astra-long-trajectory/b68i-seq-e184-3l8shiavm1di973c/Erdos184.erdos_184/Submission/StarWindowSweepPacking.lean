import Submission.StarWindowHostLabels

/-!
# Final physical packing and one-reference-at-a-time ownership

Tentative colors may collide. Only the FINAL connector table is required to
be disjoint within each reference, and later visits preserve previously
finalized reference edges. The packing bill adds private palettes once and
shared colors by the retained host-component bound: 16*sum m + q*r, not Q*r.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph StarWindowLocal StarWindowHost StarWindowSweep
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSweep
variable {V C H : Type*} [Fintype V] [Fintype C] [DecidableEq C] {G : SimpleGraph V}

/-- Explicit exact final edge ledger. Mandatory ownership and reference-edge
ownership are different columns, never merged by a shadow vertex. -/
theorem final_colors_disjoint
    (F : C → CycleFamily G) (mandatory : C → Set (Sym2 V))
    (reference : H → Set (Sym2 V)) (connector : H → C → Set (Sym2 V))
    (hexact : ∀ c e, (F c).Used e ↔ e ∈ mandatory c ∨ ∃ h, e ∈ connector h c)
    (hmandatory : Pairwise fun c d => Disjoint (mandatory c) (mandatory d))
    (havoid : ∀ c h, Disjoint (mandatory c) (reference h))
    (href : Pairwise fun i j => Disjoint (reference i) (reference j))
    (hsub : ∀ h c, connector h c ⊆ reference h)
    (hfinal : ∀ h, Pairwise fun c d => Disjoint (connector h c) (connector h d))
    {c d : C} (hcd : c ≠ d) {e : Sym2 V} (hc : (F c).Used e) (hd : (F d).Used e) : False := by
  rcases (hexact c e).mp hc with hc | ⟨i, hc⟩ <;>
    rcases (hexact d e).mp hd with hd | ⟨j, hd⟩
  · exact Set.disjoint_left.mp (hmandatory hcd) hc hd
  · exact Set.disjoint_left.mp (havoid c j) hc (hsub j d hd)
  · exact Set.disjoint_left.mp (havoid d i) hd (hsub i c hc)
  · by_cases hij : i = j
    · subst j
      exact Set.disjoint_left.mp (hfinal i hcd) hc hd
    · exact Set.disjoint_left.mp (href hij) (hsub i c hc) (hsub j d hd)

/-- The actual union of final simple-cycle subgraphs. -/
def packing (F : C → CycleFamily G) : Finset G.Subgraph := Finset.univ.biUnion fun c => (F c).pieces

lemma packing_cycles (F : C → CycleFamily G) :
    ∀ B ∈ packing F, PhysicalGraph.IsCycle B.coe := by
  intro B hB
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hB
  exact (F c).cycles B hc

lemma packing_disjoint (F : C → CycleFamily G)
    (hcross : ∀ c d, c ≠ d → ∀ e, (F c).Used e → (F d).Used e → False) :
    Set.PairwiseDisjoint (packing F : Set G.Subgraph) Subgraph.edgeSet := by
  intro A hA B hB hAB
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hA
  obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hB
  by_cases hcd : c = d
  · subst d; exact (F c).edges_disjoint hc hd hAB
  · exact Set.disjoint_left.mpr fun e heA heB => hcross c d hcd e ⟨A, hc, heA⟩ ⟨B, hd, heB⟩

lemma packing_card (F : C → CycleFamily G)
    (hcross : ∀ c d, c ≠ d → ∀ e, (F c).Used e → (F d).Used e → False) :
    (packing F).card = ∑ c, (F c).pieces.card := by
  apply Finset.card_biUnion
  intro c _ d _ hcd
  apply Finset.disjoint_left.mpr
  intro B hc hd
  obtain ⟨v⟩ := ((F c).cycles B hc).1.nonempty
  obtain ⟨e, he, _⟩ := (F c).cycle_incident hc v.property
  exact hcross c d hcd e ⟨B, hc, he⟩ ⟨B, hd, he⟩

lemma packing_edges (F : C → CycleFamily G) (e : Sym2 V) :
    (∃ B ∈ packing F, e ∈ B.edgeSet) ↔ ∃ c, (F c).Used e := by
  constructor
  · rintro ⟨B, hB, he⟩
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hB
    exact ⟨c, B, hc, he⟩
  · rintro ⟨c, B, hc, he⟩
    exact ⟨B, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hc⟩, he⟩

/-- Exact unique actual cycle ownership, useful for selected-incidence debt. -/
lemma packing_unique_owner (F : C → CycleFamily G)
    (hcross : ∀ c d, c ≠ d → ∀ e, (F c).Used e → (F d).Used e → False)
    {e : Sym2 V} (he : ∃ c, (F c).Used e) :
    ∃! B : G.Subgraph, B ∈ packing F ∧ e ∈ B.edgeSet := by
  obtain ⟨B, hB, heB⟩ := (packing_edges F e).mpr he
  refine ⟨B, ⟨hB, heB⟩, ?_⟩
  intro A hA
  by_contra hAB
  exact Set.disjoint_left.mp (packing_disjoint F hcross hA.1 hB hAB) hA.2 heB

/-- Pointwise preservation through all later visits. No probability law is
conditioned on a successful host choice in this deterministic theorem. -/
theorem finalized_edge_persists (r : ℕ) (used : ℕ → C → Sym2 V → Prop)
    (reference : Fin r → Set (Sym2 V))
    (hpreserve : ∀ (i : Fin r) j, i.val < j → j < r → ∀ c e, e ∈ reference i →
      (used (j + 1) c e ↔ used j c e)) (i : Fin r) (c : C) {e : Sym2 V} (he : e ∈ reference i) :
    used r c e ↔ used (i.val + 1) c e := by
  have aux : ∀ j, i.val + 1 ≤ j → j ≤ r → (used j c e ↔ used (i.val + 1) c e) := by
    intro j
    induction j with
    | zero => intro hj; omega
    | succ j ih =>
      intro hj hjr
      by_cases hbase : j + 1 = i.val + 1
      · rw [hbase]
      · have hj' : i.val + 1 ≤ j := by omega
        exact (hpreserve i j (by omega) (by omega) c e he).trans (ih hj' (by omega))
  exact aux r (by omega) le_rfl

/-- Final reference disjointness needs only the per-reference visit verdict
plus later edge preservation; earlier tentative collisions are permitted. -/
theorem finalized_colors_disjoint (r : ℕ) (used : ℕ → C → Sym2 V → Prop)
    (reference : Fin r → Set (Sym2 V))
    (hpreserve : ∀ (i : Fin r) j, i.val < j → j < r → ∀ c e, e ∈ reference i →
      (used (j + 1) c e ↔ used j c e))
    (hvisit : ∀ i : Fin r, ∀ c d, c ≠ d → ∀ e ∈ reference i,
      used (i.val + 1) c e → used (i.val + 1) d e → False)
    (i : Fin r) {c d : C} (hcd : c ≠ d) {e : Sym2 V} (he : e ∈ reference i)
    (hc : used r c e) (hd : used r d e) : False :=
  hvisit i c d hcd e he ((finalized_edge_persists r used reference hpreserve i c he).mp hc)
    ((finalized_edge_persists r used reference hpreserve i d he).mp hd)

section Palette
variable [Fintype H] [DecidableEq H] (m : H → ℕ) (q : ℕ)

/-- Private colors are indexed once at their source; shared colors once globally. -/
abbrev Palette := (Σ h, Fin (16 * m h)) ⊕ Fin q

/-- The final actual edge-disjoint simple-cycle family has the audited bill. -/
theorem physical_palette_packing (F : Palette m q → CycleFamily G)
    (hcross : ∀ c d, c ≠ d → ∀ e, (F c).Used e → (F d).Used e → False)
    (hprivate : ∀ h c, (F (.inl ⟨h, c⟩)).pieces.card ≤ 1)
    (hshared : ∀ c, (F (.inr c)).pieces.card ≤ Fintype.card H) :
    (∀ B ∈ packing F, PhysicalGraph.IsCycle B.coe) ∧
    Set.PairwiseDisjoint (packing F : Set G.Subgraph) Subgraph.edgeSet ∧
    (packing F).card ≤ 16 * (∑ h, m h) + q * Fintype.card H ∧
    (∀ e, (∃ B ∈ packing F, e ∈ B.edgeSet) ↔ ∃ c, (F c).Used e) := by
  refine ⟨packing_cycles F, packing_disjoint F hcross, ?_, packing_edges F⟩
  rw [packing_card F hcross, Fintype.sum_sum_type, Fintype.sum_sigma]
  exact palette_bill m q (fun h c => (F (.inl ⟨h, c⟩)).pieces.card)
    (fun c => (F (.inr c)).pieces.card) hprivate hshared
end Palette
end StarWindowSweep
