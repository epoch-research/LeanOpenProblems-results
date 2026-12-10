import Submission.RoutingDefs

/-! Choose a representative of each physical edge, and partition the edges
of a bounded-degree graph into matchings by greedy coloring. -/

open SimpleGraph Finset Function
namespace EGSolve.Pool.CrossSchedule

variable {V : Type*} {H : SimpleGraph V}

/-- The ordered representatives are chosen just once, before any refinement. -/
noncomputable def src (e : H.edgeSet) : V := e.val.out.1
noncomputable def dst (e : H.edgeSet) : V := e.val.out.2

theorem mk_ends (e : H.edgeSet) : s(src e, dst e) = e.val := e.val.out_eq

theorem ends_adj (e : H.edgeSet) : H.Adj (src e) (dst e) := by
  rw [← SimpleGraph.mem_edgeSet, mk_ends]
  exact e.prop

open Classical in
/-- A color meeting neither endpoint is available: together the two
incidence finsets contain at most `2*Δ` edges. -/
theorem matching_colors [Fintype V] (H : SimpleGraph V) {Δ : ℕ} (hΔ : H.maxDegree ≤ Δ) :
    ∃ c : H.edgeSet → Fin (2*Δ + 1), ∀ ⦃e f⦄, e ≠ f → c e = c f →
      Disjoint ({src e, dst e} : Finset V) {src f, dst f} := by
  classical
  let ends (e : H.edgeSet) := ({src e, dst e} : Finset V)
  let near (e : H.edgeSet) := univ.filter fun f => ¬ Disjoint (ends e) (ends f)
  have incident (e : H.edgeSet) {v : V} (hv : v ∈ ends e) : e.val ∈ H.incidenceFinset v := by
    apply (H.mem_incidenceFinset v e.val).mpr
    refine ⟨e.prop, ?_⟩
    rw [← mk_ends e, Sym2.mem_iff]
    simpa only [ends, mem_insert, mem_singleton] using hv
  have bound (e : H.edgeSet) : (near e).card ≤ 2*Δ := calc
    _ ≤ (H.incidenceFinset (src e) ∪ H.incidenceFinset (dst e)).card := by
      apply card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
      intro f hf
      obtain ⟨v, hv, hw⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hf).2
      rcases (show v = src e ∨ v = dst e by simpa [ends] using hv) with rfl | rfl
      · exact mem_union_left _ (incident f hw)
      · exact mem_union_right _ (incident f hw)
    _ ≤ H.degree (src e) + H.degree (dst e) := by
      simpa only [card_incidenceFinset_eq_degree] using
        card_union_le (H.incidenceFinset (src e)) (H.incidenceFinset (dst e))
    _ ≤ 2*Δ := by
      have := (H.degree_le_maxDegree (src e)).trans hΔ
      have := (H.degree_le_maxDegree (dst e)).trans hΔ
      omega
  have paint (s : Finset H.edgeSet) : ∃ c : H.edgeSet → Fin (2*Δ + 1),
      ∀ e ∈ s, ∀ f ∈ s, e ≠ f → c e = c f → Disjoint (ends e) (ends f) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨c, hc⟩ := ih
      have hlt : ((near a).image c).card < (univ : Finset (Fin (2*Δ + 1))).card :=
        (card_image_le.trans (bound a)).trans_lt (by simp)
      obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
      have fresh (f : H.edgeSet) (hn : ¬ Disjoint (ends a) (ends f)) : k ≠ c f :=
        fun h => hk (mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hn⟩, h.symm⟩)
      refine ⟨Function.update c a k, ?_⟩
      intro e he f hf hef heq
      by_cases ea : e = a
      · subst e
        by_contra hd
        exact fresh f hd (by simpa [hef.symm] using heq)
      by_cases fa : f = a
      · subst f
        by_contra hd
        exact fresh e (fun h => hd h.symm) (by simpa [ea] using heq.symm)
      exact hc e ((mem_insert.mp he).resolve_left ea) f ((mem_insert.mp hf).resolve_left fa)
        hef (by simpa [ea, fa] using heq)
  obtain ⟨c, hc⟩ := paint univ
  exact ⟨c, fun {_ _} => hc _ (mem_univ _) _ (mem_univ _)⟩

end EGSolve.Pool.CrossSchedule
