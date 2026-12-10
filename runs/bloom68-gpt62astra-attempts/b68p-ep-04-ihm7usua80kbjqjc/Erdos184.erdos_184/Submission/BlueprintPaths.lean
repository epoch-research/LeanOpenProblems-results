import Submission.Itinerary

/-! Project a walk onto its labels, dropping stationary steps, and erase loops.
The graph used for loop erasure only contains crossings witnessed by this walk. -/

namespace EG.BlueprintConstruction
open SimpleGraph
variable {V C : Type*} {G : SimpleGraph V} {u v : V}

/-- The non-stationary label transitions witnessed by `E`. -/
def labelGraph (L : V → C) (E : List (Sym2 V)) : SimpleGraph C where
  Adj a b := a ≠ b ∧ ∃ e ∈ E, Sym2.map L e = s(a, b)
  symm.symm _ _ := fun ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.trans Sym2.eq_swap⟩
  loopless.irrefl _ := fun h => h.1 rfl

/-- Follow the walk in order, skipping a step precisely when its labels agree. -/
private noncomputable def project (L : V → C) (E : List (Sym2 V)) (p : G.Walk u v) (hE : p.edges ⊆ E) :
    {t : (labelGraph L E).Walk (L u) (L v) // t.support.Sublist (p.support.map L)} := by
  classical
  induction p with
  | nil => exact ⟨.nil, List.Sublist.refl _⟩
  | @cons u w v h p ih =>
    obtain ⟨t, ht⟩ := ih (fun _ he => hE (List.mem_cons_of_mem _ he))
    by_cases hw : L u = L w
    · refine ⟨t.copy hw.symm rfl, ?_⟩
      simpa only [Walk.support_copy, Walk.support_cons, List.map_cons] using ht.cons (L u)
    · have adj : (labelGraph L E).Adj (L u) (L w) :=
        ⟨hw, s(u, w), hE List.mem_cons_self, rfl⟩
      exact ⟨.cons adj t, ht.cons_cons (L u)⟩

/-- Loop erasure preserves the endpoints; all surviving labels, including the
single label of a nil path, come from vertices on the original walk. -/
noncomputable def labelPath (L : V → C) (p : G.Walk u v) (clusters : Finset C)
    (stays : ∀ x ∈ p.support, L x ∈ clusters) :
    {q : (labelGraph L p.edges).Walk (L u) (L v) // q.IsPath ∧ q.length + 1 ≤ clusters.card} := by
  classical
  obtain ⟨t, ht⟩ := project L p.edges p (fun _ h => h)
  refine ⟨t.bypass, t.bypass_isPath, ?_⟩
  have hs : t.bypass.support.toFinset ⊆ clusters := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp
      (ht.subset (t.support_bypass_subset_support (List.mem_toFinset.mp hc)))
    exact stays x hx
  simpa only [List.toFinset_card_of_nodup t.bypass_isPath.support_nodup, Walk.length_support]
    using Finset.card_le_card hs

/-- An unordered label pair occurs at most once on a simple label path. -/
theorem transition_injective {q : G.Walk u v} (hq : q.IsPath) :
    Function.Injective (fun j : Fin q.length => s(q.getVert j, q.getVert (j.val + 1))) := by
  intro j k h
  have hj : j.val < q.edges.length := q.length_edges.symm ▸ j.isLt
  have hk : k.val < q.edges.length := q.length_edges.symm ▸ k.isLt
  apply Fin.ext
  apply (hq.edges_nodup.getElem_inj_iff (hi := hj) (hj := hk)).mp
  simpa only [Walk.getElem_edges] using h

end EG.BlueprintConstruction
