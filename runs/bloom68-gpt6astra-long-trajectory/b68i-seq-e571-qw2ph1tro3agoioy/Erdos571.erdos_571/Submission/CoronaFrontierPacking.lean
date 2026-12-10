import Submission.CoronaFrontierParent

/-!
# Selected corona cores restore actual parent powers

All graph-reconstruction hypotheses of the physical restoration theorem are
now discharged. The selected maps are supported injective source assignments;
only their K images are packed, while the old source witnesses remain exterior.
The output tuple is required to be fixed across the family, precisely as
proved for Case U. The conclusion is whole-host parent ampleness, not an
identification of the selected projection capacity with parent capacity.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree RootedPacking
variable {A B V I : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- Transport physical ampleness through the proved nonroot partition. -/
theorem ample_unsplit {N K : Finset (A ⊕ B)} (hd : Disjoint N K) (G : SimpleGraph V)
    (w : C.Root (N ∪ K) → V) (t : ℕ) (h : Ample (C.splitParent N K) G w t) :
    Ample (C.pattern (N ∪ K)) G w t := by
  let e := C.splitParentIso hd
  have hr (r : C.Root (N ∪ K)) : e.symm (.inl r) = .inl r := by
    apply e.injective
    exact e.apply_symm_apply _
  have hn (u : (N ∪ K : Finset (A ⊕ B))) : ∃ v : K ⊕ N, e.symm (.inr u) = .inr v := by
    cases he : e.symm (.inr u) with
    | inl r =>
      have hh := congrArg e he
      rw [e.apply_symm_apply] at hh
      change Sum.inr u = Sum.inl r at hh
      cases hh
    | inr v => exact ⟨v,rfl⟩
  obtain ⟨c,hc,hdis⟩ := h
  refine ⟨fun j => (c j).comp e.symm.toCopy, ?_, ?_⟩
  · intro j r
    change c j (e.symm (.inl r)) = w r
    rw [hr]
    exact hc j r
  · apply (internallyDisjoint_iff _).mpr
    intro j k hjk u v he
    obtain ⟨u',hu'⟩ := hn u
    obtain ⟨v',hv'⟩ := hn v
    change c j (e.symm (.inr u)) = c k (e.symm (.inr v)) at he
    rw [hu',hv'] at he
    exact (internallyDisjoint_iff c).mp hdis j k hjk u' v' he

/-- Restoration threshold with the actual number of newly introduced roots. -/
def restorationQ {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (t : ℕ) : ℕ :=
  (N.card + K.card)*t - N.card + Fintype.card (C.NewRoots hN p hK)

/-- Complete physical selected-parent restoration for every K⊆D containing y.
Connectivity/admissibility is needed for its catalogue tail, not for this
purely physical assembly implication. -/
theorem selected_parent_restoration (G : SimpleGraph V)
    {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K)
    (t : ℕ) (ht : 0 < t)
    (φ : Fin t → C.SourceVertex _ (C.fullFold hN f p) → V)
    (hφ : ∀ j, IsHom G (C.source _ (C.fullFold hN f p)) (φ j) ∧ Function.Injective (φ j))
    (w : C.Root (N ∪ K) → V)
    (hroot : ∀ j r, φ j (C.parentFrame hN f p hK hyK (.inl r)) = w r)
    (hpack : Pairwise (fun j k => Disjoint
      (Set.range (fun u : K => φ j (C.parentFrame hN f p hK hyK (.inr u))))
      (Set.range (fun u : K => φ k (C.parentFrame hN f p hK hyK (.inr u))))))
    (hamp : ∀ j, Ample (C.pattern N) G
      ((φ j ∘ C.inputCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ (C.pendant_self p))) ∘ C.output N f)
      (C.restorationQ hN p hK t)) :
    Ample (C.pattern (N ∪ K)) G w t := by
  let s : C.Root (N ∪ K) ⊕ (Fin t × K) → V :=
    Sum.elim w (fun ju => φ ju.1 (C.parentFrame hN f p hK hyK (.inr ju.2)))
  have hi (j : Fin t) : Function.Injective (φ j ∘ C.parentFrame hN f p hK hyK) :=
    (hφ j).2.comp (C.parentFrame_injective hN f p hK hyK)
  have hw : Function.Injective w := by
    intro r r' he
    let j : Fin t := ⟨0,ht⟩
    apply Sum.inl_injective
    apply hi j
    exact (hroot j r).trans (he.trans (hroot j r').symm)
  have hs : Function.Injective s := by
    rintro (r | ⟨j,u⟩) (r' | ⟨k,v⟩) he
    · exact congrArg Sum.inl (hw he)
    · have hh := hi k ((hroot k r).trans he)
      cases hh
    · have hh := hi j (he.trans (hroot j r').symm)
      cases hh
    · by_cases hjk : j = k
      · subst k
        have huv := Sum.inr_injective (hi j he)
        exact congrArg (fun v : K => Sum.inr (j,v)) huv
      · exact (Set.disjoint_left.mp (hpack hjk) ⟨u,rfl⟩ ⟨v,he.symm⟩).elim
  have hf (j : Fin t) : OneInput.petalFrame s j = φ j ∘ C.parentFrame hN f p hK hyK := by
    funext a
    cases a with
    | inl r => exact (hroot j r).symm
    | inr u => rfl
  have ha (j : Fin t) : OneInput.petalFrame s j ∘ C.attach hN p hK hyK =
      (φ j ∘ C.inputCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ (C.pendant_self p))) ∘ C.output N f := by
    rw [hf]
    funext r
    exact congrArg (φ j) (C.parentFrame_attach hN f p hK hyK r)
  have hspl : Ample (C.splitParent N K) G w t := by
    apply OneInput.restore (C.attach hN p hK hyK) (C.attach_injective hN p hK hyK)
      (C.parent_edges_covered hN p hK hyK) t (Fintype.card (C.NewRoots hN p hK))
      (C.parent_root_count hN p hK) s hs
    · intro j a b hab
      rw [hf]
      exact (hφ j).1 (C.parentFrame_edges hN f p hK hyK a b hab)
    · intro j
      rw [ha]
      simpa only [restorationQ, Fintype.card_coe, Nat.add_comm] using hamp j
  exact C.ample_unsplit ((C.pendant_disjoint hN p).mono_right hK) G w t hspl

/-- The version needed by physical fibre covers: a light fixed parent tuple
forbids t physically disjoint selected K projections. -/
theorem no_selected_parent_packing (G : SimpleGraph V)
    {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (hyK : Sum.inl p.val ∈ K)
    (t : ℕ) (ht : 0 < t)
    (φ : I → C.SourceVertex _ (C.fullFold hN f p) → V)
    (hφ : ∀ i, IsHom G (C.source _ (C.fullFold hN f p)) (φ i) ∧ Function.Injective (φ i))
    (w : C.Root (N ∪ K) → V)
    (hroot : ∀ i r, φ i (C.parentFrame hN f p hK hyK (.inl r)) = w r)
    (hamp : ∀ i, Ample (C.pattern N) G
      ((φ i ∘ C.inputCopy hN f p Finset.subset_union_left (Finset.mem_union_right _ (C.pendant_self p))) ∘ C.output N f)
      (C.restorationQ hN p hK t))
    (hlight : ¬Ample (C.pattern (N ∪ K)) G w t) :
    ¬HasPacking (fun i => Set.range (fun u : K => φ i (C.parentFrame hN f p hK hyK (.inr u)))) t := by
  rintro ⟨is,hdis⟩
  exact hlight (C.selected_parent_restoration G hN f p hK hyK t ht
    (fun j => φ (is j)) (fun j => hφ (is j)) w (fun j r => hroot (is j) r) hdis (fun j => hamp (is j)))

/-- The selected new core and old interior satisfy the exact structural size budget. -/
lemma restoration_core_budget {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) : N.card + K.card ≤ Fintype.card (A ⊕ B) := by
  rw [← Finset.card_union_of_disjoint ((C.pendant_disjoint hN p).mono_right hK)]
  exact Finset.card_le_univ _

/-- Newly introduced roots are a genuine subset of literal parent root roles,
so the universal threshold overestimate has its required root budget. -/
lemma restoration_root_budget {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) :
    Fintype.card (C.NewRoots hN p hK) ≤ Fintype.card (A ⊕ B) + Fintype.card A := by
  calc
    Fintype.card (C.NewRoots hN p hK) ≤ Fintype.card (C.Root (N ∪ K)) := Fintype.card_subtype_le _
    _ ≤ Fintype.card C.TargetVertex :=
      Fintype.card_le_of_injective _ ((C.patternVertex_injective _).comp Sum.inl_injective)
    _ = _ := by simp only [TargetVertex,Fintype.card_sum]; omega

end Erdos571.CoronaFrontier.Core
