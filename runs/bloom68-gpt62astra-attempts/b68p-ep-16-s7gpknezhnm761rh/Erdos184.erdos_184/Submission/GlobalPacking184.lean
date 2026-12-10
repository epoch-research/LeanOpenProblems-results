import Submission.Basic184

/-! Restriction to a patch, single-edge packings, and concatenation with a
packing of the unused edges, in the vertex-list encoding of `Basic184`. -/
namespace EG184.Global
variable {V : Type*} {E F : Finset (Sym2 V)} {U W A : Finset V}
  {D Q : List (Finset (Sym2 V))}

open Classical in
noncomputable def induced (E : Finset (Sym2 V)) (W : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∀ v ∈ e, v ∈ W

theorem mem_induced {x y : V} : s(x,y) ∈ induced E W ↔ s(x,y) ∈ E ∧ x ∈ W ∧ y ∈ W := by
  simp [induced, Sym2.mem_iff, or_imp, forall_and]

theorem induced_sub : induced E W ⊆ E := by classical exact Finset.filter_subset ..

theorem induced_on (onE : On E U) : On (induced E W) W := by
  intro x y h; obtain ⟨h, hx, hy⟩ := mem_induced.mp h
  exact ⟨hx, hy, (onE _ _ h).2.2⟩

theorem card_on (onE : On E W) : E.card ≤ W.card * W.card := by
  classical
  have sub : E ⊆ (W ×ˢ W).image (fun p : V × V => s(p.1,p.2)) := by
    intro e; induction e using Sym2.inductionOn with
    | _ x y =>
      intro h; exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr
        ⟨(onE _ _ h).1, (onE _ _ h).2.1⟩, rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_product ..).le)

theorem mem_used {e : Sym2 V} : e ∈ used D ↔ ∃ B ∈ D, e ∈ B := by simp [used]

theorem pack_sub (h : Packing D F) (hf : F ⊆ E) : Packing D E :=
  ⟨fun B hB => (h.sub B hB).trans hf, h.piece, h.disj⟩

theorem used_sub (h : Packing D E) : used D ⊆ E := by
  intro e he; obtain ⟨B, hB, he⟩ := mem_used.mp he; exact h.sub B hB he

theorem singletons (E : Finset (Sym2 V)) : ∃ D, Packing D E ∧ used D = E ∧ D.length = E.card := by
  classical
  let D := E.toList.map fun e => ({e} : Finset (Sym2 V))
  have hmem {B} : B ∈ D ↔ ∃ e ∈ E, {e} = B := by simp [D]
  refine ⟨D, ⟨?_, ?_, ?_⟩, ?_, by simp [D]⟩
  · intro B h; obtain ⟨e, he, rfl⟩ := hmem.mp h; simpa using he
  · intro B h; obtain ⟨e, _, rfl⟩ := hmem.mp h; exact Or.inl ⟨e, rfl⟩
  · exact List.pairwise_map.mpr (E.nodup_toList.imp fun h => Finset.disjoint_singleton.mpr h)
  · ext e; simp [mem_used, D]

theorem pack_one {B : Finset (Sym2 V)} (hB : B ⊆ E) (hc : CycleSet B) : Packing [B] E :=
  ⟨by simpa using hB, by simp [Piece, hc], by simp⟩

theorem used_one (B : Finset (Sym2 V)) : used [B] = B := by simp [used]

open Classical in
theorem finish_append (p : Packing D E) (q : Packing Q (E \ used D)) (hq : used Q = E \ used D) :
    Packing (D ++ Q) E ∧ used (D ++ Q) = E := by
  classical
  refine ⟨⟨?_, ?_, List.pairwise_append.mpr ⟨p.disj, q.disj, ?_⟩⟩, ?_⟩
  · intro B h; rcases List.mem_append.mp h with h | h
    · exact p.sub _ h
    · exact (q.sub _ h).trans Finset.sdiff_subset
  · intro B h; exact (List.mem_append.mp h).elim (p.piece B) (q.piece B)
  · intro B hB C hC
    exact Finset.disjoint_left.mpr fun e he h =>
      (Finset.mem_sdiff.mp (q.sub C hC h)).2 (mem_used.mpr ⟨B, hB, he⟩)
  · have h : used (D ++ Q) = used D ∪ used Q := by simp [used, Finset.union_biUnion]
    rw [h, hq, Finset.union_sdiff_of_subset (used_sub p)]

open Classical in
theorem residual_on (onE : On E U) (cov : ∀ x ∈ A, ∀ y, s(x,y) ∈ E → s(x,y) ∈ used D) :
    On (E \ used D) (U \ A) := by
  intro x y he; obtain ⟨he, hnu⟩ := Finset.mem_sdiff.mp he
  obtain ⟨hx, hy, hne⟩ := onE _ _ he
  refine ⟨Finset.mem_sdiff.mpr ⟨hx, fun h => hnu (cov x h y he)⟩, Finset.mem_sdiff.mpr ⟨hy, ?_⟩, hne⟩
  intro h; apply hnu; rw [Sym2.eq_swap] at he ⊢; exact cov y h x he

end EG184.Global
