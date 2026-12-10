import Submission.Paths.Tri

/-! # A finite ordered-edge interface for the parity-trimmed triangular lift -/

open SimpleGraph
namespace Erdos184.Tri
universe u
variable {V : Type u} [LinearOrder V] [Fintype V]
open scoped Classical in
lemma packedData_of_parity
    (G : SimpleGraph V)
    (parity : ∀ B : SimpleGraph (V ⊕ V), ∃ F : SimpleGraph (V ⊕ V),
      F ≤ B ∧ F.edgeFinset.card ≤ Fintype.card (V ⊕ V) ∧ ∀ v, Even ((B \ F).degree v)) :
    ∃ (E : Type u) (_fE : Fintype E) (a b : E → V),
      (∀ e, a e < b e) ∧ (∀ e, G.Adj (a e) (b e)) ∧ Function.Injective (fun e => (a e,b e)) ∧
      (G.edgeFinset \ Finset.univ.image (fun e => s(a e, b e))).card ≤ 2 * Fintype.card V ∧
      (∀ v, Even (Finset.univ.filter (fun e => a e = v)).card) ∧
      (∀ v, Even (Finset.univ.filter (fun e => b e = v)).card) := by
  classical
  obtain ⟨F, hFB, hcard, heven⟩ := parity (lift G)
  let H := lift G \ F
  have hH : H ≤ lift G := sdiff_le
  let E := {p : V × V // H.Adj (.inl p.1) (.inr p.2)}
  let a (e : E) : V := e.1.1
  let b (e : E) : V := e.1.2
  have hE (e : E) : G.Adj (a e) (b e) ∧ a e < b e := hH e.2
  refine ⟨E, inferInstance, a, b, fun e => (hE e).2, fun e => (hE e).1, ?_, ?_, ?_, ?_⟩
  · exact fun i j h => Subtype.ext h
  · calc
      (G.edgeFinset \ Finset.univ.image (fun e => s(a e,b e))).card ≤
          (F.edgeFinset.image (Sym2.map proj)).card := by
        apply Finset.card_le_card
        intro e he
        obtain ⟨heG, heH⟩ := Finset.mem_sdiff.mp he
        have heG' : e ∈ G.edgeSet := by simpa using heG
        have heF : up e ∈ F.edgeSet := by
          by_contra hf
          have hg := pair_inf_sup G heG'
          have hnf : ¬F.Adj (.inl e.inf) (.inr e.sup) := hf
          let i : E := ⟨(e.inf, e.sup), hg, hnf⟩
          apply heH
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Sym2.sortEquiv.symm_apply_apply e⟩
        exact Finset.mem_image.mpr ⟨up e, by simpa using heF, proj_up e⟩
      _ ≤ F.edgeFinset.card := Finset.card_image_le
      _ ≤ 2 * Fintype.card V := by simpa [two_mul] using hcard
  · intro v
    convert heven (.inl v) using 1
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun e _ => Sum.inr (b e))
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      simpa only [mem_neighborFinset, ← he'] using e.2
    · intro e he f hf h
      exact Subtype.ext <| Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
        (Sum.inr.inj h)
    · intro z hz
      have hz' : H.Adj (.inl v) z := by simpa [H] using hz
      cases z with
      | inl w => exact (lift_inl_inl G _ _ (hH hz')).elim
      | inr w => exact ⟨⟨(v,w), hz'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro v
    convert heven (.inr v) using 1
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun e _ => Sum.inl (a e))
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      simpa only [mem_neighborFinset, ← he'] using e.2.symm
    · intro e he f hf h
      exact Subtype.ext <| Prod.ext (Sum.inl.inj h)
        ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
    · intro z hz
      have hz' : H.Adj (.inr v) z := by simpa [H] using hz
      cases z with
      | inr w => exact (lift_inr_inr G _ _ (hH hz')).elim
      | inl w => exact ⟨⟨(w,v), hz'.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

end Erdos184.Tri
