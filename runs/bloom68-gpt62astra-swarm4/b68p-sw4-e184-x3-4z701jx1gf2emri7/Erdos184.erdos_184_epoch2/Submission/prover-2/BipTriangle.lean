import Submission.EGCore
import Submission.BipPathsDefs

/-! # Representing a supported loopless graph in a triangular grid -/

namespace Erdos184.Bip

variable {U W : Type*}

/-- Orient each edge of `E` by the given order on its finite support. Projecting
these grid cells back to unordered pairs recovers every edge exactly once. -/
theorem triangle_grid (S : Finset U) (E : EG.Edges U) [LinearOrder ↥S]
    (hLoop : EG.Loopless E) (hSupport : EG.Supported E S) :
    ∃ X : Finset (S × (↥S)ᵒᵈ), (∀ e ∈ X, e.1 < OrderDual.ofDual e.2) ∧
      X.val.map (fun e ↦ s(e.1.val, (OrderDual.ofDual e.2).val)) = E.val := by
  classical
  let edge (e : S × (↥S)ᵒᵈ) := s(e.1.val, (OrderDual.ofDual e.2).val)
  let X := Finset.univ.filter fun e : S × (↥S)ᵒᵈ ↦ e.1 < OrderDual.ofDual e.2 ∧ edge e ∈ E
  have memX (e : S × (↥S)ᵒᵈ) : e ∈ X ↔ e.1 < OrderDual.ofDual e.2 ∧ edge e ∈ E := by
    simp [X]
  have hinj : Set.InjOn edge (X : Set _) := by
    intro p hp q hq he
    rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Prod.ext (Subtype.ext hl) (OrderDual.ext (Subtype.ext hr))
    · have hl' : p.1 = OrderDual.ofDual q.2 := Subtype.ext hl
      have hr' : OrderDual.ofDual p.2 = q.1 := Subtype.ext hr
      have hp' := ((memX p).mp hp).1
      rw [hl', hr'] at hp'
      exact (lt_asymm hp' ((memX q).mp hq).1).elim
  refine ⟨X, fun e he ↦ ((memX e).mp he).1, ?_⟩
  change X.val.map edge = E.val
  rw [← Finset.image_val_of_injOn hinj]
  apply congrArg Finset.val
  ext g
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ((memX e).mp he).2
  · induction g using Sym2.ind with
    | h a b =>
      intro hab
      let a' : S := ⟨a, hSupport _ hab _ (Sym2.mem_mk_left a b)⟩
      let b' : S := ⟨b, hSupport _ hab _ (Sym2.mem_mk_right a b)⟩
      have hne : a' ≠ b' := by
        intro he
        have he' : a = b := congrArg Subtype.val he
        exact hLoop b (he' ▸ hab)
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨(a', OrderDual.toDual b'), (memX _).mpr ⟨h, hab⟩, rfl⟩
      · have hba : s(b, a) ∈ E := Sym2.eq_swap (a := a) (b := b) ▸ hab
        exact ⟨(b', OrderDual.toDual a'), (memX _).mpr ⟨h, hba⟩, Sym2.eq_swap⟩

/-- Relabeling vertices relabels each consecutive edge, including its multiplicity. -/
theorem pathMulti_map (f : U → W) (p : List U) :
    pathMulti (p.map f) = (pathMulti p).map (Sym2.map f) := by
  simp only [pathMulti, ← List.map_tail, List.zip_map, Multiset.map_coe, List.map_map]
  rfl

/-- An injective relabeling preserves simplicity and the minimum path length. -/
theorem goodPath_map (f : U → W) (hf : Function.Injective f) {p : List U} (hp : goodPath p) :
    goodPath (p.map f) :=
  ⟨hp.1.map hf, by simpa only [List.length_map] using hp.2⟩

end Erdos184.Bip
