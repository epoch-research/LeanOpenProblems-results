import Submission.Erdos571.DualAPI
import Submission.Erdos571.DensifyCount

/-! Induced marked hosts: both mark bounds restrict, and a fit projects
injectively with exactly the same sides and edge lists. -/
namespace E571Work.Dual
open SimpleGraph Finset Function
noncomputable section
open scoped Classical
variable {U E V M : Type}

/-- Restriction to physical vertices, with no change of palette. -/
def Host.induce (H : Host V M) (T : Finset V) : Host T M where
  G := H.G.induce (T : Set V)
  side x := H.side x.val
  proper := fun h ↦ H.proper h
  marks x y := H.marks x.val y.val
  symm x y := H.symm x.val y.val

private lemma card_filter_coe (T : Finset V) (p : V → Prop) :
    (univ.filter (fun x : T ↦ p x.val)).card = (T.filter p).card := by
  change (T.attach.filter (fun x : T ↦ p x.val)).card = _
  rw [filter_attach p T, card_map, card_attach]

lemma Host.degree_induce (H : Host V M) (T : Finset V) (x : T) :
    (H.induce T).G.degree x = (Densify.nb H.G T x.val).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  exact card_filter_coe T (H.G.Adj x.val)

lemma Bounded.induce [Fintype V] {H : Host V M} {b B : ℕ} (h : Bounded H b B)
    (T : Finset V) : Bounded (H.induce T) b B := by
  refine ⟨fun x y he ↦ h.1 x.val y.val he, fun x c ↦ ?_⟩
  apply (card_le_card_of_injOn (Subtype.val : T → V) ?_ Subtype.val_injective.injOn).trans (h.2 x.val c)
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩

lemma Fit.of_induce {F : Frame U E} {H : Host V M} {T : Finset V}
    (h : Fit F (H.induce T)) : Fit F H := by
  obtain ⟨f,hi,hs,ha,hm⟩ := h
  exact ⟨fun u ↦ (f u).val, Subtype.val_injective.comp hi, hs, ha, hm⟩

end
end E571Work.Dual
