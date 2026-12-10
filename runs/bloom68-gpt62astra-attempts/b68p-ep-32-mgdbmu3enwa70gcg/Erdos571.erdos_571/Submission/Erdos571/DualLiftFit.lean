import Submission.Erdos571.DualLiftShadow
import Submission.Erdos571.DualLiftRouting

/-! Read an old fit in the shadow as terminal images and canonical routes. -/
namespace E571Work.Dual.Lift
open Finset Function
noncomputable section
open scoped Classical
variable {U E V M : Type} {s L : ℕ} {H : Host V M} {P Q : V} {Y : Finset (Window V s)}

lemma window_of_term (Y : Finset (Window V s)) (z : Term Y) :
    ∃ p ∈ Y, termAt p (part Y z) = ground Y z := by
  cases z with
  | inl x => exact mem_image.mp x.property
  | inr y => exact mem_image.mp y.property

/-- Forgetting the side tag is injective on actual shadow vertices because
all left and right terminal witnesses obey the same vertex slots. -/
lemma ground_injective (S : Slots H P Q Y) : Injective (ground Y) := by
  apply Sum.elim_injective.mpr; refine ⟨Subtype.val_injective,Subtype.val_injective,?_⟩
  intro x y h
  obtain ⟨p,hp,hl⟩ := mem_image.mp x.property
  obtain ⟨q,hq,hr⟩ := mem_image.mp y.property
  have eq : Window.left p = Window.right q := hl.trans (h.trans hr.symm)
  have ep : (1 : Fin (s+4)) = rightPos s := (S.position p hp 1).symm.trans
    ((congrArg S.vertex eq).trans (S.position q hq (rightPos s)))
  have en := congrArg Fin.val ep; simp [rightPos] at en

/-- A clean side-preserving old fit in the bounded terminal shadow lifts to
a clean side-preserving dual fit in the physical host. -/
theorem fit_of_shadow [Fintype U] [Fintype V] (F : Frame U E)
    (hY : Cut H P Q L Y) (hne : Y.Nonempty) (S : Slots H P Q Y)
    (hf : Fit F (shadow Y H)) : Fit (dual F s) H := by
  obtain ⟨f,hinj,hside,hadj,hclean⟩ := hf
  choose q hq hterm using fun u ↦ window_of_term Y (f u)
  have term (u) : termAt (q u) (F.side u) = ground Y (f u) := by rw [← hside u]; exact hterm u
  let w (e : E) := witness Y (ground Y (f (F.src e))) (ground Y (f (F.dst e)))
  have spec (e) := shadow_oriented Y ((hside _).trans (F.src_side e))
    ((hside _).trans (F.dst_side e)) (hadj e)
  have dataW (e) := witness_spec Y (spec e).1
  apply fit_of_windows S F hY hne q hq w (fun e ↦ (dataW e).1)
  · intro u t he; dsimp only at he; rw [term,term] at he; exact hinj (ground_injective S he)
  · intro e; rw [term]; exact (dataW e).2.1
  · intro e; rw [term]; exact (dataW e).2.2
  · intro e d hne; have hh := hclean hne; dsimp only at hh; rwa [(spec e).2,(spec d).2] at hh

end
end E571Work.Dual.Lift
