import Submission.Proof.FiberPacketTemplate

/-! # Transport physical placements without changing a single reading -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical
variable {V W : Role → Type} {E F : Type}

/-- All type changes below are bijective; padding with unused free vertices
would spoil a minimum-degree fiber. -/
def labelEquiv (v : ∀ r, V r ≃ W r) (f : E ≃ F) : Label V E ≃ Label W F :=
  Equiv.sumCongr (Equiv.sigmaCongrRight v) f

def transfer (v : ∀ r, V r ≃ W r) (f : E ≃ F) (w : Frame V E) : Frame W F := w ∘ (labelEquiv v f).symm

@[simp] theorem transfer_pin (v : ∀ r, V r ≃ W r) (f : E ≃ F) (w : Frame V E) (r) (u : W r) :
    pin (transfer v f w) r u = pin w r ((v r).symm u) := rfl
@[simp] theorem transfer_site (v : ∀ r, V r ≃ W r) (f : E ≃ F) (w : Frame V E) (i : F) :
    site (transfer v f w) i = site w (f.symm i) := rfl

namespace Template
variable (T : Template V E) (v : ∀ r, V r ≃ W r) (f : E ≃ F)

def relabel : Template W F where
  vertex r i := v r (T.vertex r (f.symm i))
  pair a b ne := fun _ _ eq ↦ f.symm.injective (T.pair a b ne (Prod.ext
    ((v a).injective (congrArg Prod.fst eq)) ((v b).injective (congrArg Prod.snd eq))))

theorem transfer_proper {w : Frame V E} (ok : T.Proper w) : (T.relabel v f).Proper (transfer v f w) := by
  refine ⟨fun r ↦ (ok.pins r).comp (v r).symm.injective,ok.sites.comp f.symm.injective,?_,?_⟩
  · intro i; simpa only [relabel,transfer_pin,Equiv.symm_apply_apply] using ok.distinct (f.symm i)
  · intro i r; simpa only [relabel,transfer_pin,Equiv.symm_apply_apply,transfer_site] using ok.unit (f.symm i) r

theorem relabel_degree [Fintype E] [Fintype F] (r : Role) (a : W r) :
    ((T.relabel v f).star univ r a).card = (T.star univ r ((v r).symm a)).card := by
  let U := (T.relabel v f).star univ r a
  have eq : U.image f.symm = T.star univ r ((v r).symm a) := by
    ext e; simp only [U,star,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact (v r).eq_symm_apply.mpr hi
    · intro h; exact ⟨f e,by change (v r) (T.vertex r (f.symm (f e))) = a; simp [h],f.symm_apply_apply _⟩
  rw [← eq,card_image_of_injective _ f.symm.injective]

theorem relabel_minOff [Fintype E] [Fintype F] {c : Role} {q : ℝ} (deg : T.MinOff c q) :
    (T.relabel v f).MinOff c q := fun r ne a ↦ by rw [relabel_degree]; exact deg r ne _

end Template
end
end Audit104.FiberPacket
