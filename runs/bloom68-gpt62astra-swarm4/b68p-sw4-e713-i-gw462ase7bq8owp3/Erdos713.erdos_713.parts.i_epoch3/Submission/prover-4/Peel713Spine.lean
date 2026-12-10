import Submission.Peel713Options
import Submission.Route713.Spine

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The W agent's `Route713.Spine` option interface, including the case that
the centre is the *right* endpoint of a labelled packed book. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

def roleOfSpine : Route713.SpineRole 9 ≃ BRole where
  toFun | .l => .l | .r => .r | .a i => .a i | .b i => .b i
  invFun | .l => .l | .r => .r | .a i => .a i | .b i => .b i
  left_inv := by rintro ⟨⟩ <;> rfl
  right_inv := by rintro ⟨⟩ <;> rfl

def asSpine {G : SimpleGraph V} (b : Book V) (hb : Valid G b) : Route713.Spine G (b .l) (b .r) 9 where
  emb := roleOfSpine.toEmbedding.trans b
  l_eq := rfl
  r_eq := rfl
  valid := by rintro ⟨⟩ ⟨⟩ h <;> exact hb h

theorem asSpine_sheet {G : SimpleGraph V} (b : Book V) (hb : Valid G b) : (asSpine b hb).sheet = sheet b := by
  ext v; rw [Route713.Spine.mem_sheet]; constructor
  · rintro ⟨i,rfl⟩; exact mem_map.mpr ⟨roleOfSpine i,mem_univ _,rfl⟩
  · intro hv; obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    refine ⟨roleOfSpine.symm i,?_⟩; change b (roleOfSpine _) = b i; rw [Equiv.apply_symm_apply]

/-- The exact physical-spine datum needed by `supports_actualLens_of_options`.
The other required option estimates are `card_options`, `labels_card_le` and
`option_congestion`, all proved from the same whole-book packing. -/
theorem option_spine {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P) {x o : V} (ho : o ∈ options P x) :
    ∃ p : Route713.Spine G x o 9, p.sheet ⊆ labels P x o := by
  obtain ⟨b,_,hb,hor,hbL⟩ := option_book hp ho
  rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨asSpine b hb,by rw [asSpine_sheet,hbL]⟩
  · exact ⟨(asSpine b hb).symm,by rw [Route713.Spine.sheet_symm,asSpine_sheet,hbL]⟩

end
end Erdos713.Peel
