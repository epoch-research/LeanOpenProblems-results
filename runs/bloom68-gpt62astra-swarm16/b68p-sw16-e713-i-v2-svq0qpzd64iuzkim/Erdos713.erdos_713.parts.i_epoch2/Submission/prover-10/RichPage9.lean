import Submission.PaletteTools9
import Submission.RichMark14

/-! The packed book on `x → y` as a marked page palette, with the same labels and load. -/

namespace E713.Packing.Palette
open Erdos713.Mark Finset

variable {V : Type*} [Fintype V] {G J : SimpleGraph V} {s B : ℕ}
  (P : Palette G J s B) {x y : V}

/-- Keep the oriented slots: each page is `x — (i,false) — (i,true) — y`. -/
noncomputable def page (hxy : J.Adj x y) : PagePalette G s x y :=
  let b := P.orient hxy
  { adj := b.2.1
    slots := ⟨b.1.2, b.2.2.1⟩
    avoidRoot := fun t ↦ (b.2.2.2.1 t).1
    avoidTip := fun t ↦ (b.2.2.2.1 t).2
    path := b.2.2.2.2 }

/-- Reversing the dart reverses each page, without permuting its index. -/
theorem page_slots_symm (hxy : J.Adj x y) (t : Fin s × Bool) :
    (P.page hxy.s).slots t = (P.page hxy).slots (t.1, !t.2) :=
  congrArg (fun b : Books G s ↦ b.1.2 t) (P.orient_symm hxy)

@[simp] theorem page_foot (hxy : J.Adj x y) : (P.page hxy).foot = P.flag x y := by
  classical
  rw [P.flag_eq_orient hxy, PagePalette.foot, map_eq_image]
  rfl

/-- On darts the footprint load is at most twice the undirected cap. -/
theorem card_dart_page_le [DecidableEq V] [Fintype J.Dart] (z : V) :
    (univ.filter fun d : J.Dart ↦ z ∈ (P.page d.adj).foot).card ≤ 2 * B := by
  simpa only [page_foot] using P.card_dart_flag_le z

end E713.Packing.Palette
