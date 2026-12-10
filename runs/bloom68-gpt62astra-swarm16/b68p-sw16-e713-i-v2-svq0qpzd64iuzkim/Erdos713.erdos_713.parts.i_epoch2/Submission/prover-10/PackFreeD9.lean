import Submission.PalettePack9
import Submission.BookLocal9

/-! Packed square books and non-induced copies of `E713.Book.D` describe the same obstruction. -/

namespace E713.Packing
open E713.Book
variable {V : Type*} {G : SimpleGraph V} {s : ℕ}

/-- Read a copy along `x1, z i, w i, x0`, the path order used by `Books`. -/
theorem _root_.IsEmpty.D_free (h : IsEmpty (Books G s)) : (D s).Free G := by
  rintro ⟨c⟩
  have tf : true ≠ false := Bool.false_ne_true.symm
  exact h.false ⟨((c x1, c x0), fun t ↦ c (.inr t)), c.toHom.map_adj tf,
    c.injective.comp Sum.inr_injective,
    fun _ ↦ ⟨c.injective.ne Sum.inr_ne_inl, c.injective.ne Sum.inr_ne_inl⟩,
    fun i ↦ ⟨c.toHom.map_adj tf, c.toHom.map_adj ⟨rfl, Bool.false_ne_true⟩, c.toHom.map_adj tf⟩⟩

theorem isEmpty_books_iff_D_free (G : SimpleGraph V) (s : ℕ) :
    IsEmpty (Books G s) ↔ (D s).Free G := by
  classical
  refine ⟨IsEmpty.D_free, fun h ↦ ⟨?_⟩⟩
  rintro ⟨⟨⟨x, y⟩, p⟩, hxy, hinj, hoff, hpath⟩
  apply h
  apply contains_of_pages G hxy.symm (fun i ↦ (p (i, false), p (i, true)))
  · exact fun i ↦ ⟨(hpath i).1, (hpath i).2.2.symm, (hpath i).2.1,
      (hoff (i, false)).2.symm, (hoff (i, true)).1.symm⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with e | e <;> exact hij (congrArg Prod.fst (hinj e))

end E713.Packing
