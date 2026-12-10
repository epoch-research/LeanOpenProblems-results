import Submission.PalettePack9
import Submission.BookLocal
import Submission.PackFreeD9

/-! Convert packed books to and from the disjoint-page witnesses of `Book713`. -/

namespace E713.Packing
variable {V : Type*}

theorem isEmpty_books_iff_isBookFree (G : SimpleGraph V) (s : ℕ) :
    IsEmpty (Books G s) ↔ Book713.IsBookFree G s := by
  constructor
  · rintro h x y hxy ⟨f, g, hf, hg, hfg, hp⟩
    let p (t : Fin s × Bool) := bif t.2 then g t.1 else f t.1
    apply h.false
    refine ⟨((x, y), p), hxy, ?_, ?_, fun i ↦ (hp i).2.2⟩
    · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ e
      · exact congrArg (·, false) (hf e)
      · exact (hfg i j e).elim
      · exact (hfg j i e.symm).elim
      · exact congrArg (·, true) (hg e)
    · rintro ⟨i, _ | _⟩
      · exact ⟨(hp i).2.2.1.ne.symm, (hp i).1⟩
      · exact ⟨(hp i).2.1, (hp i).2.2.2.2.ne⟩
  · refine fun h ↦ ⟨?_⟩
    rintro ⟨⟨⟨x, y⟩, p⟩, hxy, hinj, hoff, hpath⟩
    apply h x y hxy
    exact ⟨(fun i ↦ p (i, false)), (fun i ↦ p (i, true)),
      fun _ _ e ↦ congrArg Prod.fst (hinj e), fun _ _ e ↦ congrArg Prod.fst (hinj e),
      fun _ _ e ↦ Bool.false_ne_true (congrArg Prod.snd (hinj e)),
      fun i ↦ ⟨(hoff (i, false)).2, (hoff (i, true)).1, hpath i⟩⟩

theorem _root_.Book713.IsBookFree.D_free {G : SimpleGraph V} {s : ℕ} (h : Book713.IsBookFree G s) :
    (E713.Book.D s).Free G :=
  ((isEmpty_books_iff_isBookFree G s).mpr h).D_free

end E713.Packing
