import Submission.Wire713

/-!
# A rooted ordinary square book

`HasBook G T x y` uses an injective homomorphism of the canonical `Wire.book`,
with the images of `.a` and `.b` pinned in that order. There is no bipartition
or induced-subgraph condition. The spine includes the edge `xy`, also at `T=0`.
-/

namespace Erdos713.FanBook
open SimpleGraph Function Erdos713.Wire
variable {V : Type*} {G H : SimpleGraph V} {T : ℕ} {x y : V}

/-- A book with `T` internally vertex-disjoint length-three pages at `xy`. -/
def HasBook (G : SimpleGraph V) (T : ℕ) (x y : V) : Prop :=
  ∃ e : (book (Fin T)).Copy G, e .a = x ∧ e .b = y

theorem HasBook.adj (h : HasBook G T x y) : G.Adj x y := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact e.toHom.map_adj (by simp [book, bookArc])

theorem HasBook.mono (h : HasBook G T x y) (hGH : G ≤ H) : HasBook H T x y := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨(Copy.ofLE G H hGH).comp e, rfl, rfl⟩

theorem free_iff_no_hasBook : (book (Fin T)).Free G ↔ ∀ x y, ¬ HasBook G T x y := by
  constructor
  · rintro h x y ⟨e, -, -⟩; exact h ⟨e⟩
  · rintro h ⟨e⟩; exact h _ _ ⟨e, rfl, rfl⟩

private def reverseV {I : Type*} : BookV I → BookV I
  | .a => .b | .b => .a | .left i => .right i | .right i => .left i

private def reverseBook (I : Type*) : (book I).Copy (book I) where
  toHom := ⟨reverseV, by
    rintro (_ | _ | i | i) (_ | _ | j | j) h <;>
      simp_all [book, bookArc, reverseV, eq_comm]⟩
  injective' := (show LeftInverse reverseV reverseV by rintro (_|_|_|_) <;> rfl).injective

theorem HasBook.symm (h : HasBook G T x y) : HasBook G T y x := by
  obtain ⟨e, rfl, rfl⟩ := h
  exact ⟨e.comp (reverseBook _), rfl, rfl⟩

private def pageMap {I : Type*} (x y : V) (l r : I → V) : BookV I → V
  | .a => x | .b => y | .left i => l i | .right i => r i

/-- Build the canonical copy from ordinary disjoint labelled paths. Notice
that every left interior must avoid *all* right interiors, not just its mate. -/
theorem HasBook.of_pages (hxy : G.Adj x y) (l r : Fin T ↪ V)
    (path : ∀ i, G.Adj x (l i) ∧ G.Adj (l i) (r i) ∧ G.Adj (r i) y)
    (avoid : ∀ i, l i ≠ y ∧ r i ≠ x) (sep : ∀ i j, l i ≠ r j) : HasBook G T x y := by
  let f := pageMap x y l r
  have ha {u v : BookV (Fin T)} (h : bookArc u v) : G.Adj (f u) (f v) := by
    cases u with
    | a => cases v <;> first | exact hxy | exact (path _).1 | exact h.elim
    | b => cases v <;> exact h.elim
    | left i => cases v with
      | right j => cases (show i = j from h); exact (path i).2.1
      | _ => exact h.elim
    | right i => cases v <;> first | exact (path i).2.2 | exact h.elim
  have hinj : Injective f := by
    rintro (_|_|i|i) (_|_|j|j) he <;> dsimp [f, pageMap] at he <;>
      first | rfl | exact congrArg BookV.left (l.injective he) | exact congrArg BookV.right (r.injective he) |
        exact (hxy.ne he).elim | exact (hxy.ne' he).elim |
        exact ((path _).1.ne he).elim | exact ((path _).1.ne' he).elim |
        exact ((path _).2.2.ne he).elim | exact ((path _).2.2.ne' he).elim |
        exact ((avoid _).1 he).elim | exact ((avoid _).1 he.symm).elim |
        exact ((avoid _).2 he).elim | exact ((avoid _).2 he.symm).elim |
        exact (sep _ _ he).elim | exact (sep _ _ he.symm).elim
  exact ⟨⟨⟨f, fun h => h.2.elim ha (fun hh => (ha hh).symm)⟩, hinj⟩, rfl, rfl⟩

end Erdos713.FanBook
