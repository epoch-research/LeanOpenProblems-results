import Submission.FrameBase

/-! A quadrangle, its six sides in three opposite pairs, and their three
meets. All choices are total functions; incidences are asserted only for
quadrangles that passed the preceding tests. -/
namespace E713.Frame
open Finset SimpleGraph
noncomputable section
abbrev Corner := Fin 4
abbrev Side := Fin 6
abbrev Dir := Fin 3
abbrev Quad (X : Type*) := Corner → X

def end0 : Side → Corner := ![0,2,0,1,0,1]
def end1 : Side → Corner := ![1,3,2,3,3,2]
def On (l : Side) (c : Corner) := c = end0 l ∨ c = end1 l
instance : DecidableRel On := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
def leftS : Dir → Side := ![0,2,4]
def rightS : Dir → Side := ![1,3,5]
def through : Dir → Corner → Side := ![![0,0,1,1], ![2,3,2,3], ![4,5,5,4]]

theorem side_dist : ∀ i, leftS i ≠ rightS i := by decide
theorem on_through : ∀ i c, On (through i c) c := by decide
theorem through_cases : ∀ i c, through i c = leftS i ∨ through i c = rightS i := by decide
theorem through_other : ∀ i j c, i ≠ j → through i c ≠ through j c := by decide
theorem no_shared_side : ∀ i j l, i ≠ j → (l = leftS i ∨ l = rightS i) →
    ¬ (l = leftS j ∨ l = rightS j) := by decide

theorem corner_pair : ∀ a b : Corner, a ≠ b → ∃ l,
    (end0 l = a ∧ end1 l = b) ∨ (end1 l = a ∧ end0 l = b) := by decide

theorem extra_corners : ∀ l, ∃ c d : Corner, ∀ k, On l k ∨ k = c ∨ k = d := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem two_sides : ∀ i j : Side, i ≠ j → (∀ c, On i c ∨ On j c) ∨
    ∃ a b c d : Corner, On i a ∧ On j a ∧ On i b ∧ On j c ∧
      ∀ k, k = a ∨ k = b ∨ k = c ∨ k = d := by decide

theorem other_three : ∀ c : Corner, ∃ u : Fin 3 → Corner, ∀ k, k = c ∨ ∃ j, k = u j := by
  intro c; exact ⟨c.succAbove, fun k => by
    by_cases h : k = c
    · exact Or.inl h
    · exact Or.inr (by simpa [eq_comm] using (Fin.exists_succAbove_eq_iff.mpr h))⟩

variable {X : Type*} [Fintype X] [Nonempty X] (G : SimpleGraph X) {D : ℕ}

def side (t : Quad X) (l : Side) := join G (t (end0 l)) (t (end1 l))
def tip (t : Quad X) (i : Dir) := join G (side G t (leftS i)) (side G t (rightS i))
abbrev pencil (t : Quad X) (i : Dir) (c : Corner) := side G t (through i c)

def Corners (t : Quad X) : Prop := ∀ l, OK G (t (end0 l)) (t (end1 l))
def Sides (t : Quad X) : Prop := Corners G t ∧ ∀ z : Side × Side, z.1 ≠ z.2 → OK G (side G t z.1) (side G t z.2)
def Pencils (t : Quad X) : Prop := Sides G t ∧ ∀ z : Corner × Dir, OK G (t z.1) (tip G t z.2)
def Clean (t : Quad X) : Prop := Pencils G t ∧ ∀ z : Dir × Dir, z.1 ≠ z.2 → OK G (tip G t z.1) (tip G t z.2)

variable {G} {t u : Quad X}
omit [Nonempty X] in
theorem Corners.pair (h : Corners G t) {a b : Corner} (hab : a ≠ b) : OK G (t a) (t b) := by
  obtain ⟨l,⟨ha,hb⟩|⟨hb,ha⟩⟩ := corner_pair _ _ hab
  · simpa [← ha, ← hb] using h l
  · simpa [← ha, ← hb] using ok_symm G (h l)

theorem Corners.inc (h : Corners G t) {l c} (hc : On l c) : G.Adj (t c) (side G t l) := by
  rcases hc with rfl|rfl
  · exact (join_adj G (h l)).1
  · exact (join_adj G (h l)).2

theorem Sides.pair (h : Sides G t) {i j} (he : i ≠ j) : OK G (side G t i) (side G t j) := h.2 (i,j) he

theorem Sides.inc (h : Sides G t) {i l} (hl : l = leftS i ∨ l = rightS i) : G.Adj (tip G t i) (side G t l) := by
  rcases hl with rfl|rfl
  · exact (join_adj G (h.pair (side_dist i))).1.symm
  · exact (join_adj G (h.pair (side_dist i))).2.symm

theorem Pencils.pair (h : Pencils G t) (c i) : OK G (t c) (tip G t i) := h.2 (c,i)
theorem Clean.pair (h : Clean G t) {i j} (he : i ≠ j) : OK G (tip G t i) (tip G t j) := h.2 (i,j) he

omit [Nonempty X] [Fintype X] in
theorem Chart.read (C : Chart G D) {x x' y y' : X} (he : x = x') (hy : G.Adj x y) (hy' : G.Adj x' y')
    (hi : C.ix x y = C.ix x' y') : y = y' := by subst x'; exact C.recover hy hy' hi

omit [Nonempty X] in
theorem common_congr {x x' y y' z z' : X} (h : OK G x y) (ex : x = x') (ey : y = y')
    (hx : G.Adj x z) (hy : G.Adj y z) (hx' : G.Adj x' z') (hy' : G.Adj y' z') : z = z' := by
  subst x'; subst y'; exact common_eq G h hx hy hx' hy'

theorem Sides.readCorner (h : Sides G t) (hu : Sides G u) {c c' : Corner} {i j : Dir}
    (hne : i ≠ j) (he : pencil G t i c = pencil G u i c') (hf : pencil G t j c = pencil G u j c') : t c = u c' :=
  common_congr (h.pair (through_other _ _ _ hne)) he hf
    (h.1.inc (on_through _ _)).symm (h.1.inc (on_through _ _)).symm
    (hu.1.inc (on_through _ _)).symm (hu.1.inc (on_through _ _)).symm

theorem Pencils.readLine (h : Pencils G t) (hu : Pencils G u) {c c' : Corner} {i : Dir}
    (hc : t c = u c') (hi : tip G t i = tip G u i) : pencil G t i c = pencil G u i c' :=
  common_congr (h.pair _ _) hc hi (h.1.1.inc (on_through _ _)) (h.1.inc (through_cases _ _))
    (hu.1.1.inc (on_through _ _)) (hu.1.inc (through_cases _ _))

/-- An original side contains no direction other than the one it defines. -/
theorem Pencils.only (h : Pencils G t) {l i} (ha : G.Adj (tip G t i) (side G t l)) :
    l = leftS i ∨ l = rightS i := by
  by_contra hn
  let c := end0 l
  have he : l ≠ through i c := fun eq => hn (eq ▸ through_cases i c)
  exact (h.pair c i).1 (common_eq G (h.1.pair he) (h.1.1.inc (Or.inl rfl : On l c)).symm
    (h.1.1.inc (on_through i c)).symm ha.symm (h.1.inc (through_cases i c)).symm)

end
end E713.Frame
