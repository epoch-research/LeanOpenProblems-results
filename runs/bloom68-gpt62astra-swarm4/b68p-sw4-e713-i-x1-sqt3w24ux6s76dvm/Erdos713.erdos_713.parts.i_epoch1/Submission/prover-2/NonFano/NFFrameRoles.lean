import Submission.NonFano.NFGeometryDefs

/-! The six sides in the order used by `row` and `fanoRow`. A construction is
indexed just by its four ordered base labels, even at pairs of high codegree. -/
namespace NonFano.Geo.FrameCount
open SimpleGraph Finset

abbrev Base (V : Type*) := Fin 4 → V

def leftEnd : Fin 6 → Fin 4 := ![0,2,0,1,0,1]
def rightEnd : Fin 6 → Fin 4 := ![1,3,2,3,3,2]
def firstSide : Fin 3 → Fin 6 := ![0,2,4]
def secondSide : Fin 3 → Fin 6 := ![1,3,5]
abbrev OnBase (i : Fin 4) (s : Fin 6) := i = leftEnd s ∨ i = rightEnd s
abbrev OnDiag (t : Fin 3) (s : Fin 6) := s = firstSide t ∨ s = secondSide t
abbrev Covers (a b c d : Fin 4) := ∀ i : Fin 4, i = a ∨ i = b ∨ i = c ∨ i = d

lemma ends_ne : ∀ s, leftEnd s ≠ rightEnd s := by decide
lemma sides_ne : ∀ t, firstSide t ≠ secondSide t := by decide
lemma complete_pair : ∀ a b, a ≠ b → ∃ c d, Covers a b c d := by decide

/-- Either these two sides cover all four endpoints directly, or we can
order the bases as their common endpoint, two other endpoints and a free base. -/
lemma side_cases : ∀ s t : Fin 6, s ≠ t →
    Covers (leftEnd s) (rightEnd s) (leftEnd t) (rightEnd t) ∨
    ∃ a b c d, Covers a b c d ∧ OnBase a s ∧ OnBase a t ∧ OnBase b s ∧ OnBase c t := by decide

/-- Order the bases starting with the prescribed base, on the indicated
member of a diagonal point's pencil of two sides. -/
lemma mix_order : ∀ (a : Fin 4) (t : Fin 3), ∃ s v b,
    OnDiag t s ∧ OnDiag t v ∧ OnBase a s ∧ OnBase b s ∧ Covers a b (leftEnd v) (rightEnd v) := by decide

/-- The four cross meets of two different opposite-side pencils recover the bases. -/
lemma cross_order : ∀ t u : Fin 3, t ≠ u → ∃ a b c d, Covers a b c d ∧
    (OnBase a (firstSide t) ∧ OnBase a (firstSide u)) ∧
    (OnBase b (firstSide t) ∧ OnBase b (secondSide u)) ∧
    (OnBase c (secondSide t) ∧ OnBase c (firstSide u)) ∧
    (OnBase d (secondSide t) ∧ OnBase d (secondSide u)) := by
  intro t u h
  fin_cases t <;> fin_cases u
  · exact (h rfl).elim
  · exact ⟨0,1,2,3,by decide⟩
  · exact ⟨0,1,3,2,by decide⟩
  · exact ⟨0,2,1,3,by decide⟩
  · exact (h rfl).elim
  · exact ⟨0,2,3,1,by decide⟩
  · exact ⟨0,3,1,2,by decide⟩
  · exact ⟨0,3,2,1,by decide⟩
  · exact (h rfl).elim
lemma pencils_disjoint : ∀ t u s, OnDiag t s → OnDiag u s → t = u := by decide
lemma shared_end : ∀ t s, ¬ OnDiag t s → ∃ r a, OnDiag t r ∧ r ≠ s ∧ OnBase a r ∧ OnBase a s := by decide

variable {V : Type*} (G : SimpleGraph V)

/-- Used for every join and meet. Missing pairs have a total default value;
no incidence with that value is used until an existence test has passed. -/
noncomputable def pick (x y : V) : V := by
  classical exact if h : ∃ z, G.Adj x z ∧ G.Adj y z then h.choose else x

variable {G} in
lemma pick_spec {x y : V} (h : Uniq G x y) :
    G.Adj x (pick G x y) ∧ G.Adj y (pick G x y) := by
  classical
  rw [pick, dif_pos h.2.exists]
  exact h.2.exists.choose_spec

variable {G} in
lemma pick_eq {x y z : V} (h : Uniq G x y) (hx : G.Adj x z) (hy : G.Adj y z) :
    pick G x y = z := h.eq (pick_spec h) ⟨hx,hy⟩

noncomputable def side (q : Base V) (s : Fin 6) := pick G (q (leftEnd s)) (q (rightEnd s))
noncomputable def diag (q : Base V) (t : Fin 3) := pick G (side G q (firstSide t)) (side G q (secondSide t))

/-- In addition to uniqueness, exclude adjacency between point roles, so a
copy obtained later will live in the ordinary graph, not just the double cover.
For uniform counting we may impose the stronger test on the six sides too. -/
def Safe (x y : V) : Prop := Uniq G x y ∧ ¬ G.Adj x y
variable {G} in
lemma Safe.symm {x y : V} (h : Safe G x y) : Safe G y x := ⟨h.1.symm, fun e => h.2 e.symm⟩

def BaseOK (q : Base V) : Prop := ∀ i j, i ≠ j → Safe G (q i) (q j)
def SideOK (q : Base V) : Prop := ∀ s t, s ≠ t → Safe G (side G q s) (side G q t)
def MixOK (q : Base V) : Prop := ∀ i t, Safe G (q i) (diag G q t)
def DiagOK (q : Base V) : Prop := ∀ t u, t ≠ u → Safe G (diag G q t) (diag G q u)
structure Clean (q : Base V) : Prop where
  base : BaseOK G q
  sides : SideOK G q
  mix : MixOK G q
  diags : DiagOK G q

variable {G} {q : Base V}
lemma base_on (hb : BaseOK G q) {i s} (hi : OnBase i s) : G.Adj (q i) (side G q s) := by
  have h := pick_spec (hb _ _ (ends_ne s)).1
  rcases hi with rfl | rfl
  · exact h.1
  · exact h.2
lemma diag_on (hs : SideOK G q) {t s} (hi : OnDiag t s) : G.Adj (diag G q t) (side G q s) := by
  have h := pick_spec (hs _ _ (sides_ne t)).1
  rcases hi with rfl | rfl
  · exact h.1.symm
  · exact h.2.symm

lemma cross_pick (hb : BaseOK G q) (hs : SideOK G q) {t u : Fin 3} (htu : t ≠ u)
    {s v a} (h₁ : OnDiag t s) (h₂ : OnDiag u v) (ha : OnBase a s ∧ OnBase a v) :
    pick G (side G q s) (side G q v) = q a := by
  have hne : s ≠ v := fun e => htu (pencils_disjoint t u v (e ▸ h₁) h₂)
  exact pick_eq (hs _ _ hne).1 (base_on hb ha.1).symm (base_on hb ha.2).symm

end NonFano.Geo.FrameCount
