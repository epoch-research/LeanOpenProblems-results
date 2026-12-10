import Submission.FrameLower713Recipes

/-!
# Partial-incidence geometry of a completed frame

The only geometric assumption here is linearity. Away from collinear triples,
the six sides are distinct. In a completed diagram no frame corner lies on an
unintended side (this would give three collinear corners); then no diagonal
point is a corner. A diagonal point on an unintended side would be a *second*
meet of that side and one of its own sides. This proves rolewise separation,
except that the two last lines may be equal, which is exactly what is wanted.
-/

namespace FrameLower713
open QuadrangleLatin713 DesignTrim713 Fano713.Label

variable {V : Type*} (G : SimpleGraph V) (L : Lab → V)

/-- An available incidence subdiagram, up through the specified layer. -/
def HasEdges (u : ℕ) := ∀ i j, Edge u i j → G.Adj (L i) (L j)

/-- Three of the four ordered corner slots are incident to a line. -/
def HasTriple : Prop := ∃ k : Lab, k.val < 4 ∧ ∃ v : V,
  ∀ i : Lab, i.val < 4 → i ≠ k → G.Adj v (L i)

def SidesApart := ∀ s t, layer s = 1 → layer t = 1 → s ≠ t → L s ≠ L t

def PointsApart := ∀ p q : Lab, p.val < 7 → q.val < 7 → p ≠ q → L p ≠ L q

variable {G L}

lemma HasEdges.mono {u w : ℕ} (h : HasEdges G L u) (hw : w ≤ u) : HasEdges G L w := by
  intro i j e
  apply h; rcases e with ⟨hj,hju,hpair⟩ | ⟨hi,hiu,hpair⟩
  · exact Or.inl ⟨hj,hju.trans hw,hpair⟩
  · exact Or.inr ⟨hi,hiu.trans hw,hpair⟩

/-- The union of two different pairs of corner slots contains a triple. -/
private lemma two_sides (s t : Lab) (hs : layer s = 1) (ht : layer t = 1) (hst : s ≠ t) :
    ∃ k : Lab, k.val < 4 ∧ ∀ i : Lab, i.val < 4 → i ≠ k → Edge 1 s i ∨ Edge 1 t i := by
  decide +revert

theorem sidesApart_of_noTriple (h : HasEdges G L 1) (hn : ¬ HasTriple G L) : SidesApart L := by
  intro s t hs ht hst he
  obtain ⟨k,hk,hit⟩ := two_sides s t hs ht hst
  apply hn; refine ⟨k,hk,L s,?_⟩
  intro i hi hik
  rcases hit i hi hik with e | e
  · exact h s i e
  · rw [he]; exact h t i e

/-- A corner outside a named side's two endpoints completes a triple on it. -/
private lemma add_corner (p s : Lab) (hp : p.val < 4) (hs : layer s = 1) (hn : ¬ Edge 3 p s) :
    ∃ k : Lab, k.val < 4 ∧ ∀ i : Lab, i.val < 4 → i ≠ k → i = p ∨ Edge 3 s i := by
  decide +revert

private lemma corner_off (h : HasEdges G L 3) (hn : ¬ HasTriple G L)
    {p s : Lab} (hp : p.val < 4) (hs : layer s = 1) (he : ¬ Edge 3 p s) : ¬ G.Adj (L p) (L s) := by
  intro e
  obtain ⟨k,hk,hit⟩ := add_corner p s hp hs he
  apply hn; refine ⟨k,hk,L s,?_⟩
  intro i hi hik
  rcases hit i hi hik with rfl | e'
  · exact e.symm
  · exact h s i e'

/-- One of the opposite sides defining a given diagonal misses a given corner. -/
private lemma opposite_away (p x : Lab) (hp : p.val < 4) (hx : layer x = 2) :
    ∃ s : Lab, layer s = 1 ∧ Edge 3 x s ∧ ¬ Edge 3 p s := by decide +revert

private lemma corner_ne_diagonal (h : HasEdges G L 3) (hn : ¬ HasTriple G L)
    {p x : Lab} (hp : p.val < 4) (hx : layer x = 2) : L p ≠ L x := by
  intro he
  obtain ⟨s,hs,hxs,hps⟩ := opposite_away p x hp hx
  apply corner_off h hn hp hs hps; rw [he]; exact h x s hxs

/-- For an unintended diagonal/side incidence `x,s`, pick a side `r` through
`x` meeting `s` at an actual corner `p`. -/
private lemma unintended (x s : Lab) (hx : layer x = 2) (hs : layer s = 1) (he : ¬ Edge 3 x s) :
    ∃ r p : Lab, layer r = 1 ∧ r ≠ s ∧ p.val < 4 ∧ Edge 3 x r ∧ Edge 3 p r ∧ Edge 3 p s := by
  decide +revert

/-- No extra incidences with any of the six side lines. This is stronger than
merely asking that the host graph be simple: the proof uses the unique meet. -/
theorem point_off_side (hl : Linear G) (h : HasEdges G L 3) (hn : ¬ HasTriple G L)
    {p s : Lab} (hp : p.val < 7) (hs : layer s = 1) (he : ¬ Edge 3 p s) : ¬ G.Adj (L p) (L s) := by
  by_cases hc : p.val < 4
  · exact corner_off h hn hc hs he
  have hx : layer p = 2 := by simp [layer, hc, hp]
  obtain ⟨r,a,hr,hrs,ha,hpr,har,has⟩ := unintended p s hx hs he
  intro eps
  have hrne := sidesApart_of_noTriple (h.mono (by decide)) hn r s hr hs hrs
  exact corner_ne_diagonal h hn ha hx (hl hrne (h a r har).symm (h a s has).symm
    (h p r hpr).symm eps.symm)

private lemma separating_side (p q : Lab) (hp : p.val < 7) (hq : q.val < 7) (hpq : p ≠ q) :
    ∃ s : Lab, layer s = 1 ∧ Edge 3 p s ∧ ¬ Edge 3 q s := by decide +revert

theorem pointsApart_of_noTriple (hl : Linear G) (h : HasEdges G L 3) (hn : ¬ HasTriple G L) :
    PointsApart L := by
  intro p q hp hq hpq he
  obtain ⟨s,hs,hps,hqs⟩ := separating_side p q hp hq hpq
  apply point_off_side hl h hn hq hs hqs; rw [← he]; exact h p s hps

private lemma separating_diagonal (s k : Lab) (hs : layer s = 1) (hk : layer k = 3) :
    ∃ p : Lab, p.val < 7 ∧ Edge 3 p k ∧ ¬ Edge 3 p s := by decide +revert

private lemma side_ne_last (hl : Linear G) (h : HasEdges G L 3) (hn : ¬ HasTriple G L)
    {s k : Lab} (hs : layer s = 1) (hk : layer k = 3) : L s ≠ L k := by
  intro he
  obtain ⟨p,hp,hpk,hps⟩ := separating_diagonal s k hs hk
  apply point_off_side hl h hn hp hs hps; rw [he]; exact h p k hpk

private theorem line_cases (s : Lab) (hs : 7 ≤ s.val) : layer s = 1 ∨ layer s = 3 := by decide +revert

/-- The only remaining possible equality of two distinct line labels is XY=YZ. -/
theorem lines_ne_except_last (hl : Linear G) (h : HasEdges G L 3) (hn : ¬ HasTriple G L)
    {s t : Lab} (hs : 7 ≤ s.val) (ht : 7 ≤ t.val) (hst : s ≠ t)
    (hlast : layer s = 3 → layer t = 3 → L s ≠ L t) : L s ≠ L t := by
  rcases line_cases s hs with h1 | h3 <;> rcases line_cases t ht with g1 | g3
  · exact sidesApart_of_noTriple (h.mono (by decide)) hn s t h1 g1 hst
  · exact side_ne_last hl h hn h1 g3
  · exact (side_ne_last hl h hn g1 h3).symm
  · exact hlast h3 g3

end FrameLower713
