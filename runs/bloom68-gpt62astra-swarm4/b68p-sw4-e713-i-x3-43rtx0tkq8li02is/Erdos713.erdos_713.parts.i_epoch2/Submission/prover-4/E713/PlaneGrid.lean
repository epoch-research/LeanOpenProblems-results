import Submission.E713.PlaneGridLabels

/-! In a linear ordinary graph with no injective `Broken` configuration, every
`TrueBox` of a pencil chart supplies an eligible direction in which it is a passing
partial Latin rectangle. -/

namespace E713.Pencil
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

/-- If the two tested diagonals gave unequal directions, the box would exhibit a
`Broken` with all point and line labels distinct. Equality of the directions instead
exhibits its two diagonal lines as the repeated symbols of a `PLRect`. -/
theorem trueBox_rect (A : Axis G) (hG : Linear G) (hn : IsEmpty (Broken G)) (I : Finset V)
    (hI : ∀ i ∈ I, G.Adj A.l i ∧ i ≠ A.h ∧ i ≠ A.v) (z : A.Box) (hz : A.TrueBox I z) :
    ∃ i ∈ I, E713.Latin.PLRect (A.word i) z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  rcases z with ⟨r,r',c,c'⟩
  obtain ⟨hr,hc,hrl,hrl',hcl,hcl',a,b,e,d,ha,hb,he,hd,oka,okb,oke,okd,
    ⟨u,s,hau,hdu,hs,hsu,hlu⟩,⟨w,t,hbw,hew,ht,htw,hlw⟩,hnoa,hnob,hnoe,hnod⟩ := hz
  have hul : u ≠ A.l := fun h => cell_off A hG ha (h ▸ hau.symm)
  have hwl : w ≠ A.l := fun h => cell_off A hG hb (h ▸ hbw.symm)
  let U : A.Symbol s := ⟨u,hsu,hul⟩
  let W : A.Symbol t := ⟨w,htw,hwl⟩
  by_cases hst : s = t
  · subst t
    have hs' := (hI s hs).1
    exact ⟨s,hs,U,W,word_of_adj A hG hs' ha U hau,word_of_adj A hG hs' hd U hdu,
      word_of_adj A hG hs' hb W hbw,word_of_adj A hG hs' he W hew⟩
  · let B : PlaneGridDetail.Frame A := {
      r := r, r' := r', c := c, c' := c', a := a, b := b, e := e, d := d,
      s := s, t := t, u := U, w := W, rowNe := hr, colNe := hc,
      dirS := hI s hs, dirT := hI t ht, offR := hrl, offR' := hrl',
      offC := hcl, offC' := hcl', offU := hlu, offW := hlw,
      cellA := ha, cellB := hb, cellE := he, cellD := hd,
      okA := oka, okB := okb, okE := oke, okD := okd,
      au := hau, du := hdu, bw := hbw, ew := hew,
      noA := hnoa, noB := hnob, noE := hnoe, noD := hnod }
    exact (hn.false (B.broken hG hst)).elim

end
end E713.Pencil
