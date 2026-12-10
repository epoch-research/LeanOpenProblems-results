import Submission.HNSix.AngLimits

/-! # Pure angular no-seam theorem

A dense open system of P,D,E marks of period six, with closed adjacency
and antipodal exclusions as in `Coloring`, cannot put P and D in two
complementary closed projective arcs (projective period three). This is
only an angular theorem: it takes no position on how a plane coloring
might induce its geometric hypotheses.
-/
namespace HNSix.Angular
open Set Words

/-- Perhaps more directly geometric: the allowed closed arcs expressed
    as a union of their real lifts imply the open-interval exclusions. -/
theorem separated_of_closed_lifts (C : Coloring) (u a : ℝ)
    (pBand : ∀ x ∈ C.P, ∃ j : ℤ, x ∈ Icc (u + 3*(j:ℝ)) (u+a + 3*(j:ℝ)))
    (dBand : ∀ x ∈ C.D, ∃ j : ℤ, x ∈ Icc (u+a + 3*(j:ℝ)) (u+3 + 3*(j:ℝ))) :
    Separated C u a := by
  constructor
  · intro k x ⟨hl,hr⟩ hp
    obtain ⟨j,hlo,hhi⟩ := pBand x hp
    rcases le_or_gt j k with hj | hj
    · have : (j:ℝ) ≤ k := by exact_mod_cast hj
      linarith
    · have : (k:ℝ)+1 ≤ j := by exact_mod_cast (show k+1 ≤ j by omega)
      linarith
  · intro k x ⟨hl,hr⟩ hd
    obtain ⟨j,hlo,hhi⟩ := dBand x hd
    rcases le_or_gt k j with hj | hj
    · have : (k:ℝ) ≤ j := by exact_mod_cast hj
      linarith
    · have : (j:ℝ)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
      linarith

/-- No choice of cut or band width works. The bandwidth lemma already
    derives `1 ≤ a ≤ 2` without a separate input bounding `a`. -/
theorem not_separated (C : Coloring) (u a : ℝ) : ¬ Separated C u a := by
  intro hsep
  obtain ⟨ha, ha'⟩ := C.bandwidths hsep
  let s := a - 1
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hs' : s ≤ 1 := by dsimp [s]; linarith
  have has : a = 1+s := by dsimp [s]; ring
  obtain ⟨leftOK,rightOK⟩ := C.strip_types hs hs' (has ▸ hsep)
  by_cases hz : s = 0
  · have hok : C.StripOK .B u (u+1) := by simpa [hz] using rightOK
    obtain ⟨i,j,hi,hj,hij⟩ := C.endpoints hok (by linarith)
    exact noOne .B i j hij (C.compatible hj (C.limit_shift hi))
  by_cases ho : s = 1
  · have hok : C.StripOK .A u (u+1) := by simpa [ho] using leftOK
    obtain ⟨i,j,hi,hj,hij⟩ := C.endpoints hok (by linarith)
    exact noOne .A i j hij (C.compatible hj (C.limit_shift hi))
  · obtain ⟨i,j,hi,hj,hij⟩ := C.endpoints leftOK (by linarith [lt_of_le_of_ne hs (Ne.symm hz)])
    obtain ⟨k,l,hk,hl,hkl⟩ := C.endpoints rightOK (by linarith [lt_of_le_of_ne hs' ho])
    exact noTwo i j k l hij hkl (C.compatible hj hk) (C.compatible hl (C.limit_shift hi))

set_option linter.unusedVariables false in
/-- Public geometric interface, with offset `u` and arc length `a`. -/
theorem impossible (C : Coloring) (u a : ℝ) (ha0 : 0 ≤ a) (ha3 : a ≤ 3)
    (hsep : Separated C u a) : False :=
  not_separated C u a hsep

end HNSix.Angular
