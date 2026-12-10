import Submission.TwinField
/-! Paired circumcircles. -/
namespace Erdos104.TwinRows
open IntermediateField
variable {F K : Type*} [Field F] [Field K] [CharZero K] [Algebra F K]
theorem center_extension (S : IntermediateField F K) [FiniteDimensional F S]
    {a c q : Pt K} (hac : a ≠ c) (ha : Over S.toSubfield a) (hc : Over S.toSubfield c)
    (qa : d q a=1) (qc : d q c=1) :
    ∃ T : IntermediateField F K, S ≤ T ∧ FiniteDimensional F T ∧
      Module.finrank F T ≤ Module.finrank F S * 2 ∧ Over T.toSubfield q := by
  let x := root q a c
  let k : S := ⟨disc a c,disc_mem ha hc⟩
  have hh : x^2 = algebraMap S K k := root_sq qa qc
  let P : Polynomial S := Polynomial.X ^ 2 - Polynomial.C k
  have hp : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hz : (Polynomial.aeval x) P = 0 := by simp [P,hh]
  have hx : IsIntegral S x := ⟨P,hp,hz⟩
  let U := S⟮x⟯
  let T := U.restrictScalars F
  have _hU : FiniteDimensional S U := adjoin.finiteDimensional hx
  let : FiniteDimensional F U := FiniteDimensional.trans F S U
  have ht : S ≤ T := fun z hz => U.algebraMap_mem (⟨z,hz⟩ : S)
  refine ⟨T,ht,show FiniteDimensional F U from inferInstance,?_,?_⟩
  · have hmul : Module.finrank F S * Module.finrank S U = Module.finrank F U :=
      Module.finrank_mul_finrank F S U
    change Module.finrank F U ≤ _
    rw [← hmul]
    apply Nat.mul_le_mul_left
    rw [show Module.finrank S U = _ from adjoin.finrank hx]
    simpa only [P,Polynomial.natDegree_X_pow_sub_C] using Polynomial.natDegree_le_natDegree (minpoly.min S x hp hz)
  · exact over_of_root (ha.mono ht) (hc.mono ht) hac qa qc (mem_adjoin_simple_self S x)
theorem Star.extension (S : IntermediateField F K) [FiniteDimensional F S] {a b c c' q r : Pt K}
    (H : Star a b c c' q r) (hac : a ≠ c) (hac' : a≠c') (ha : Over S.toSubfield a)
    (hc : Over S.toSubfield c) (hc' : Over S.toSubfield c') :
    ∃ T : IntermediateField F K, S ≤ T ∧ FiniteDimensional F T ∧
      Module.finrank F T ≤ Module.finrank F S * 4 ∧
      Over T.toSubfield b ∧ Over T.toSubfield q ∧ Over T.toSubfield r := by
  obtain ⟨U, hSU, hFU, hud, hq⟩ := center_extension S hac ha hc H.qa H.qc
  obtain ⟨T,hUT,hFT,htd,hr⟩ := center_extension U hac' (ha.mono hSU) (hc'.mono hSU) H.ra H.rc
  have hST := hSU.trans hUT
  refine ⟨T,hST,hFT,by omega,?_,hq.mono hUT,hr⟩
  have he : q+r-a=b := by rw [H.opp]; abel
  have hb₁ := T.sub_mem (T.add_mem (hUT hq.1) hr.1) (hST ha.1)
  have hb₂ := T.sub_mem (T.add_mem (hUT hq.2) hr.2) (hST ha.2)
  rw [← he]; exact ⟨hb₁,hb₂⟩
theorem row_extension (S : IntermediateField F K) [FiniteDimensional F S] {a a' b c c' g g' : Pt K}
    (H : Fits a b c c') (G : Fits a' b g g') (hac : a≠c) (hac' : a≠c')
    (bg : b≠g) (bg' : b≠g') (ha : Over S.toSubfield a) (hc : Over S.toSubfield c)
    (hc' : Over S.toSubfield c') (hg : Over S.toSubfield g) (hg' : Over S.toSubfield g') :
    ∃ T : IntermediateField F K, S≤T ∧ FiniteDimensional F T ∧
      Module.finrank F T ≤ Module.finrank F S * 16 ∧ Over T.toSubfield a ∧ Over T.toSubfield a' := by
  obtain ⟨q,r,h⟩ := H
  obtain ⟨v,w,h'⟩ := G
  obtain ⟨U,hSU,hFU,hud,hb,-,-⟩ := h.extension S hac hac' ha hc hc'
  obtain ⟨T,hUT,hFT,htd,ha',-,-⟩ := h'.symm.extension U bg bg' hb (hg.mono hSU) (hg'.mono hSU)
  exact ⟨T,hSU.trans hUT,hFT,by omega,ha.mono (hSU.trans hUT),ha'⟩
omit [CharZero K] in
private theorem mapPt_over (S : Subfield K) (x : Pt S) : Over S (mapPt S.subtype x) :=
  ⟨x.1.property,x.2.property⟩
def asPt (S : Subfield K) (x : Pt K) (hx : Over S x) : Pt S := (⟨x.1,hx.1⟩,⟨x.2,hx.2⟩)
private theorem over_alg {S : Subfield K} {a b c c' q r : Pt K} (h : Star a b c c' q r)
    (ac : a≠c) (ac' : a≠c') (ha : Over S a) (hc : Over S c) (hc' : Over S c') :
    let A := (algebraicClosure S K).toSubfield
    Over A b ∧ Over A q ∧ Over A r := by
  let B : IntermediateField S K := ⊥
  have hB (p : Pt K) (hp : Over S p) : Over B.toSubfield p :=
    ⟨B.algebraMap_mem (⟨p.1,hp.1⟩ : S),B.algebraMap_mem (⟨p.2,hp.2⟩ : S)⟩
  obtain ⟨T,-,hT,-,hb,hq,hr⟩ := h.extension B ac ac' (hB _ ha) (hB _ hc) (hB _ hc')
  have sub : T ≤ algebraicClosure S K := fun x hx =>
    mem_algebraicClosure_iff.mpr ((IsIntegral.of_finite S (⟨x,hx⟩ : T)).isAlgebraic.algHom T.val)
  exact ⟨hb.mono sub, hq.mono sub, hr.mono sub⟩
theorem Clean.square [IsAlgClosed K] (S : Subfield K) (a a' c c' g g' : Pt S) {b : Pt K}
    (H : Fits (mapPt S.subtype a) b (mapPt S.subtype c) (mapPt S.subtype c'))
    (G : Fits (mapPt S.subtype a') b (mapPt S.subtype g) (mapPt S.subtype g'))
    (ac : a≠c) (ac' : a≠c') (ag : a'≠g) (ag' : a'≠g')
    (ab : mapPt S.subtype a ≠ b) (bc : b ≠ mapPt S.subtype c) (bc' : b ≠ mapPt S.subtype c')
    (hclean : Clean (mapPt S.subtype a) (mapPt S.subtype a') (mapPt S.subtype c) (mapPt S.subtype c')
      (mapPt S.subtype g) (mapPt S.subtype g')) :
    IsSquare (disc a c) ∨ IsSquare (disc a c') ∨ IsSquare (disc a c * disc a c') := by
  let A := algebraicClosure S K
  let iA := A.toSubfield.subtype
  let emb := algebraMap S A
  let lift := mapPt emb
  obtain ⟨q,r,h⟩ := H
  obtain ⟨p,t,g₀⟩ := G
  have inj := mapPt_injective S.subtype
  obtain ⟨hb,hq,hr⟩ := over_alg h (inj.ne ac) (inj.ne ac') (mapPt_over S a) (mapPt_over S c) (mapPt_over S c')
  obtain ⟨-,hp,ht⟩ := over_alg g₀ (inj.ne ag) (inj.ne ag') (mapPt_over S a') (mapPt_over S g) (mapPt_over S g')
  let sb := asPt A.toSubfield b hb
  have HA : Star (lift a) sb (lift c) (lift c') (asPt A.toSubfield q hq) (asPt A.toSubfield r hr) :=
    Star.of_map iA h
  have GA : Star (lift a') sb (lift g) (lift g') (asPt A.toSubfield p hp) (asPt A.toSubfield t ht) :=
    Star.of_map iA g₀
  exact Clean.square_galois HA GA.fits ac ac' (fun he => ab (congrArg (mapPt iA) he))
    (fun he => bc (congrArg (mapPt iA) he)) (fun he => bc' (congrArg (mapPt iA) he)) (Clean.of_map iA hclean)
end Erdos104.TwinRows
