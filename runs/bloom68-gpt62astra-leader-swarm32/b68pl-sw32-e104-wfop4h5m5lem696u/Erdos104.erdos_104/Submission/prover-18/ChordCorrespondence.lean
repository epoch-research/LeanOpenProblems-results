import Submission.ProductSquare
import Submission.FieldCoincidence

/-! # Matched coordinates on an independent pair of varieties

These field statements turn the Taylor parity obstruction into a common
rational correspondence without any specialization argument on affine schemes.
-/

open IntermediateField
open scoped TensorProduct

namespace Erdos104.ChordCorrespondence

open FieldCoincidence FormalTaylor ProductSquare

universe u
variable {k A B : Type u} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]

/-- A coordinate equality over all joint realizations, conditioned on one other equality. -/
def Matched (k : Type u) [Field k] [Algebra k A] [Algebra k B] (z w : A) (s t : B) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] (f : A →ₐ[k] L) (g : B →ₐ[k] L), f z = g s → f w = g t

variable [CharZero k]

/-- Equality on matched fibers forces one common rational function of the matching coordinate. -/
theorem rational_of_matched {z w : A} {s t : B} (hz : Transcendental k z) (hs : Transcendental k s)
    (h : Matched k z w s t) : ∃ r : RatFunc k, atTrans hz r = w ∧ atTrans hs r = t := by
  let F := RatFunc k
  let a : F →ₐ[k] A := atTrans hz
  let b : F →ₐ[k] B := atTrans hs
  let := a.toRingHom.toAlgebra
  let := b.toRingHom.toAlgebra
  apply descend F
  intro L _ f g hbase
  let := (f.comp (algebraMap k A)).toAlgebra
  let f' : A →ₐ[k] L := ⟨f,fun _ ↦ rfl⟩
  have hb (r : k) : g (algebraMap k B r) = f (algebraMap k A r) := by
    have hh := hbase (algebraMap k F r)
    change f (a _) = g (b _) at hh
    simpa only [a.commutes,b.commutes] using hh.symm
  let g' : B →ₐ[k] L := ⟨g,hb⟩
  apply h L f' g'
  have hx := hbase RatFunc.X
  change f (atTrans hz RatFunc.X) = g (atTrans hs RatFunc.X) at hx
  change f z = g s
  simpa only [atTrans_X] using hx

/-- The square-root test implies both rational parametrizations; the second coordinate
is equally usable as a parameter. -/
theorem inverse_rationals (D : Derivation k B B) (hD : ExactConstants D)
    {E : Type*} [Field E] [Algebra (A ⊗[k] B) E] [IsFractionRing (A ⊗[k] B) E]
    {z w : A} {s t : B} (hz : Transcendental k z) (hw : Transcendental k w)
    (hs : Transcendental k s) (ht : Transcendental k t)
    (hsq : IsSquare (algebraMap (A ⊗[k] B) E (chord k z w s t * (4-chord k z w s t)))) :
    (∃ r : RatFunc k, atTrans hz r = w ∧ atTrans hs r = t) ∧
    (∃ q : RatFunc k, atTrans hw q = z ∧ atTrans ht q = s) := by
  have notZero (y : B) (h : Transcendental k y) : D y ≠ 0 := by
    intro h0
    obtain ⟨c,rfl⟩ := hD _ h0
    exact h (isAlgebraic_algebraMap _)
  constructor
  · apply rational_of_matched hz hs
    intro L _ _ f g hfg
    have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
    exact agree_of_square D g f hD z w s t hfg (notZero _ hs) hsq
  · apply rational_of_matched hw ht
    intro L _ _ f g hfg
    have : CharZero L := charZero_of_injective_ringHom (algebraMap k L).injective
    apply agree_of_square (E:=E) D g f hD w z t s hfg (notZero _ ht)
    simpa only [chord,mul_comm (gap k w t)] using hsq

omit [CharZero k] in
/-- Inverse rational parameters have actual maximum numerator/denominator degree one. -/
lemma degree_one {z w : A} (hz : Transcendental k z) (hw : Transcendental k w)
    {r q : RatFunc k} (hr : atTrans hz r = w) (hq : atTrans hw q = z) :
    max r.num.natDegree r.denom.natDegree = 1 := by
  have hwz : w ∈ k⟮z⟯ := hr ▸ (RatFunc.algEquivOfTranscendental z hz r).prop
  have hzw : z ∈ k⟮w⟯ := hq ▸ (RatFunc.algEquivOfTranscendental w hw q).prop
  have ha : k⟮r⟯ = k⟮(RatFunc.X : RatFunc k)⟯ := by
    apply IntermediateField.map_injective (atTrans hz)
    simp only [adjoin_map,Set.image_singleton,atTrans_X,hr]
    exact le_antisymm (adjoin_simple_le_iff.mpr hwz) (adjoin_simple_le_iff.mpr hzw)
  rw [← RatFunc.finrank_eq_max_natDegree, ha, RatFunc.adjoin_X, IntermediateField.finrank_top]

/-- Value of the affine-linear polynomial with coefficients `(a,b)` at `z`. -/
def lin (a b : k) (z : A) : A := algebraMap k A a*z + algebraMap k A b

omit [CharZero k] in
private lemma linear_formula {z : A} (hz : Transcendental k z) {r : RatFunc k}
    (hn : max r.num.natDegree r.denom.natDegree = 1) :
    atTrans hz r = lin (r.num.coeff 1) (r.num.coeff 0) z / lin (r.denom.coeff 1) (r.denom.coeff 0) z ∧
    lin (r.denom.coeff 1) (r.denom.coeff 0) z ≠ 0 := by
  have h₁ := Polynomial.eq_X_add_C_of_natDegree_le_one ((le_max_left ..).trans hn.le)
  have h₂ := Polynomial.eq_X_add_C_of_natDegree_le_one ((le_max_right ..).trans hn.le)
  have hl {p : Polynomial k} (h : p = Polynomial.C (p.coeff 1)*Polynomial.X + Polynomial.C (p.coeff 0)) :
      Polynomial.aeval z p = lin (p.coeff 1) (p.coeff 0) z := by
    conv_lhs => rw [h]
    simp [lin]
  have e : atTrans hz r = Polynomial.aeval z r.num / Polynomial.aeval z r.denom :=
    RatFunc.algEquivOfTranscendental_apply ..
  refine ⟨(by rwa [hl h₁,hl h₂] at e), ?_⟩
  rw [← hl h₂]
  exact (map_eq_zero_iff _ (transcendental_iff_injective.mp hz)).not.mpr r.denom_ne_zero

omit [CharZero k] in
/-- A reduced fraction of maximum degree one, representing a transcendental
function, genuinely has nonzero fractional-linear determinant. -/
private lemma determinant {z w : A} (hw : Transcendental k w) {a b c d : k}
    (he : w = lin a b z / lin c d z) (hne : lin c d z ≠ 0) : a*d ≠ b*c := by
  intro hdet
  by_cases hc : c = 0
  · subst c
    have hd : d ≠ 0 := fun h ↦ hne (by simp [lin,h])
    have ha : a = 0 := (mul_eq_zero.mp (by simpa using hdet)).resolve_right hd
    apply hw
    exact (show w = algebraMap k A (b/d) by simpa [lin,ha] using he) ▸ isAlgebraic_algebraMap _
  · apply hw
    suffices w = algebraMap k A (a/c) by exact this ▸ isAlgebraic_algebraMap _
    rw [he,map_div₀,div_eq_div_iff hne ((map_ne_zero _).mpr hc)]
    have h := congrArg (algebraMap k A) hdet
    simp only [map_mul] at h
    dsimp [lin]
    linear_combination -h

/-- Generic-product square criterion in split coordinates. Both roles lie on
the graph of a single nonconstant Möbius map over the base field. -/
theorem mobius (D : Derivation k B B) (hD : ExactConstants D)
    {E : Type*} [Field E] [Algebra (A ⊗[k] B) E] [IsFractionRing (A ⊗[k] B) E]
    {z w : A} {s t : B} (hz : Transcendental k z) (hw : Transcendental k w)
    (hs : Transcendental k s) (ht : Transcendental k t)
    (hsq : IsSquare (algebraMap (A ⊗[k] B) E (chord k z w s t * (4-chord k z w s t)))) :
    ∃ a b c d : k, a*d ≠ b*c ∧ lin c d z ≠ 0 ∧ lin c d s ≠ 0 ∧
      w = lin a b z / lin c d z ∧ t = lin a b s / lin c d s := by
  obtain ⟨⟨r,hr,hr'⟩,⟨q,hq,_⟩⟩ := inverse_rationals D hD hz hw hs ht hsq
  have H := degree_one hz hw hr hq
  obtain ⟨hzf,hzn⟩ := linear_formula hz H
  obtain ⟨hsf,hsn⟩ := linear_formula hs H
  exact ⟨_,_,_,_,determinant hw (hr.symm.trans hzf) hzn,hzn,hsn,hr.symm.trans hzf,hr'.symm.trans hsf⟩

end Erdos104.ChordCorrespondence
