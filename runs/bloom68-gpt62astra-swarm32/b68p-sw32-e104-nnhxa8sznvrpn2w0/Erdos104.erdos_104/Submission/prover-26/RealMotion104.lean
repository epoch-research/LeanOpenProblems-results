import Submission.AffineSquare104
import Submission.SplitMotion104

/-!
# Simultaneous isometry of two concrete pairs of split real coordinates

A scalar match on either coordinate, a mixed lens discriminant and the
coefficient-compatible conjugations induce the same motion on both points.
-/

namespace Erdos104.RealMotion

noncomputable section
open Polynomial ChordMap SplitMotion
open scoped TensorProduct

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

/-- Mapping the coefficients of a reduced fraction. -/
def conjugateRat (σ : k →+* k) (f : RatFunc k) : RatFunc k :=
  algebraMap k[X] _ (f.num.map σ) / algebraMap k[X] _ (f.denom.map σ)

private theorem ev_fraction {z : E} (hz : Transcendental k z) (P Q : k[X]) :
    ev (algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q) z =
      aeval z P / aeval z Q := by
  let φ := (IntermediateField.adjoin k {z}).val.comp (RatFunc.algEquivOfTranscendental z hz).toAlgHom
  have hφ (p : k[X]) : φ (algebraMap k[X] (RatFunc k) p) = aeval z p := by
    simp [φ]
  rw [ev,← RatFunc.algEquivOfTranscendental_apply z hz]
  change φ (_ / _) = _
  rw [map_div₀, hφ, hφ]

/-- Scalar compatibility is enough, without an algebra homomorphism over
`k` (on which the conjugation need not be the identity). -/
theorem ev_conjugate (σ : k →+* k) (τ : E →+* E)
    (hc : ∀ a, τ (algebraMap k E a) = algebraMap k E (σ a))
    (f : RatFunc k) (z : E) (ht : Transcendental k (τ z)) :
    ev (conjugateRat σ f) (τ z) = τ (ev f z) := by
  have h : (algebraMap k E).comp σ = τ.comp (algebraMap k E) := RingHom.ext fun a => (hc a).symm
  rw [conjugateRat, ev_fraction ht,ev,map_div₀,map_aeval_eq_aeval_map h,map_aeval_eq_aeval_map h]

/-- Reality of a split-coordinate point. -/
def Paired (τ : E →+* E) (p : E × E) := τ p.1 = p.2 ∧ τ p.2 = p.1

private theorem nonconstant_of_match {t y : E} (hy : Transcendental k y) {f : RatFunc k}
    (h : y = ev f t) (a : k) : f ≠ RatFunc.C a := by
  rintro rfl
  apply hy
  simpa [h,ev] using (isAlgebraic_algebraMap (A:=E) a)

private theorem tensorDisc_swap {F G : Type*} [Field F] [Field G] [Algebra k F] [Algebra k G]
    (x : F×F) (y : G×G) : MixedTaylor.tensorDisc (k:=k) x.swap y.swap = MixedTaylor.tensorDisc x y := by
  simp only [MixedTaylor.tensorDisc,MixedTaylor.tensorSeparation,Prod.fst_swap,Prod.snd_swap]
  ring

universe u
variable {k F G K : Type u} [Field k] [CharZero k] [Field F] [Field G] [Field K]
  [Algebra k F] [Algebra k G] [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
  [IsAlgClosed k] [FinTrdeg k F]

private theorem diag_of_scalar {x x' : F × F} {y y' : G × G}
    (σ : k →+* k) (σF : F →+* F) (σG : G →+* G)
    (cF : ∀ a, σF (algebraMap k F a) = algebraMap k F (σ a))
    (cG : ∀ a, σG (algebraMap k G a) = algebraMap k G (σ a))
    (hp : σF x.1 = x.2) (hp' : σF x'.1 = x'.2) (hq : σG y.1 = y.2) (hq' : σG y'.1 = y'.2)
    (hx₁ : Transcendental k x.1) (hx₂ : Transcendental k x.2)
    (hy : AlgebraicIndependent k ![y.1,y.2])
    (hy'₁ : Transcendental k y'.1) (hy'₂ : Transcendental k y'.2)
    {f : RatFunc k} (hx'₁ : x'.1 = ev f x.1) (hy'₁e : y'.1 = ev f y.1)
    (h : IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x y) /
      algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x' y'))) :
    ∃ M : Diag k, x'=M.act x ∧ y'=M.act y := by
  let g := conjugateRat σ f
  have hx'₂ : x'.2 = ev g x.2 := by
    rw [← hp,← hp',hx'₁,ev_conjugate σ σF cF f _ (hp ▸ hx₂)]
  have hy'₂e : y'.2 = ev g y.2 := by
    have ht : Transcendental k y.2 := hy.transcendental 1
    rw [← hq,← hq',hy'₁e,ev_conjugate σ σG cG f _ (hq ▸ ht)]
  obtain ⟨m,b,d,hf,hg⟩ := AffineSquare.affine_of_square hx₁ hx₂ hy
    (nonconstant_of_match hy'₁ hy'₁e) (nonconstant_of_match hy'₂ hy'₂e)
    hx'₁ hx'₂ hy'₁e hy'₂e h
  exact ⟨⟨m,b,d⟩, Prod.ext (hx'₁.trans (hf ▸ ev_affine ..)) (hx'₂.trans (hg ▸ ev_affine ..)),
    Prod.ext (hy'₁e.trans (hf ▸ ev_affine ..)) (hy'₂e.trans (hg ▸ ev_affine ..))⟩

/-- Both output points are images by a single (possibly orientation-reversing)
split isometry over `k`. Only the column must dominate the plane; in the row,
its two coordinates may be dependent. The second column slot need only have
nonconstant coordinates. -/
theorem motion_of_scalar_match {x x' : F × F} {y y' : G × G}
    (σ : k →+* k) (σF : F →+* F) (σG : G →+* G)
    (cF : ∀ a, σF (algebraMap k F a) = algebraMap k F (σ a))
    (cG : ∀ a, σG (algebraMap k G a) = algebraMap k G (σ a))
    (hp : Paired σF x) (hp' : Paired σF x') (hq : Paired σG y) (hq' : Paired σG y')
    (hx₁ : Transcendental k x.1) (hx₂ : Transcendental k x.2)
    (hy : AlgebraicIndependent k ![y.1,y.2])
    (hy'₁ : Transcendental k y'.1) (hy'₂ : Transcendental k y'.2)
    (hm : (∃ f : RatFunc k, x'.1 = ev f x.1 ∧ y'.1 = ev f y.1) ∨
      (∃ f : RatFunc k, x'.2 = ev f x.1 ∧ y'.2 = ev f y.1))
    (h : IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x y) /
      algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x' y'))) :
    ∃ M : Motion k, x'=M.act x ∧ y'=M.act y := by
  rcases hm with ⟨f,hf,hg⟩ | ⟨f,hf,hg⟩
  · obtain ⟨m,hx,hy⟩ := diag_of_scalar σ σF σG cF cG hp.1 hp'.1 hq.1 hq'.1
      hx₁ hx₂ hy hy'₁ hy'₂ hf hg h
    exact ⟨⟨m,false⟩, hx, hy⟩
  · rw [← tensorDisc_swap x' y'] at h
    obtain ⟨m,hm,hn⟩ := diag_of_scalar (x':=x'.swap) (y':=y'.swap) σ σF σG cF cG
      hp.1 hp'.2 hq.1 hq'.2 hx₁ hx₂ hy hy'₂ hy'₁ hf hg h
    let M : Motion k := ⟨⟨m.m⁻¹,m.d,m.b⟩,true⟩
    have he {L : Type u} [Field L] [Algebra k L] (s : L × L) : (m.act s).swap = M.act s := by
      simp [M, Motion.act,Diag.act,orient]
    exact ⟨M,(congrArg Prod.swap hm).trans (he x),(congrArg Prod.swap hn).trans (he y)⟩

end
end Erdos104.RealMotion
