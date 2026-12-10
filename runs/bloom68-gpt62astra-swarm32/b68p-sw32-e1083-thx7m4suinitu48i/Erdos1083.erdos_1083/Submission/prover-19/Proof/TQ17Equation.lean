import Submission.Proof.QSec17Algebra

/-! .                                                 

                                                                                
                                                                               
                                                                           
                                                                          
-/
noncomputable section
namespace Erdos1083.TopQuad17
open Module MvPolynomial LinearMap QuadSec17
variable {K V U τ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

/-- .                                                                                   
                                                                           -/
def NullChart (B : LinearMap.BilinForm K V) : Prop :=
  ∃ e v z : V, B e e = 0 ∧ B e v ≠ 0 ∧ B e z = 0 ∧ B z z ≠ 0

theorem NullChart.of_pair {B : LinearMap.BilinForm K V} (e f z : V)
    (hee : B e e = 0) (hef : B e f = 1) (hez : B e z = 0) (hzz : B z z ≠ 0) : NullChart B :=
  ⟨e, f, z, hee, hef.trans_ne one_ne_zero, hez, hzz⟩

theorem NullChart.of_sectionCondition {B : LinearMap.BilinForm K V} (hc : SectionCondition B) :
    NullChart B := by
  obtain ⟨e,v,hee,hev⟩ := hc.regular
  obtain ⟨z,hez,hzz⟩ := hc.nonflat (B e) (fun h ↦ hev (DFunLike.congr_fun h v))
  exact ⟨e,v,z,hee,hev,hez,hzz⟩

theorem NullChart.comap_equiv {B : LinearMap.BilinForm K V} (hc : NullChart B) (E : U ≃ₗ[K] V) :
    NullChart (B.compl₁₂ E.toLinearMap E.toLinearMap) := by
  obtain ⟨e,v,z,hee,hev,hez,hzz⟩ := hc
  exact ⟨E.symm e,E.symm v,E.symm z,by simpa,by simpa,by simpa,by simpa⟩

/-- .                                                                            
                                                                                  -/
structure TraceEquation (q : MvPolynomial τ K) : Prop where
  prime : Prime q
  degree : q.totalDegree = 2
  principal : ∀ p, (∀ x, eval x q = 0 → eval x p = 0) → q ∣ p

lemma eval_zero_of_dvd {q p : MvPolynomial τ K} (h : q ∣ p) (x : τ → K) (hx : eval x q = 0) :
    eval x p = 0 := by
  obtain ⟨g,rfl⟩ := h
  simp [hx]

section PolynomialChart
variable [Fintype τ] [Infinite K] [NeZero (2 : K)]

/-- .                                                                         
                                                        -/
private def rayCoord (q l : MvPolynomial τ K) (e : τ → K) (i : τ) : MvPolynomial (Option τ) K :=
  X none * (rename some l * X (some i) - rename some q * C (e i))

omit [Fintype τ] [Infinite K] [NeZero (2 : K)] in
private lemma eval_ray (q l : MvPolynomial τ K) (e : τ → K) (p : MvPolynomial τ K)
    (y : Option τ → K) : eval y (bind₁ (rayCoord q l e) p) =
      eval (y none • (eval (y ∘ some) l • (y ∘ some) - eval (y ∘ some) q • e)) p := by
  have hh := aeval_bind₁ y (rayCoord q l e) p
  simp only [aeval_eq_eval] at hh
  rw [hh]
  apply congrArg (fun w : τ → K ↦ eval w p)
  funext i
  simp [rayCoord, eval_rename]

/-- .                                                                    
                                                                             
                                                                            -/
theorem NullChart.traceEquation {B : LinearMap.BilinForm K (τ → K)} (h : NullChart B)
    (hs : B.IsSymm) : TraceEquation (quadPoly B) := by
  obtain ⟨e,v,z,hee,hev,hez,hzz⟩ := h
  let q := quadPoly B
  let l : Dual K (τ → K) := (2 : K) • B e
  have hl (x) : l x = 2 * B e x := rfl
  have hn : l ≠ 0 := fun he ↦ mul_ne_zero (NeZero.ne 2) hev (DFunLike.congr_fun he v)
  have hq : q ≠ 0 := fun he ↦ hzz (by simpa [q] using congrArg (eval z) he)
  have hd := (quadPoly_homogeneous B).totalDegree hq
  have hprincipal (p : MvPolynomial τ K) (hz : ∀ x, B x x = 0 → eval x p = 0) : q ∣ p :=
    quadric_dvd_of_vanish B hs e v z hee hev hez hzz p hz
  refine ⟨⟨hq, ?_, ?_⟩, hd, fun p hz ↦ hprincipal p (by simpa only [eval_quadPoly] using hz)⟩
  · intro hu
    have := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · let F := bind₁ (rayCoord q (linPoly l) e)
    have hF (p : MvPolynomial τ K) (hp : F p = 0) : q ∣ p := by
      have hnd : ¬ linPoly l ∣ q := fun hh ↦ hzz (by
        simpa only [q,eval_quadPoly] using eval_zero_of_dvd hh z (by simp [hl,hez]))
      apply ((irreducible_linPoly hn).isRelPrime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left
      apply hprincipal
      intro x hx
      rw [map_mul, eval_linPoly]
      by_cases hxl : l x = 0
      · simp [hxl]
      · let y : Option τ → K := fun i ↦ i.elim (l x)⁻¹ x
        have hy : y ∘ some = x := rfl
        have heval := eval_ray q (linPoly l) e p y
        change eval y (F p) = _ at heval
        rw [hp, map_zero, hy, eval_linPoly, show eval x q = 0 by simpa [q] using hx] at heval
        have hpz : eval x p = 0 := by
          simpa only [y, Option.elim_none, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hxl,
            one_smul] using heval.symm
        simp [hpz]
    intro a b hab
    have hz : F a * F b = 0 := by
      rw [← map_mul]
      apply MvPolynomial.funext
      intro y
      rw [map_zero, eval_ray]
      apply eval_zero_of_dvd hab
      rw [eval_quadPoly,eval_quadPoly,eval_linPoly,hl]
      simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hee, hs.eq (y ∘ some) e]
      ring
    exact (mul_eq_zero.mp hz).imp (hF a) (hF b)

end PolynomialChart
end Erdos1083.TopQuad17
