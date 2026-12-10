import Submission.Proof.CarrierLiftContact

/-! # A quartic on the intercept deformation of its tangent

We take its *other* two ordinary intersections as marked inputs. The residual
quadratic has a simple discriminant, without any restriction on the derivatives
of the two chosen Hensel lifts. -/
namespace Audit104.CarrierLift
noncomputable section
open Polynomial IntermediateField
open scoped PowerSeries LaurentSeries
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The two marked series and the coefficients left after their removal. -/
structure MixedSection (P : K⟦X⟧[X]) where
  U : K⟦X⟧
  V : K⟦X⟧
  B : K⟦X⟧
  D : K⟦X⟧
  distinct : res U ≠ res V
  transverseU : (P.map res).derivative.eval (res U) ≠ 0
  transverseV : (P.map res).derivative.eval (res V) ≠ 0
  factorization : P = (X-C U)*(X-C V)*(X^2+C B*X+C D)
  zero : res (B^2-4*D) = 0
  simple : jet (B^2-4*D) ≠ 0

theorem monic_quadratic_form {R : Type*} [CommRing R] {q : R[X]} (h : q.Monic) (hd : q.natDegree = 2) :
    q = X^2+C (q.coeff 1)*X+C (q.coeff 0) := by
  ext i; have h₂ : q.coeff 2 = 1 := hd ▸ h.coeff_natDegree
  by_cases hi : 2 < i
  · simp [coeff_eq_zero_of_natDegree_lt (hd ▸ hi),coeff_X,coeff_X_pow,coeff_C,show i ≠ 0 by omega,
      show 1 ≠ i by omega,show i ≠ 2 by omega]
  · interval_cases i <;> simp [h₂]

theorem mixed_section [IsAlgClosed K] [CharZero K] (P : K⟦X⟧[X]) (hm : P.Monic) (hd : P.natDegree = 4)
    (r : K) (h : Ordinary (P.map res) r) (ht : jet (P.eval (PowerSeries.C r)) ≠ 0) : Nonempty (MixedSection P) := by
  obtain ⟨u,v,hu,hv,huv,pu,pv,du,dv⟩ := h.other_roots ((hm.natDegree_map res).trans hd)
  obtain ⟨U,pU,sU⟩ := hensel_root hm pu du
  obtain ⟨V,pV,sV⟩ := hensel_root hm pv dv
  obtain ⟨Q,e⟩ := dvd_iff_isRoot.mpr pU
  have ne : V - U ≠ 0 := sub_ne_zero.mpr fun eq ↦ huv (sU.symm.trans ((congrArg res eq.symm).trans sV))
  have qv : Q.eval V = 0 := by simpa [e,ne] using pV
  obtain ⟨q,f⟩ := dvd_iff_isRoot.mpr qv
  have qm : q.Monic := by simpa only [e,f,Monic,leadingCoeff_monic_mul (monic_X_sub_C _)] using hm
  have deg : q.natDegree = 2 := by
    rw [e,f,(monic_X_sub_C U).natDegree_mul ((monic_X_sub_C V).mul qm),
      (monic_X_sub_C V).natDegree_mul qm,natDegree_X_sub_C,natDegree_X_sub_C] at hd; omega
  let b := q.coeff 1; let d := q.coeff 0
  have shape : P = (X-C U)*(X-C V)*(X^2+C b*X+C d) := by rw [e,f,mul_assoc,← monic_quadratic_form qm deg]
  have spec : P.map res = (X-C u)*(X-C v)*(X^2+C (res b)*X+C (res d)) := by simp [shape,sU,sV]
  have u' := sub_ne_zero.mpr hu.symm; have v' := sub_ne_zero.mpr hv.symm
  have rt : r^2+res b*r+res d = 0 := by simpa [spec,u',v'] using h.root
  have db : 2*r+res b = 0 := by
    have hz := h.tangent
    rw [spec,derivative_mul] at hz
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow,rt,mul_zero,zero_add] at hz
    have hh := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero u' v')
    rw [derivative_add,derivative_add,derivative_C,derivative_C_mul_X,derivative_pow,derivative_X] at hh
    simpa [C_ofNat] using hh
  have hh := discriminant_simple (1:K⟦X⟧) b d U V r (by simp) (by simpa using db) (by simpa using rt) (by
    change jet ((PowerSeries.C r-U)*(PowerSeries.C r-V)*_) ≠ 0
    simpa [shape] using ht)
  exact ⟨⟨U,V,b,d,sU ▸ sV ▸ huv,sU ▸ du,sV ▸ dv,shape,by simpa using hh.1,by simpa using hh.2⟩⟩

/-- Displace only the intercept. The value at the *fixed* contact has first
coefficient `F_y(r,s)`; this is a transverse test even at a singular quartic's
generic smooth contact. `g` permits monic normalization by the frozen slope. -/
def family (F : Bivar k) (m n g : K) : K⟦X⟧[X] := C (PowerSeries.C g) *
  cut F (PowerSeries.C m) (PowerSeries.C n+PowerSeries.X)

theorem map_cut {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (F : Bivar k) (m n : R) : (cut F m n).map f.toRingHom = cut F (f m) (f n) := by
  let j := Polynomial.mapAlgHom f
  have h := val₂_map j F X (C m*X+C n)
  simpa [j,cut] using h

theorem residue_family (F : Bivar k) (m n g : K) : (family F m n g).map res = C g*cut F m n := by
  let j : K⟦X⟧ →ₐ[k] K := ⟨res,fun c ↦ by simp [res,PowerSeries.algebraMap_apply]⟩
  rw [family,Polynomial.map_mul,Polynomial.map_C,show res = j.toRingHom from rfl,map_cut]
  simp [j,res]

private theorem jet_value (F : Bivar k) (x y : K⟦X⟧) : jet (val₂ F x y) =
    val₂ (Fx F) (res x) (res y)*jet x + val₂ (Fy F) (res x) (res y)*jet y := by
  let j : K⟦X⟧ →ₐ[k] K := ⟨res,fun c ↦ by simp [res,PowerSeries.algebraMap_apply]⟩
  have rmap (p : Bivar k) : res (val₂ p x y) = val₂ p (res x) (res y) := val₂_map j p x y
  induction F using MvPolynomial.induction_on with
  | C c => simp [val₂,Fx,Fy,jet,PowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [val₂,Fx,Fy,map_add] at *; simp only [jet] at *; rw [hp,hq]; ring
  | mul_X p i hp => fin_cases i <;>
      simp only [val₂,Fx,Fy,map_mul,MvPolynomial.aeval_X,Derivation.leibniz,smul_eq_mul,map_add,
        MvPolynomial.pderiv_X,Pi.single_apply] at * <;>
      simp only [jet,PowerSeries.coeff_one_mul,← show (res : K⟦X⟧ →+* K) = PowerSeries.constantCoeff from rfl,rmap] at * <;>
      simp_all <;> ring

theorem family_jet (F : Bivar k) (m n g r : K) : jet ((family F m n g).eval (PowerSeries.C r)) =
    g*val₂ (Fy F) r (m*r+n) := by
  rw [family,eval_mul,eval_C,eval_cut,jet,PowerSeries.coeff_one_mul]
  change _ * res _ + jet (val₂ F _ _) * res _ = _
  rw [jet_value]; simp [jet,res,mul_comm]

theorem Ordinary.scale {P : K[X]} {r g : K} (h : Ordinary P r) (hg : g ≠ 0) : Ordinary (C g * P) r := by
  exact ⟨by simp [h.root],by simp [h.tangent],by simp [hg,h.ordinary],fun u p q ↦
    h.unique u (by simpa [hg] using p) (by simpa [hg] using q)⟩

/-- No contact values, intersections, deformation, roots or jets as input. -/
theorem tangent_mixed [CharZero K] [IsAlgClosed K] (F : Bivar k) (proj : Projection F K) {r s : K}
    (hr : Transcendental k r) [Algebra.IsAlgebraic k⟮r⟯ K] (onF : val₂ F r s = 0)
    (d : Derivation k K K) (dr : d r = 1) (bend : d (d s) ≠ 0) {g : K} (hg : g ≠ 0)
    (hm : (family F (d s) (s-d s*r) g).Monic) (hd : (family F (d s) (s-d s*r) g).natDegree = 4) :
    ∃ S : MixedSection (family F (d s) (s-d s*r) g), Transcendental k (res S.U) ∧ Transcendental k (res S.V) := by
  let m := d s; let n := s-m*r; let P := family F m n g
  obtain ⟨h,tr⟩ := generic_tangent F proj hr onF d dr bend
  obtain ⟨S⟩ := mixed_section P hm hd r (by rw [residue_family]; exact h.scale hg) (by
    rw [family_jet,show m*r+n=s by dsimp [n]; ring]; exact mul_ne_zero hg (proj.separableAt _ _ hr onF))
  have he := congrArg (Polynomial.map res) S.factorization
  change (family F m n g).map res = _ at he
  rw [residue_family] at he
  refine ⟨S,tr _ ?_,tr _ ?_⟩
  · have eq := congrArg (Polynomial.eval (res S.U)) he; simpa [hg] using eq
  · have eq := congrArg (Polynomial.eval (res S.V)) he; simpa [hg] using eq
end
end Audit104.CarrierLift
