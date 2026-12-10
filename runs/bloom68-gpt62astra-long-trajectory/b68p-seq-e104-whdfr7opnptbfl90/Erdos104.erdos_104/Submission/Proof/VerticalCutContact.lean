import Submission.Proof.VerticalCutGraph

/-! Fiber partials vanish at a meeting of two distinct contained graphs,
including a tangent meeting. Divide the secant by the true order of its
complex zero and approach in two directions. No transversality assumption. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MvPolynomial Filter Set
open scoped Classical Topology

def Contains (p : P4) (f : G) := ∀ x, f.den.eval x≠0 → eval (point x (f.val x)) p=0
def graphPt (f : G) (x : ℂ) := point x (f.val x)
private theorem val_cont (f : G) {x : ℂ} (n : f.den.eval x≠0) : ContinuousAt f.val x := f.num.continuous.continuousAt.div f.den.continuous.continuousAt n
private theorem pt_cont (f : G) {x : ℂ} (n : f.den.eval x≠0) : ContinuousAt (graphPt f) x := by
  apply continuousAt_pi.mpr; intro j; fin_cases j
  · exact Complex.continuous_re.continuousAt
  · exact Complex.continuous_im.continuousAt
  · exact Complex.continuous_re.continuousAt.comp (val_cont f n)
  · exact Complex.continuous_im.continuousAt.comp (val_cont f n)

private theorem secants (p : P4) (f g : G) (x : ℂ) (hit : f.Hit g x) : ∃ a b : ℂ → ℝ,
    ContinuousAt a x ∧ ContinuousAt b x ∧ a x=eval (graphPt f x) (pderiv 2 p) ∧ b x=eval (graphPt f x) (pderiv 3 p) ∧
    ∀ z, eval (graphPt f z) p - eval (graphPt g z) p = a z*(f.val z-g.val z).re+b z*(f.val z-g.val z).im := by
  have same : graphPt f x=graphPt g x := congrArg (point x) hit.2.2
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,0,continuousAt_const,continuousAt_const,by simp,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ac,bc,ha,hb,h⟩ := hp; obtain ⟨c,d,cc,dc,hc,hd,k⟩ := hq
    refine ⟨a+c,b+d,ac.add cc,bc.add dc,by simp [ha,hc],by simp [hb,hd],?_⟩
    intro z; simp only [map_add,Pi.add_apply]; linarith only [h z,k z] -- linear in the two products after expansion
  | mul_X p j hp =>
    obtain ⟨a,b,ac,bc,ha,hb,h⟩ := hp
    let u (z : ℂ) := graphPt f z j; let v (z : ℂ) := eval (graphPt g z) p
    let A : ℝ := if j=2 then 1 else 0; let B : ℝ := if j=3 then 1 else 0
    have uc : ContinuousAt u x := (continuous_apply j).continuousAt.comp (pt_cont f hit.1)
    have vc : ContinuousAt v x := p.continuous_eval.continuousAt.comp (pt_cont g hit.2.1)
    have diff (z : ℂ) : u z-graphPt g z j=A*(f.val z-g.val z).re+B*(f.val z-g.val z).im := by
      fin_cases j <;> simp [u,A,B,graphPt,point]
    refine ⟨fun z ↦ a z*u z+v z*A,fun z ↦ b z*u z+v z*B,(ac.mul uc).add (vc.mul continuousAt_const),
      (bc.mul uc).add (vc.mul continuousAt_const),?_,?_,?_⟩
    · change a x*u x+v x*A=_; rw [ha]; simp only [pderiv_mul,map_add,map_mul,eval_X,pderiv_X]; dsimp [u,v,A]; rw [←same]; split_ifs <;> simp_all
    · change b x*u x+v x*B=_; rw [hb]; simp only [pderiv_mul,map_add,map_mul,eval_X,pderiv_X]; dsimp [u,v,B]; rw [←same]; split_ifs <;> simp_all
    · intro z; simp only [map_mul,eval_X]; dsimp only [u,v] at *; linear_combination (graphPt f z j)*(h z)+(eval (graphPt g z) p)*(diff z)

/-- A limiting horizontal secant may be of ANY multiplicity. Its normalized
leading factor can point in every complex direction. -/
theorem contact (p : P4) {f g : G} {x : ℂ} (dif : f.Distinct g) (hit : f.Hit g x) (cf : Contains p f) (cg : Contains p g) :
    eval (graphPt f x) (pderiv 2 p)=0 ∧ eval (graphPt f x) (pderiv 3 p)=0 := by
  obtain ⟨a,b,ac,bc,ha,hb,sec⟩ := secants p f g x hit
  let P := f.num*g.den-g.num*f.den; have nz : P≠0 := sub_ne_zero.mpr dif
  have root : P.IsRoot x := by simpa [P,Polynomial.IsRoot,sub_eq_zero] using (div_eq_div_iff hit.1 hit.2.1).mp hit.2.2
  let m := P.rootMultiplicity x
  have mp : 0 < m := (Polynomial.rootMultiplicity_pos nz).mpr root
  obtain ⟨Q,eq,non⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz x
  let h (z : ℂ) := Q.eval z / (f.den.eval z*g.den.eval z)
  have hc : ContinuousAt h x := Q.continuous.continuousAt.div (f.den.continuous.continuousAt.mul g.den.continuous.continuousAt) (mul_ne_zero hit.1 hit.2.1)
  have hx : h x≠0 := div_ne_zero (fun e ↦ non (Polynomial.dvd_iff_isRoot.mpr e)) (mul_ne_zero hit.1 hit.2.1)
  have reject (w : ℂ) : a x*w.re+b x*w.im=0 := by
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (w / h x) mp
    let z (t : ℝ) : ℂ := x+(t:ℂ)*v
    have z0 : z 0=x := by simp [z]
    have cz : Continuous z := by dsimp [z]; fun_prop
    have hz : Tendsto z (𝓝 0) (𝓝 x) := z0 ▸ cz.continuousAt (x := 0)
    let B (t : ℝ) := v^m*h (z t)
    have B0 : B 0=w := by simp [B,z0,hv,hx]
    have Bc : ContinuousAt B 0 := continuousAt_const.mul (hc.comp_of_eq cz.continuousAt z0)
    let test (t : ℝ) := a (z t)*(B t).re+b (z t)*(B t).im
    have cont : ContinuousAt test 0 := ((ac.comp_of_eq cz.continuousAt z0).mul (Complex.continuous_re.continuousAt.comp Bc)).add ((bc.comp_of_eq cz.continuousAt z0).mul (Complex.continuous_im.continuousAt.comp Bc))
    have af := hz.eventually (f.den.continuous.continuousAt.eventually_ne hit.1)
    have ag := hz.eventually (g.den.continuous.continuousAt.eventually_ne hit.2.1)
    have almost : test =ᶠ[𝓝[>] (0:ℝ)] (fun _ ↦ 0) := by
      filter_upwards [af.filter_mono nhdsWithin_le_nhds,ag.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t nf ng ht
      have pol := congrArg (Polynomial.eval (z t)) eq
      simp only [P,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] at pol
      have delta : f.val (z t)-g.val (z t)=(t^m:ℝ) * B t := by
        rw [Complex.ofReal_pow]; dsimp [FiberSweep.Graph.val,B,h]; rw [←mul_assoc,←mul_pow,show (t:ℂ)*v=z t-x by simp [z]]
        field_simp [nf,ng]; simpa only [m,P,mul_comm (g.num.eval _) (f.den.eval _)] using pol
      have eqn := sec (z t); change eval (point _ _) p - eval (point _ _) p = _ at eqn
      rw [cf _ nf,cg _ ng,delta,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at eqn
      change test t=0; dsimp [test]; apply (mul_left_cancel₀ (a := t^m) (pow_ne_zero _ (ne_of_gt (show t>0 from ht)))); rw [mul_zero]
      linear_combination -eqn
    have at0 : test 0=0 := tendsto_nhds_unique_of_eventuallyEq (cont.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds almost
    simpa [test,z0,B0] using at0
  exact ⟨ha ▸ (by simpa using reject 1),hb ▸ (by simpa using reject Complex.I)⟩

end
end Research104.VerticalCut
