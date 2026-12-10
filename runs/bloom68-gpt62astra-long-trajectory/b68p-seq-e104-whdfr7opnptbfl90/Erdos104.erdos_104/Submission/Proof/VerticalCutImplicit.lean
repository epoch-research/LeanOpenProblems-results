import Submission.Proof.VerticalCutArcs
import Submission.Proof.VerticalCutComponents

/-! Regular Cartesian charts in either orientation. The implicit section is
locally unique and differentiable; constrained extrema give a polynomial
tangential equation even when the real curve is not compact. -/
namespace Research104.VerticalCut.Arc
noncomputable section
open MvPolynomial Set Filter
open scoped Classical Topology
abbrev Axes := Equiv.Perm (Fin 2)
def pos (e : Axes) (z : Plane) : XY := ![z.1,z.2] ∘ e.symm
def val (e : Axes) (q : PP) (z : Plane) := eval (pos e z) q

theorem pos_inj (e : Axes) : Function.Injective (pos e) := by
  intro u v eq; exact Prod.ext (by simpa [pos] using congrFun eq (e 0)) (by simpa [pos] using congrFun eq (e 1))
private theorem either (e : Axes) (i : Fin 2) : i=e 0 ∨ i=e 1 := by
  obtain ⟨j,rfl⟩ := e.surjective i; fin_cases j <;> simp

theorem smooth (e : Axes) (q : PP) : ContDiff ℝ 1 (val e q) := by
  change ContDiff ℝ 1 (fun z ↦ eval (pos e z) q)
  induction q using MvPolynomial.induction_on with
  | C r => simpa using (contDiff_const : ContDiff ℝ 1 (fun _ : Plane ↦ r))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    rcases either e i with rfl|rfl
    · simpa [pos] using hp.mul contDiff_fst
    · simpa [pos] using hp.mul contDiff_snd

theorem along (e : Axes) (q : PP) {x y : ℝ → ℝ} {t a b : ℝ} (dx : HasDerivAt x a t) (dy : HasDerivAt y b t) :
    HasDerivAt (fun s ↦ val e q (x s,y s)) (val e (pderiv (e 0) q) (x t,y t)*a+val e (pderiv (e 1) q) (x t,y t)*b) t := by
  induction q using MvPolynomial.induction_on with
  | C r => simpa [val,pderiv_C] using hasDerivAt_const t r
  | add p q hp hq => convert! hp.fun_add hq using 1 <;> simp [val]; ring
  | mul_X p i hp =>
    have ne : e 0 ≠ e 1 := e.injective.ne (by decide)
    rcases either e i with rfl|rfl
    · convert! hp.fun_mul dx using 1 <;> simp [val,pos,ne]; ring
    · convert! hp.fun_mul dy using 1 <;> simp [val,pos,ne.symm]; ring

def locus (e : Axes) (q b : PP) : Set Plane := {z | val e q z=0 ∧ val e (pderiv (e 1) q) z≠0 ∧ val e b z≠0}

theorem implicit_sheet (e : Axes) (q b : PP) (p : Plane) (hp : p∈locus e q b) :
    ∃ g : Sheet (locus e q b), p∈g.trace ∧ DifferentiableAt ℝ g.v p.1 ∧ ∀ᶠ z in 𝓝 p, z∈locus e q b → z∈g.trace := by
  let f := val e q; let A := val e (pderiv (e 1) q) p
  have cf := (smooth e q).contDiffAt (x := p)
  have d := cf.differentiableAt (by decide : (1 : WithTop ℕ∞)≠0)
  have y := along e q (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
  have z := d.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have eq : fderiv ℝ f p (0,1)=A := z.unique (by simpa [f,A,Function.comp_def] using y)
  let L := fderiv ℝ f p ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have act (w : ℝ) : L w=w*A := by simpa [L,eq] using L.map_smul w 1
  have inv : L.IsInvertible := by
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ A hp.2.1).toContinuousLinearEquiv,?_⟩
    apply ContinuousLinearMap.ext; intro w; change A*w=L w; rw [act,mul_comm]
  let g := cf.implicitFunction (by decide) inv
  have at0 : g p.1=p.2 := cf.implicitFunction_apply_self ..
  have cg := cf.contDiffAt_implicitFunction (by decide) inv
  have near : ∀ᶠ t in 𝓝 p.1, ContinuousAt g t := (cg.eventually (by decide)).mono fun _ h ↦ h.continuousAt
  have lim : Tendsto (fun t ↦ (t,g t)) (𝓝 p.1) (𝓝 p) := (Prod.ext rfl at0 : (p.1,g p.1)=p) ▸ (continuousAt_id.prodMk cg.continuousAt).tendsto
  have nq := lim.eventually ((smooth e (pderiv (e 1) q)).continuous.continuousAt.eventually_ne hp.2.1)
  have nb := lim.eventually ((smooth e b).continuous.continuousAt.eventually_ne hp.2.2)
  have nr : ∀ᶠ t in 𝓝 p.1, val e q (t,g t)=0 := (cf.eventually_apply_implicitFunction (by decide) inv).mono fun _ h ↦ h.trans hp.1
  obtain ⟨a,c,hp',all⟩ := (near.and (nr.and (nq.and nb))).exists_Ioo_subset
  let v : Sheet (locus e q b) := ⟨Ioo a c,isOpen_Ioo,inferInstance,g,fun t ht ↦ (all ht).1.continuousWithinAt,fun _ ht ↦ (all ht).2⟩
  refine ⟨v,⟨hp',at0⟩,cg.differentiableAt (by decide),?_⟩
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually (isOpen_Ioo.mem_nhds hp'),cf.eventually_apply_eq_iff_implicitFunction (by decide) inv] with u hu eq
  exact fun h ↦ ⟨hu,eq.mp (h.1.trans hp.1.symm)⟩

theorem local_locus (e : Axes) (q b : PP) : Local (locus e q b) := by
  intro p hp; obtain ⟨g,hit,_,one⟩ := implicit_sheet e q b p hp; exact ⟨g,hit,one⟩

def tangent (e : Axes) (q h : PP) := pderiv (e 1) q*pderiv (e 0) h - pderiv (e 0) q*pderiv (e 1) h
/-- A maximum along a regular arc. Only that arc has to be in the comparison set. -/
theorem max_tangent (e : Axes) (q b h : PP) (p : Plane) (hp : p∈locus e q b)
    (bound : ∀ᶠ u in 𝓝 p, Together (S := locus e q b) p u → val e h u≤val e h p) : val e (tangent e q h) p=0 := by
  obtain ⟨g,hit,dg,_⟩ := implicit_sheet e q b p hp
  let path (t : ℝ) : Plane := (t,g.v t); have h0 : path p.1=p := Prod.ext rfl hit.2
  have hc : Tendsto path (𝓝 p.1) (𝓝 p) := h0 ▸ (continuousAt_id.prodMk dg.continuousAt).tendsto
  have visit : ∀ᶠ t in 𝓝 p.1, Together (S := locus e q b) p (path t) := Filter.Eventually.mono (p := fun t ↦ t∈g.dom) (g.op.mem_nhds hit.1) fun t ht ↦ ⟨g,hit,ht,rfl⟩
  have maxH : IsLocalMax (fun t ↦ val e h (path t)) p.1 := by
    filter_upwards [hc.eventually bound,visit] with t ht hv; simpa [h0] using ht hv
  have root : (fun t ↦ val e q (path t)) =ᶠ[𝓝 p.1] (fun _ ↦ 0) := Filter.Eventually.mono (p := fun t ↦ t∈g.dom) (g.op.mem_nhds hit.1) fun t ht ↦ (g.sub t ht).1
  have der (f : PP) : HasDerivAt (fun t ↦ val e f (path t)) (val e (pderiv (e 0) f) p+val e (pderiv (e 1) f) p*deriv g.v p.1) p.1 := by
    simpa only [path,h0,mul_one] using along e f (hasDerivAt_id' p.1) dg.hasDerivAt
  have one := (der q).unique ((hasDerivAt_const p.1 (0:ℝ)).congr_of_eventuallyEq root)
  have two := (der h).deriv.symm.trans maxH.deriv_eq_zero
  simp only [val,tangent,map_sub,map_mul]; dsimp only [val] at one two
  linear_combination eval (pos e p) (pderiv (e 1) q)*two-eval (pos e p) (pderiv (e 1) h)*one
end
end Research104.VerticalCut.Arc
