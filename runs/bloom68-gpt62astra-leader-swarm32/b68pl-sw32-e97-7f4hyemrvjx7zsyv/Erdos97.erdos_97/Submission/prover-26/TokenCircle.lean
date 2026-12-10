import Mathlib

/-! Radial chart for curves of fixed distance from a complex base multiplier. -/

open Filter Topology Set
noncomputable section
namespace TokenCircle

/-- Real dot product of the rotated radial unit vector with the inverse base. -/
def A (η s t : ℝ) : ℝ := (1 - η) * Real.cos t + η * s * Real.sin t

def Ap (η s t : ℝ) : ℝ := -(1 - η) * Real.sin t + η * s * Real.cos t

def q0 (η : ℝ) : ℝ := 2 * η - 1

def q2 (η s c : ℝ) : ℝ := -η * (1 + s^2) * c

def q (η s c e : ℝ) : ℝ := q0 η + q2 η s c * e^2

def root (x q : ℝ) : ℝ := Real.sqrt (x^2 + q)

def scale (x q : ℝ) : ℝ := x + root x q

def L (η s q t : ℝ) : ℝ := Real.log (scale (A η s t) q)

def curv (η : ℝ) : ℝ := 1 - 1 / η

private lemma root_pos (x : ℝ) {q : ℝ} (hq : 0 < q) : 0 < root x q := by
  unfold root; positivity

private lemma root_sq (x : ℝ) {q : ℝ} (hq : 0 < q) : (root x q)^2 = x^2 + q := by
  unfold root; apply Real.sq_sqrt; positivity

private lemma scale_pos (x : ℝ) {q : ℝ} (hq : 0 < q) : 0 < scale x q := by
  have h₁ := root_pos x hq
  have h₂ := root_sq x hq
  unfold scale; by_contra! hn; nlinarith [sq_nonneg (x + root x q), mul_nonpos_of_nonpos_of_nonneg hn h₁.le]

private lemma A_zero (η s : ℝ) : A η s 0 = 1 - η := by simp [A]

private lemma Ap_zero (η s : ℝ) : Ap η s 0 = η*s := by simp [Ap]

private lemma root_zero (η s : ℝ) (hη : 1 < η) : root (A η s 0) (q0 η) = η := by
  rw [root,A_zero,q0,show (1-η)^2 + (2*η-1)=η^2 by ring,Real.sqrt_sq (by linarith)]

private lemma scale_zero (η s : ℝ) (hη : 1 < η) : scale (A η s 0) (q0 η) = 1 := by
  rw [scale, root_zero η s hη, A_zero]; ring

private lemma D_A (η s x : ℝ) : HasDerivAt (A η s) (Ap η s x) x := by
  convert ((Real.hasDerivAt_cos x).const_mul (1-η)).add ((Real.hasDerivAt_sin x).const_mul (η*s)) using 1 <;> first | rfl | (unfold Ap; ring)

private lemma D_Ap (η s x : ℝ) : HasDerivAt (Ap η s) (-A η s x) x := by
  convert ((Real.hasDerivAt_sin x).const_mul (-(1-η))).add ((Real.hasDerivAt_cos x).const_mul (η*s)) using 1 <;> first | rfl | (unfold A; ring)

private lemma D_root (η s q x : ℝ) (hq : 0 < q) :
    HasDerivAt (fun t => root (A η s t) q) (A η s x * Ap η s x / root (A η s x) q) x := by
  have hne : A η s x ^ 2 + q ≠ 0 := ne_of_gt (by positivity)
  have hr := ((D_A η s x).pow 2 |>.add_const q).sqrt hne
  convert hr using 1 <;> first | rfl | (dsimp [root]; ring)

private lemma D_L (η s q x : ℝ) (hq : 0 < q) :
    HasDerivAt (L η s q) (Ap η s x / root (A η s x) q) x := by
  have hnon := (scale_pos (A η s x) hq).ne'
  have hnon' := (root_pos (A η s x) hq).ne'
  have hd := ((D_A η s x).add (D_root η s q x hq)).log hnon
  convert hd using 1
  all_goals try rfl
  all_goals change _ = (Ap η s x + A η s x * Ap η s x / root (A η s x) q) / (A η s x + root (A η s x) q)
  all_goals unfold scale at hnon; field_simp; ring

private lemma smooth_L (η s q : ℝ) (hq : 0 < q) : ContDiff ℝ 2 (L η s q) := by
  have hA : ContDiff ℝ 2 (A η s) := by unfold A; fun_prop
  exact (hA.add (((hA.pow 2).add contDiff_const).sqrt (fun _ => ne_of_gt (by positivity)))).log (fun t => (scale_pos (A η s t) hq).ne')

private lemma DD_L (η s : ℝ) (hη : 1 < η) :
    deriv (deriv (L η s (q0 η))) 0 = (1+s^2) * curv η := by
  have hq : 0 < q0 η := by dsimp [q0]; linarith
  have hη' : η ≠ 0 := ne_of_gt (by linarith)
  have hd : deriv (L η s (q0 η)) = fun x => Ap η s x / root (A η s x) (q0 η) :=
    funext fun x => (D_L η s _ x hq).deriv
  rw [hd]
  change deriv (Ap η s / fun t=> root (A η s t) (q0 η)) 0 = _
  rw [((D_Ap η s 0).div (D_root η s _ 0 hq) (root_pos _ hq).ne').deriv]
  rw [root_zero η s hη, A_zero, Ap_zero]
  unfold curv; field_simp; ring

private lemma angleJet (η s : ℝ) (hη : 1 < η) :
  Tendsto (fun t => (L η s (q0 η) t - s*t - ((1+s^2)*curv η/2)*t^2) / t^2)
    (𝓝 0) (𝓝 0) := by
  let f := L η s (q0 η)
  have hq : 0 < q0 η := by dsimp [q0]; linarith
  have hη' : η ≠ 0 := ne_of_gt (by linarith)
  have h0 : f 0 = 0 := by unfold f L; rw [scale_zero η s hη,Real.log_one]
  have h1 : deriv f 0 = s := by
    rw [(D_L η s _ 0 hq).deriv, Ap_zero, root_zero η s hη]; field_simp
  have h2 := DD_L η s hη
  have ht := Real.taylor_tendsto (x₀ := (0:ℝ)) (n := 2) convex_univ (mem_univ 0) (smooth_L η s _ hq).contDiffOn
  rw [nhdsWithin_univ] at ht
  convert ht using 2 with t
  rw [show taylorWithinEval f 2 univ 0 t = (s*t + ((1+s^2)*curv η/2)*t^2) by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    change deriv (deriv f) 0 = _ at h2
    simp only [iteratedDerivWithin_univ,iteratedDeriv_succ,iteratedDeriv_zero,h0,h1,h2,smul_eq_mul]
    norm_num [h1,h2]; ring]
  ring

/-- Exact second-order coefficient of the log radius. -/
def H (η s c e d : ℝ) : ℝ :=
  2/(1+s^2) * ((L η s (q η s c e) (e*d) - s*(e*d))/e^2)

def remAngle (η s t : ℝ) : ℝ :=
 (L η s (q0 η) t - s*t - ((1+s^2)*curv η/2)*t^2) / t^2

def shift (η s c e t : ℝ) : ℝ :=
  q2 η s c / ((root (A η s t) (q η s c e) + root (A η s t) (q0 η)) *
      scale (A η s t) (q0 η))

private lemma hbase (η s : ℝ) (hη : 1 < η) (t : ℝ) :
    L η s (q0 η) t = s*t + (1+s^2)*curv η/2*t^2 + t^2 * remAngle η s t := by
  by_cases ht : t=0
  · simp [ht,L,scale_zero η s hη]
  · unfold remAngle; field_simp; ring

private lemma hshift (η s c e : ℝ) (hη : 1 < η) (he : 0 < q η s c e) (t : ℝ) :
    L η s (q η s c e) t - L η s (q0 η) t =
      e^2 * shift η s c e t * dslope Real.log 1 (1 + e^2 * shift η s c e t) := by
  have hq : 0 < q0 η := by dsimp [q0]; linarith
  let x := A η s t
  have hsum : 0 < root x (q η s c e) + root x (q0 η) := add_pos (root_pos _ he) (root_pos _ hq)
  have hdot : (root x (q η s c e) - root x (q0 η)) * (root x (q η s c e) + root x (q0 η)) = q2 η s c * e^2 := by
    rw [sub_mul, mul_add, mul_add, ← sq, ← sq (root x (q0 η)), root_sq x he, root_sq x hq]
    dsimp [q]; ring
  have hscale := scale_pos x hq
  have hratio : scale x (q η s c e) = scale x (q0 η) * (1+e^2 * shift η s c e t) := by
    unfold shift
    change _ = scale x (q0 η) * (1+ e^2 * (q2 η s c / ((root x (q η s c e)+ root x (q0 η))*scale x (q0 η))))
    field_simp [hsum.ne',hscale.ne']
    unfold scale; linear_combination hdot
  have hpos : 0 < 1+e^2 * shift η s c e t := pos_of_mul_pos_right (hratio ▸ scale_pos x he) hscale.le
  unfold L
  change Real.log (scale x _) - Real.log (scale x _) = _
  rw [hratio,Real.log_mul hscale.ne' hpos.ne', add_sub_cancel_left]
  have heq := sub_smul_dslope Real.log 1 (1 + e^2*shift η s c e t)
  simpa only [add_sub_cancel_left, smul_eq_mul,Real.log_one,sub_zero] using heq.symm

private lemma H_cont (η s c e : ℝ) (he : 0 < q η s c e) : Continuous (H η s c e) := by
  unfold H L
  have hr : Continuous fun d => scale (A η s (e*d)) (q η s c e) := by
    unfold scale root A; fun_prop
  fun_prop (disch := first | exact fun d => (scale_pos _ he).ne' | exact (scale_pos _ he).ne')

private lemma H_expand (η s c e d : ℝ) (hη : 1 < η) (he : 0 < q η s c e) (he' : e ≠ 0) :
 H η s c e d = curv η * d^2 + 2/(1+s^2) * (d^2 * remAngle η s (e*d) +
      shift η s c e (e*d) * dslope Real.log 1 (1 + e^2 * shift η s c e (e*d))) := by
  unfold H
  have h1 := hbase η s hη (e*d)
  have h2 := hshift η s c e hη he (e*d)
  rw [show L η s (q η s c e) (e*d) = L η s (q0 η) (e*d) +
      e^2 * shift η s c e (e*d) * dslope Real.log 1 (1 + e^2 * shift η s c e (e*d)) by linarith, h1]
  have hv : (1+s^2) ≠ 0 := by positivity
  field_simp; ring

private lemma shift_contAt (η s c : ℝ) (hη : 1 < η) :
    ContinuousAt (fun u : ℝ × ℝ => shift η s c u.1 u.2) (0,0) := by
  have hq : q η s c 0 = q0 η := by simp [q]
  have hn : (root (A η s 0) (q η s c 0) + root (A η s 0) (q0 η)) * scale (A η s 0) (q0 η) ≠ 0 := by
    rw [hq, root_zero η s hη, scale_zero η s hη]; positivity
  unfold shift
  have hden : ContinuousAt (fun u:ℝ×ℝ => (root (A η s u.2) (q η s c u.1) + root (A η s u.2) (q0 η)) * scale (A η s u.2) (q0 η)) (0,0) := by
    unfold scale root A q q0 q2; fun_prop
  exact continuousAt_const.div hden hn

private lemma qevent {α : Type*} {l : Filter α} {f : α → ℝ} (η s c : ℝ) (hη : 1<η)
    (hf : Tendsto f l (𝓝 0)) : ∀ᶠ z in l, 0 < q η s c (f z) := by
  have h : Tendsto (fun z => q η s c (f z)) l (𝓝 (q η s c 0)) := by
    have hcont : Continuous (q η s c) := by unfold q; fun_prop
    exact hcont.continuousAt.tendsto.comp hf
  apply h.eventually_const_lt; dsimp [q,q0]; linarith

/-- The coefficient is stable along *arbitrary converging* angular velocities, not only along rays. -/
theorem H_tendsto {α : Type*} {l : Filter α} {f d : α → ℝ} {d₀ : ℝ}
    (η s c : ℝ) (hη : 1 < η) (hf : Tendsto f l (𝓝 0)) (he : ∀ᶠ z in l, f z ≠ 0)
    (hd : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun z => H η s c (f z) (d z)) l (𝓝 (curv η * d₀^2 - c)) := by
  have ht : Tendsto (fun z => f z * d z) l (𝓝 0) := by simpa using hf.mul hd
  have hA : Tendsto (fun z => remAngle η s (f z * d z)) l (𝓝 0) := (angleJet η s hη).comp ht
  let V := fun z => shift η s c (f z) (f z*d z)
  let w := q2 η s c / (2*η)
  have hV : Tendsto V l (𝓝 w) := by
    have h := (shift_contAt η s c hη).tendsto.comp (hf.prodMk_nhds ht)
    have hq : q η s c 0 = q0 η := by simp [q]
    have hw : shift η s c 0 0 = w := by unfold shift w; rw [hq,root_zero η s hη,scale_zero η s hη]; ring
    rwa [hw] at h
  have hw' : Tendsto (fun z => 1+ f z^2 * V z) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add ((hf.pow 2).mul hV)
  have hlog : Tendsto (fun z => dslope Real.log 1 (1+f z^2* V z)) l (𝓝 1) := by
    have hl := (continuousAt_dslope_same.mpr (Real.differentiableAt_log (x:=1) one_ne_zero)).tendsto.comp hw'
    simpa [dslope_same,Real.deriv_log,Function.comp_def] using hl
  have hmain := ((tendsto_const_nhds (x := curv η)).mul (hd.pow 2)).add
    ((tendsto_const_nhds (x := 2/(1+s^2))).mul (((hd.pow 2).mul hA).add (hV.mul hlog)))
  have hw : curv η*d₀^2 + 2/(1+s^2)*(d₀^2*0 + w*1) = curv η*d₀^2 - c := by
    unfold w q2
    have hv : (1+s^2)≠0 := by positivity
    have hη' : η ≠ 0 := ne_of_gt (by linarith)
    field_simp; ring
  rw [hw] at hmain
  refine hmain.congr' ?_
  filter_upwards [qevent η s c hη hf, he] with z hz he'
  exact (H_expand η s c _ _ hη hz he').symm

private lemma choose_zero {α : Type*} {l : Filter α} (F : α → ℝ → ℝ)
    (hc : ∀ᶠ a in l, Continuous (F a))
    (hroot : ∀ δ>0, ∀ᶠ a in l, ∃ x : ℝ, F a x = 0 ∧ |x| < δ) :
    ∃ x : α → ℝ, Tendsto x l (𝓝 0) ∧ ∀ᶠ a in l, F a (x a) = 0 := by
  classical
  let P := fun a (x:ℝ) => F a x = 0 ∧ ∀ y, F a y = 0 → |x| ≤ |y|
  let x := fun a => if h:∃ y,P a y then h.choose else 0
  have hp : ∀ᶠ a in l, P a (x a) := by
    filter_upwards [hc,hroot 1 one_pos] with a hcont ⟨y,hy,_⟩
    have hclosed : IsClosed {y : ℝ | F a y = 0} := isClosed_eq hcont continuous_const
    obtain ⟨z,hz,hd⟩ := hclosed.exists_infDist_eq_dist ⟨y,hy⟩ 0
    have hex : ∃ z,P a z := by
      refine ⟨z, hz, fun t ht => ?_⟩
      have hi := Metric.infDist_le_dist_of_mem (s:={y : ℝ | F a y = 0}) (x:=(0:ℝ)) ht
      rw [hd] at hi; simpa [Real.dist_eq] using hi
    simpa only [x,dif_pos hex] using hex.choose_spec
  refine ⟨x,Metric.tendsto_nhds.mpr (fun δ hδ => ?_), hp.mono (fun a h => h.1)⟩
  filter_upwards [hroot δ hδ,hp] with a ⟨y,hy,hyδ⟩ h
  simpa [Real.dist_eq] using (h.2 y hy).trans_lt hyδ

private lemma closeAngles {ι : Type*} [Fintype ι] (s : ℝ) (η c d v : ι → ℝ)
    (hη : ∀ i, 1 < η i)
    (hc : (∑ i, (curv (η i)*d i^2 - c i)) = 0)
    (hsimple : 0 < ∑ i, curv (η i)*d i*v i) :
    ∃ u : ℝ → ℝ, Tendsto u (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ e in 𝓝[>] 0, (∑ i, H (η i) s (c i) e (d i + v i * u e)) = 0 := by
  classical
  let F := fun e t => ∑ i, H (η i) s (c i) e (d i + v i*t)
  let B := 2 * ∑ i, curv (η i)*d i*v i
  let C := ∑ i, curv (η i)*v i^2
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by
    apply Finset.sum_nonneg; intro i hi
    have hηp : 0 < η i := by linarith [hη i]
    have : 0 ≤ curv (η i) := sub_nonneg.mpr <| (div_le_iff₀ hηp).mpr (by linarith [hη i])
    positivity
  have he : Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, e ≠ 0 := Filter.mem_of_superset (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)) (fun _ he => ne_of_gt he)
  have hq : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, 0 < q (η i) s (c i) e :=
    Filter.eventually_all.mpr (fun i => qevent _ _ _ (hη i) he)
  have hlim (t:ℝ) : Tendsto (fun e => F e t) (𝓝[>] 0) (𝓝 (B*t + C*t^2)) := by
    have hx : (∑ i, (curv (η i)*(d i+v i*t)^2 - c i)) = B*t+C*t^2 := by
      calc
        _ = ∑ i, (((curv (η i)*d i^2-c i)+(curv (η i)*d i*v i)*(2*t))+(curv (η i)*v i^2)*t^2) := by
          apply Finset.sum_congr rfl; intros; ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc, zero_add,← Finset.sum_mul,← Finset.sum_mul]; unfold B C; ring
    rw [← hx]
    exact tendsto_finsetSum _ (fun i _ => H_tendsto _ s _ (hη i) he hp tendsto_const_nhds)
  apply choose_zero F
  · filter_upwards [hq] with e hqe
    apply continuous_finsetSum; intro i hi
    exact (H_cont _ s _ _ (hqe i)).comp (by fun_prop)
  · intro δ hδ
    let ρ := min (δ/2) (B/(2*(C+1)))
    have hρ : 0 < ρ := by unfold ρ; positivity
    have hρδ : ρ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs : ρ ≤ B/(2*(C+1)) := min_le_right _ _
    have hh : ρ*(2*(C+1)) ≤ B := (le_div_iff₀ (by positivity)).mp hs
    have hn : B*(-ρ)+C*(-ρ)^2 < 0 := by
      have : C*ρ < B := by nlinarith [mul_nonneg hC hρ.le]
      nlinarith [mul_lt_mul_of_pos_right this hρ]
    have hpos : 0 < B*ρ+C*ρ^2 := by positivity
    filter_upwards [hq,(hlim (-ρ)).eventually_lt_const hn,(hlim ρ).eventually_const_lt hpos] with e hqe hneg hpos
    have hcont : Continuous (F e) := by
      apply continuous_finsetSum; intro i hi
      exact (H_cont _ s _ _ (hqe i)).comp (by fun_prop)
    obtain ⟨x,hx,hFx⟩ := intermediate_value_Icc (show -ρ ≤ ρ by linarith) hcont.continuousOn (show (0:ℝ)∈Icc (F e (-ρ)) (F e ρ) from ⟨hneg.le,hpos.le⟩)
    exact ⟨x,hFx,lt_of_le_of_lt (abs_le.mpr hx) hρδ⟩

/-- Complex exponent for a scaled tangential and transverse displacement. -/
def expo (s e d h : ℝ) : ℂ :=
  (e:ℂ)*((s:ℂ)+Complex.I)*(d:ℂ) + (((1+s^2)*e^2*h/2:ℝ):ℂ)

/-- Perturbed distance; independent of the token and angular velocity. -/
def radius (g : ℂ) (η s c e : ℝ) : ℝ :=
  ‖g‖ * Real.sqrt (q η s c e + Complex.normSq g⁻¹)

private lemma radial_eq {g : ℂ} {η s c e d : ℝ} (hg : g ≠ 0)
    (hphase : g⁻¹ = ((1-η:ℝ):ℂ) + ((η*s:ℝ):ℂ)*Complex.I)
    (hq : 0 < q η s c e) (he : e ≠ 0) :
    ‖g * Complex.exp (expo s e d (H η s c e d)) - 1‖ = radius g η s c e := by
  let Z := expo s e d (H η s c e d)
  have hzre : Z.re = L η s (q η s c e) (e*d) := by
    simp only [Z,expo,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    unfold H; have hsq : (1+s^2)≠0 := by positivity
    field_simp; ring
  have hzim : Z.im = e*d := by
    simp only [Z,expo,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im]; ring
  change ‖g * Complex.exp Z - 1‖ = _
  rw [show g * Complex.exp Z - 1 = g*(Complex.exp Z - g⁻¹) by rw [mul_sub,mul_inv_cancel₀ hg], norm_mul, radius]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg (Complex.exp Z - g⁻¹)), Complex.sq_norm]
  congr 1
  rw [Complex.normSq_sub]
  have hscale := scale_pos (A η s (e*d)) hq
  have hexpr : Real.exp Z.re = scale (A η s (e*d)) (q η s c e) := by
    rw [hzre,L,Real.exp_log hscale]
  have hsq : Complex.normSq (Complex.exp Z) = (scale (A η s (e*d)) (q η s c e))^2 := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_exp,hexpr]
  rw [hsq]
  have hprod : (Complex.exp Z * (starRingEnd ℂ) g⁻¹).re = scale (A η s (e*d)) (q η s c e) * A η s (e*d) := by
    rw [hphase]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.exp_re,Complex.exp_im,hzim,hexpr]
    unfold A; ring
  rw [hprod]
  unfold scale
  linear_combination root_sq (A η s (e*d)) hq

/-- Per-token exact closure. The same base and energy offsets for different tokens give
exactly the same six radius functions. -/
theorem realize {ι : Type*} [Fintype ι] (g : ι → ℂ) (s : ℝ) (η c d v : ι → ℝ)
    (hη : ∀ i, 1 < η i) (hg : ∀ i, g i ≠ 0)
    (hphase : ∀ i, (g i)⁻¹ = ((1-η i:ℝ):ℂ) + ((η i*s:ℝ):ℂ)*Complex.I)
    (hG : ∏ i, g i = 1) (hd : ∑ i, d i = 0) (hv : ∑ i, v i = 0)
    (hc : (∑ i, (curv (η i)*d i^2 - c i)) = 0)
    (hsimple : 0 < ∑ i, curv (η i)*d i*v i) :
    ∃ d' h' : ℝ → ι → ℝ,
      (∀ i, Tendsto (fun e=>d' e i) (𝓝[>] 0) (𝓝 (d i))) ∧
      (∀ i, Tendsto (fun e=>h' e i) (𝓝[>] 0) (𝓝 (curv (η i)*d i^2 - c i))) ∧
      ∀ᶠ e in 𝓝[>] 0,
        (∏ i, (g i * Complex.exp (expo s e (d' e i) (h' e i)))) = 1 ∧
        ∀ i, 0 < radius (g i) (η i) s (c i) e ∧
          ‖g i * Complex.exp (expo s e (d' e i) (h' e i)) - 1‖ = radius (g i) (η i) s (c i) e := by
  obtain ⟨u, hu, huz⟩ := closeAngles s η c d v hη hc hsimple
  let d' := fun e i => d i + v i * u e
  let h' := fun e i => H (η i) s (c i) e (d' e i)
  have he : Tendsto (fun e:ℝ=>e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, e ≠ 0 :=
    Filter.mem_of_superset (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)) (fun _ he => ne_of_gt he)
  have hq : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, 0 < q (η i) s (c i) e :=
    Filter.eventually_all.mpr (fun i => qevent _ _ _ (hη i) he)
  have hd' (i : ι) : Tendsto (fun e=>d' e i) (𝓝[>] 0) (𝓝 (d i)) := by
    simpa [d'] using (tendsto_const_nhds (x:=d i)).add ((tendsto_const_nhds (x:=v i)).mul hu)
  refine ⟨d',h',hd',fun i => H_tendsto _ s _ (hη i) he hp (hd' i),?_⟩
  filter_upwards [huz,hq,hp] with e heq hq he0
  have hsum : ∑ i, d' e i = 0 := by simp only [d',Finset.sum_add_distrib,← Finset.sum_mul,hd,hv]; ring
  have hsum' : ∑ i, h' e i = 0 := heq
  constructor
  · rw [Finset.prod_mul_distrib,hG,one_mul,← Complex.exp_sum]
    suffices (∑ i, expo s e (d' e i) (h' e i)) = 0 by rw [this,Complex.exp_zero]
    unfold expo
    push_cast
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,← Complex.ofReal_sum,hsum]
    simp only [div_eq_mul_inv, ← Finset.sum_mul,← Finset.mul_sum,← Complex.ofReal_sum,hsum', Complex.ofReal_zero,mul_zero,zero_mul,add_zero]
  · intro i
    refine ⟨?_,radial_eq (hg i) (hphase i) (hq i) he0⟩
    unfold radius
    apply mul_pos (norm_pos_iff.mpr (hg i)) (Real.sqrt_pos_of_pos _)
    exact add_pos_of_pos_of_nonneg (hq i) (Complex.normSq_nonneg _)

end TokenCircle
