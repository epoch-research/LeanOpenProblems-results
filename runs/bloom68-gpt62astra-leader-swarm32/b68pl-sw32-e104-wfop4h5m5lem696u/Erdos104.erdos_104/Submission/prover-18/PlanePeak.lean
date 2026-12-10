import Submission.PlaneBezout

/-! # Polynomial sign cells have algebraic critical-point representatives

The extrema lie on a compact box. A wall product acts as a barrier: every
maximizer that beats a nonzero interior witness belongs to the same strict
sign cell, so no active inequality needs to be differentiated.
-/

open Filter Set MvPolynomial
open scoped Topology
namespace Erdos104.PlanePeak

abbrev Pt := Fin 2 → ℝ
abbrev Poly := PlaneBezout.Poly ℝ
noncomputable abbrev ev (p : Poly) (x : Pt) := eval x p

/-- Basis-coordinate expression for the differential of bivariate evaluation. -/
noncomputable def grad (p : Poly) (x : Pt) : Pt →L[ℝ] ℝ :=
  ∑ i, ev (pderiv i p) x • ContinuousLinearMap.proj i

lemma grad_apply (p : Poly) (x h : Pt) : grad p x h = ∑ i, ev (pderiv i p) x * h i := by
  simp [grad,smul_eq_mul]

lemma grad_e (p : Poly) (x : Pt) (i : Fin 2) : grad p x (Pi.single i 1) = ev (pderiv i p) x := by
  rw [grad_apply]; simp [Pi.single_apply]

lemma strict_deriv (p : Poly) (x : Pt) : HasStrictFDerivAt (ev p) (grad p x) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change HasStrictFDerivAt (fun y => eval y (C c)) _ x
    simpa [grad] using hasStrictFDerivAt_const c x (𝕜:=ℝ)
  | add p q hp hq =>
    convert! hp.add hq using 1
    · ext y; exact map_add _ _ _
    · ext h
      simp [grad_apply,ev,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℝ) j).hasStrictFDerivAt (x:=x)
    have hd := hp.mul hj
    convert! hd using 1
    · ext y; simp [ev]
    · ext h
      simp [grad_apply,ev,pderiv_X,add_mul,Finset.sum_add_distrib,Pi.single_apply,
        mul_assoc,add_comm]
      fin_cases j <;> simp <;> ring

/-- The ambient-gradient equation. -/
lemma gradient_zero {p : Poly} {x : Pt} (h : IsLocalExtrOn (ev p) univ x) :
    ∀ j, ev (pderiv j p) x = 0 := by
  have hz := (isLocalExtrOn_univ_iff.mp h).fderiv_eq_zero
  rw [(strict_deriv p x).hasFDerivAt.fderiv] at hz
  intro j; rw [←grad_e p x j,hz]; rfl

/-- The tangent-Jacobian equation, including all singular points of the constraint. -/
lemma cross_zero {p f : Poly} {x : Pt} (hx : ev f x=0)
    (h : IsLocalExtrOn (ev p) {z | ev f z=0} x) :
    ev (pderiv 0 p * pderiv 1 f - pderiv 1 p * pderiv 0 f) x = 0 := by
  rw [←hx] at h
  obtain ⟨a,b,hab,hl⟩ := h.exists_multipliers_of_hasStrictFDerivAt_1d (strict_deriv f x) (strict_deriv p x)
  have rel (j : Fin 2) : a * ev (pderiv j f) x + b * ev (pderiv j p) x = 0 := by
    simpa [grad_e,smul_eq_mul] using DFunLike.congr_fun hl (Pi.single j 1)
  have r := rel 0
  have s := rel 1
  simp only [ev,map_sub,map_mul]
  change ev (pderiv 0 p) x * ev (pderiv 1 f) x - ev (pderiv 1 p) x * ev (pderiv 0 f) x = 0
  rcases eq_or_ne b 0 with rfl|hb
  · have ha : a ≠ 0 := fun h => hab (by simp [h])
    simp [ha] at r s; simp [r,s]
  · apply (mul_left_cancel₀ hb); rw [mul_zero]
    linear_combination (ev (pderiv 1 f) x)*r - (ev (pderiv 0 f) x)*s

/-- A degree-two barrier for the compact disk. -/
noncomputable def disk (R : ℝ) : Poly := C (R^2) - X 0^2 - X 1^2

lemma disk_eval (R : ℝ) (z : Pt) : ev (disk R) z = R^2-z 0^2-z 1^2 := by simp [disk,ev]

lemma disk_compact {R : ℝ} (h : 0 ≤ R) : IsCompact {z : Pt | 0 ≤ ev (disk R) z} := by
  apply (isCompact_Icc (a := fun _ : Fin 2 => -R) (b := fun _ => R)).of_isClosed_subset
    (isClosed_le continuous_const (disk R).continuous_eval)
  intro z hz
  change 0 ≤ ev (disk R) z at hz; rw [disk_eval] at hz
  constructor <;> intro i <;> fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)]

variable {J : Type*} [Fintype J]

noncomputable def barrier (R : ℝ) (q : J → Poly) : Poly := disk R * ∏ j, q j

/-- One peak in every realized strict cell on a closed carrier `S`. At the peak
all test signs still agree with the witness. `L` is an arbitrary multiplier
that is nonzero at the witness, not necessarily positive on the full chart. -/
theorem exists_peak (q : J → Poly) (S : Set Pt) (hS : IsClosed S) (R : ℝ) (hR : 0 ≤ R)
    (x : Pt) (hx : x ∈ S) (hd : 0 < ev (disk R) x) (hn : ∀ j, ev (q j) x ≠ 0)
    (L : Poly) (hL : ev L x ≠ 0) :
    ∃ y ∈ S, ev (barrier R q) y ≠ 0 ∧ (∀ j, 0 < ev (q j) y * ev (q j) x) ∧
      IsLocalExtrOn (ev (barrier R q * L)) S y := by
  classical
  let K := {z : Pt | 0 ≤ ev (disk R) z}
  let F := {z : Pt | ∀ j, 0 ≤ ev (q j) z * ev (q j) x}
  have hF : IsClosed F := by
    unfold F; rw [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const ((q j).continuous_eval.mul_const _)
  have hx' : x ∈ K ∩ S ∩ F := ⟨⟨hd.le,hx⟩,fun j => mul_self_nonneg _⟩
  have hc : IsCompact (K ∩ S ∩ F) := ((disk_compact hR).inter_right hS).inter_right hF
  let G := barrier R q * L
  obtain ⟨y,hy,hm⟩ := hc.exists_isMaxOn ⟨_,hx'⟩ ((G.continuous_eval.abs).continuousOn)
  have hnG : ev G x ≠ 0 := by
    change eval x ((disk R * ∏ j, q j)*L) ≠ 0
    rw [map_mul,map_mul,map_prod]; exact mul_ne_zero (mul_ne_zero hd.ne' (Finset.prod_ne_zero_iff.mpr fun j _ => hn j)) hL
  have hgy : ev G y ≠ 0 := abs_pos.mp ((abs_pos.mpr hnG).trans_le (hm hx'))
  have hb : ev (barrier R q) y ≠ 0 := by
    change eval y (barrier R q*L) ≠ 0 at hgy; rw [map_mul] at hgy; exact left_ne_zero_of_mul hgy
  have hbb : eval y (disk R) * ∏ j, eval y (q j) ≠ 0 := by simpa [ev,barrier] using hb
  have hd' : 0 < ev (disk R) y := lt_of_le_of_ne hy.1.1 (Ne.symm (left_ne_zero_of_mul hbb))
  have hw : ∀ j, ev (q j) y ≠ 0 := fun j => (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbb)) j (Finset.mem_univ j)
  have ht (j) : 0 < ev (q j) y * ev (q j) x := lt_of_le_of_ne (hy.2 j) (Ne.symm (mul_ne_zero (hw j) (hn j)))
  refine ⟨y,hy.1.2,hb,ht,?_⟩
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ K ∧ z ∈ F := by
    have he : ∀ᶠ z in 𝓝 y, ∀ j, 0 < ev (q j) z * ev (q j) x := Filter.eventually_all.mpr fun j =>
      continuousAt_const.eventually_lt (((q j).continuous_eval.mul_const (ev (q j) x)).continuousAt) (ht j)
    filter_upwards [he,continuousAt_const.eventually_lt (disk R).continuous_eval.continuousAt hd'] with z he hd'
    exact ⟨hd'.le,fun j => (he j).le⟩
  have hloc : ∀ᶠ z in 𝓝[S] y, |ev G z| ≤ |ev G y| := by
    filter_upwards [self_mem_nhdsWithin,hnear.filter_mono nhdsWithin_le_nhds] with z hz h
    exact hm ⟨⟨h.1,hz⟩,h.2⟩
  rcases le_total 0 (ev G y) with h|h
  · right; exact hloc.mono fun z hz => (le_abs_self _).trans ((abs_of_nonneg h) ▸ hz)
  · left; exact hloc.mono fun z hz => by
      rw [abs_of_nonpos h] at hz
      linarith [neg_abs_le (ev G z)]

noncomputable def shifted (e : ℝ) (q : J → Poly) (t : Bool × J) : Poly :=
  if t.1 then q t.2-C e else q t.2+C e

lemma shifted_off (x ε : ℝ) (he : 0 < ε) (h : x≠0 → ε < |x|) :
    x-ε ≠ 0 ∧ x+ε ≠ 0 ∧ ((0<x-ε) ↔ 0<x) ∧ ((x+ε<0) ↔ x<0) := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · have := h hx.ne; rw [abs_of_neg hx] at this
    grind
  · simp [he.le,he.ne']
  · have := h hx.ne'; rw [abs_of_pos hx] at this
    grind

lemma same_sign {a b w : ℝ} (h : 0<w*a) (h' : 0<w*b) : SignType.sign a = SignType.sign b := by
  rcases mul_pos_iff.mp h with ⟨hw,ha⟩|⟨hw,ha⟩
  · rw [sign_pos ha,sign_pos ((mul_pos_iff_of_pos_left hw).mp h')]
  · rw [sign_neg ha,sign_neg (neg_of_mul_pos_right h' hw.le)]

lemma small_gap {I : Type*} [Fintype I] (s : I → ℝ) : ∃ ε : ℝ, 0<ε ∧ ∀ i, s i ≠ 0 → ε < |s i| := by
  classical
  let A : Finset ℝ := insert 1 (Finset.univ.image fun i => if s i=0 then 1 else |s i|)
  have hA : A.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hmin : 0 < A.min' hA := by
    have h : A.min' hA ∈ A := A.min'_mem _
    rcases Finset.mem_insert.mp h with h|h
    · simp [h]
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    rw [← hi]; split_ifs with hs <;> simp [*]
  refine ⟨_,half_pos hmin,fun i hi => (half_lt_self hmin).trans_le (A.min'_le _ ?_)⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_,Finset.mem_univ i,if_neg hi⟩)

lemma barrier_degree (R ε : ℝ) (q : J → Poly) :
    (barrier R (shifted ε q)).totalDegree ≤ 2 + 2 * ∑ j, (q j).totalDegree := by
  refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ ((totalDegree_finsetProd ..).trans ?_))
  · simp only [disk,sub_eq_add_neg]
    apply (totalDegree_add ..).trans; apply max_le _ _
    · apply (totalDegree_add ..).trans; simp only [totalDegree_C,MvPolynomial.totalDegree_neg,totalDegree_X_pow,Nat.zero_max,le_refl]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,shifted,Bool.false_eq_true,↓reduceIte]
    have hp (j : J) : ((q j)-C ε).totalDegree ≤ (q j).totalDegree := by
      simpa [sub_eq_add_neg] using totalDegree_add (q j) (-(C ε : Poly))
    have hm (j : J) : ((q j)+C ε).totalDegree ≤ (q j).totalDegree := by
      simpa using totalDegree_add (q j) (C ε)
    have := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hp i)
    have := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hm i)
    omega

noncomputable def tilt (u v : ℝ) : Poly := 1+C u*X 0+C v*X 1

lemma tilt_small (R : ℝ) (hR : 0<R) : ∃ η>0, ∀ u v : ℝ, 0<u → u<η → 0<v → v<η →
    ∀ z : Pt, 0 ≤ ev (disk R) z → ev (tilt u v) z ≠ 0 := by
  refine ⟨(4*R)⁻¹,by positivity,?_⟩
  intro u v hu hu' hv hv' z hd
  rw [disk_eval] at hd
  have h0 : -R ≤ z 0 := by nlinarith [sq_nonneg (z 1)]
  have h1 : -R ≤ z 1 := by nlinarith [sq_nonneg (z 0)]
  have hz : ((4*R)⁻¹) * R = (1:ℝ)/4 := by field_simp
  dsimp [tilt,ev]; simp only [map_add,map_one,map_mul,eval_C,eval_X]
  nlinarith [mul_lt_mul_of_pos_right hu' hR,mul_lt_mul_of_pos_right hv' hR,
    mul_nonneg hu.le (show 0≤R+z 0 by linarith),mul_nonneg hv.le (show 0≤R+z 1 by linarith)]

/-- For an arbitrary finite bank (zeros allowed), all distinct ternary sign
vectors have distinct representatives at nonzero local extrema on the supplied
closed set. The single wall product has controlled total degree. -/
theorem peaks {I : Type*} [Fintype I] [Nonempty I] (q : J → Poly) (S : Set Pt) (hS : IsClosed S)
    (x : I → Pt) (hx : ∀ i, x i ∈ S)
    (hdist : Function.Injective (fun i j => SignType.sign (ev (q j) (x i)))) :
    ∃ P : Poly, P ≠ 0 ∧ P.totalDegree ≤ 2+2*∑ j,(q j).totalDegree ∧
      (∀ i, ev P (x i) ≠ 0) ∧ ∃ η>0, ∀ u v : ℝ, 0<u → u<η → 0<v → v<η →
      ∃ y : I → Pt, Function.Injective y ∧ ∀ i, y i ∈ S ∧ ev P (y i) ≠ 0 ∧
        IsLocalExtrOn (ev (P*tilt u v)) S (y i) := by
  classical
  obtain ⟨M,hM⟩ := (Set.finite_range fun i => (x i 0)^2+(x i 1)^2).bddAbove
  let R := max 1 (M+1)
  have hR : 0 < R := (zero_lt_one : (0:ℝ)<1).trans_le (le_max_left ..)
  have hd (i) : 0 < ev (disk R) (x i) := by
    rw [disk_eval]; have := hM (Set.mem_range_self i)
    have h' : M+1≤R := le_max_right ..
    have h'' : 1≤R := le_max_left ..
    nlinarith
  obtain ⟨ε,he,hgap⟩ := small_gap (fun ij : I×J => ev (q ij.2) (x ij.1))
  have H i j := shifted_off (ev (q j) (x i)) ε he (hgap (i,j))
  let Q := shifted ε q
  have heval (j) : Q (true,j) = q j-C ε := rfl
  have heval' (j) : Q (false,j) = q j+C ε := rfl
  have hq i (j : Bool×J) : ev (Q j) (x i) ≠ 0 := by
    obtain ⟨t,j⟩ := j; cases t <;> simp only [heval,heval',ev,map_add,map_sub,eval_C]
    · exact (H i j).2.1
    · exact (H i j).1
  have hP i : ev (barrier R Q) (x i) ≠ 0 := by
    change eval _ (disk R * ∏ j, Q j) ≠ 0
    rw [map_mul,map_prod]; exact mul_ne_zero (hd i).ne' (Finset.prod_ne_zero_iff.mpr fun j _ => hq i j)
  obtain ⟨η,hη,hpos⟩ := tilt_small R hR
  refine ⟨barrier R Q,fun hh => hP (Classical.arbitrary I) (by simp [hh,ev]),barrier_degree R ε q,
    hP,η,hη,?_⟩
  intro u v hu hu' hv hv'
  choose y hy hPy hsign hpeak using fun i => exists_peak Q S hS R hR.le (x i) (hx i) (hd i) (hq i)
    (tilt u v) (hpos u v hu hu' hv hv' (x i) (hd i).le)
  refine ⟨y,?_,fun i => ⟨hy i,hPy i,hpeak i⟩⟩
  intro i i' heq
  apply hdist; ext j
  have hsame (t : Bool) : SignType.sign (ev (Q (t,j)) (x i)) = SignType.sign (ev (Q (t,j)) (x i')) :=
    same_sign (heq ▸ hsign i (t,j)) (hsign i' (t,j))
  have hm := hsame true; have hp := hsame false
  simp only [heval,ev,map_sub,eval_C] at hm
  simp only [heval',ev,map_add,eval_C] at hp
  change SignType.sign (ev (q j) (x i)) = SignType.sign (ev (q j) (x i'))
  have pos : 0<ev (q j) (x i) ↔ 0<ev (q j) (x i') := (H i j).2.2.1.symm.trans
    ((sign_eq_one_iff.symm.trans (hm ▸ Iff.rfl)).trans (sign_eq_one_iff.trans (H i' j).2.2.1))
  have neg : ev (q j) (x i)<0 ↔ ev (q j) (x i')<0 := (H i j).2.2.2.symm.trans
    ((sign_eq_neg_one_iff.symm.trans (hp ▸ Iff.rfl)).trans (sign_eq_neg_one_iff.trans (H i' j).2.2.2))
  rcases lt_trichotomy (ev (q j) (x i)) 0 with h|h|h
  · rw [sign_neg h,sign_neg (neg.mp h)]
  · have h' : ev (q j) (x i') = 0 := by grind
    rw [h,h']
  · rw [sign_pos h,sign_pos (pos.mp h)]

/-- Algebraic input to the full-plane bound (generic gradient cut). -/
def PlaneTilt : Prop := ∀ (p : Poly), p ≠ 0 → ∀ η : ℝ, 0<η →
  ∃ u v : ℝ, 0<u ∧ u<η ∧ 0<v ∧ v<η ∧ ∃ a b : Poly,
    a≠0 ∧ b≠0 ∧ IsRelPrime a b ∧ a.totalDegree≤p.totalDegree ∧ b.totalDegree≤p.totalDegree ∧
    ∀ z : Pt, ev p z ≠ 0 → (∀ j, ev (pderiv j (p*tilt u v)) z = 0) → ev a z = 0 ∧ ev b z = 0

/-- Algebraic input to the one-curve bound. -/
def CurveTilt : Prop := ∀ (p f : Poly), Irreducible f → ¬f∣p → ∀ η : ℝ, 0<η →
  ∃ u v : ℝ, 0<u ∧ u<η ∧ 0<v ∧ v<η ∧ ∃ g : Poly,
    ¬ f ∣ g ∧ g.totalDegree≤p.totalDegree+f.totalDegree ∧
    ∀ z : Pt, ev f z = 0 → ev p z ≠ 0 →
      ev (pderiv 0 (p*tilt u v)*pderiv 1 f - pderiv 1 (p*tilt u v)*pderiv 0 f) z = 0 → ev g z = 0

/-- All ternary sign vectors on the plane. -/
theorem plane_of_tilt (T : PlaneTilt) {I : Type*} [Fintype I] (x : I → Pt) (q : J → Poly)
    (hi : Function.Injective (fun i j => SignType.sign (ev (q j) (x i)))) :
    Fintype.card I ≤ (2+2*∑ j,(q j).totalDegree)^2 := by
  classical
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr =>
    obtain ⟨P,hP,hD,_,η,hη,hw⟩ := peaks q univ isClosed_univ x (fun _ => trivial) hi
    obtain ⟨u,v,hu,hu',hv,hv',a,b,ha,hb,hr,hda,hdb,ht⟩ := T P hP η hη
    obtain ⟨y,hy,h⟩ := hw u v hu hu' hv hv'
    have hc i := ht (y i) (h i).2.1 (gradient_zero (h i).2.2)
    exact (PlaneBezout.card_le_product y hy _ _ ha hb hr (fun i => (hc i).1) (fun i => (hc i).2)).trans
      (by rw [pow_two]; exact Nat.mul_le_mul (hda.trans hD) (hdb.trans hD))

/-- All ternary sign vectors on an irreducible algebraic curve. -/
theorem curve_of_tilt (T : CurveTilt) {I : Type*} [Fintype I] (x : I → Pt) (q : J → Poly)
    (f : Poly) (hf : Irreducible f) (hz : ∀i, ev f (x i) = 0)
    (hi : Function.Injective (fun i j => SignType.sign (ev (q j) (x i)))) :
    Fintype.card I ≤ f.totalDegree * (2+2*∑ j,(q j).totalDegree + f.totalDegree) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr =>
    obtain ⟨P,_,hD,hPx,η,hη,hw⟩ := peaks q {z | ev f z = 0} (isClosed_eq f.continuous_eval continuous_const)
      x hz hi
    have hn : ¬ f ∣ P := by
      rintro ⟨w,rfl⟩; obtain ⟨i⟩ := ‹Nonempty I›
      exact hPx i (by rw [ev,map_mul,show eval (x i) f = 0 from hz i,zero_mul])
    obtain ⟨u,v,hu,hu',hv,hv',g,hg,hdeg,ht⟩ := T P f hf hn η hη
    obtain ⟨y,hy,h⟩ := hw u v hu hu' hv hv'
    have h1 i : ev f (y i) = 0 := (h i).1
    have h2 i := ht (y i) (h1 i) (h i).2.1 (cross_zero (h1 i) (h i).2.2)
    exact (PlaneBezout.card_le_product y hy f g hf.ne_zero (fun h => hg (h ▸ dvd_zero _))
      (hf.isRelPrime_iff_not_dvd.mpr hg) h1 h2).trans (Nat.mul_le_mul_left _ (hdeg.trans (Nat.add_le_add_right hD _)))

/-- Finite roster of actually realized sign vectors on a carrier. -/
noncomputable def roster (S : Set Pt) (q : J → Poly) : Finset (J → SignType) := by
  classical
  exact Finset.univ.filter (fun v => ∃ z∈S, (fun j => SignType.sign (ev (q j) z)) = v)

lemma mem_roster {S : Set Pt} {q : J → Poly} {v : J → SignType} :
    v ∈ roster S q ↔ ∃ z∈S, (fun j => SignType.sign (ev (q j) z)) = v := by
  classical
  simp [roster]

lemma roster_basis (S : Set Pt) (q : J → Poly) :
    ∃ z : roster S q → Pt, (∀ i, z i ∈ S) ∧
      Function.Injective (fun i j => SignType.sign (ev (q j) (z i))) := by
  choose z hz he using fun i : roster S q => mem_roster.mp i.property
  exact ⟨z,hz,fun i j hij => Subtype.ext ((he i).symm.trans (hij.trans (he j)))⟩

lemma plane_roster_of_tilt (T : PlaneTilt) (q : J → Poly) (S : Set Pt) :
    (roster S q).card ≤ (2+2*∑ j,(q j).totalDegree)^2 := by
  obtain ⟨z,_,hi⟩ := roster_basis S q
  simpa using plane_of_tilt T z q hi

lemma curve_roster_of_tilt (T : CurveTilt) (q : J → Poly) (S : Set Pt) (f : Poly)
    (hf : Irreducible f) (hS : ∀ z∈S, ev f z = 0) :
    (roster S q).card ≤ f.totalDegree * (2+2*∑ j,(q j).totalDegree+f.totalDegree) := by
  obtain ⟨z,hz,hi⟩ := roster_basis S q
  simpa using curve_of_tilt T z q f hf (fun i => hS _ (hz i)) hi

end Erdos104.PlanePeak
