import Submission.RotFix

/-! Polar realization of a finite graph by interleaved strictly exposed circular packets. -/
namespace Erdos97.RotFix
open Real Set Filter EuclideanGeometry
open scoped Topology
private noncomputable def rad (t w : ℝ) : ℝ := 1+t^2*w/4
private noncomputable def sgn' (k : Bool) : ℝ := if k then -1 else 1
private noncomputable def polar (r t : ℝ) : ℝ² := !₂[r*cos t, r*sin t]
private noncomputable def lin (p : ℝ²) : ℝ² →ₗ[ℝ] ℝ :=
  p 0 • EuclideanSpace.projₗ 0 + p 1 • EuclideanSpace.projₗ 1
private theorem proj_eval (r t R T : ℝ) : lin (polar r t) (polar R T) = r*R*cos (T-t) := by
  simp [lin,polar,PiLp.projₗ,cos_sub]; ring
private theorem dist_eval (r t R T : ℝ) : dist (polar r t) (polar R T)^2 = r^2+R^2-2*(r*R*cos (T-t)) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,sq_abs,sq_abs,
    Real.sq_sqrt (by positivity)]
  simp only [polar, Matrix.cons_val_zero, Matrix.cons_val_one, cos_sub]
  linear_combination r^2 * (sin_sq_add_cos_sq t) + R^2* (sin_sq_add_cos_sq T)
private lemma cos_sinc (t : ℝ) : cos t=1-2*((t/2)*sinc (t/2))^2 := by
  have hs (x:ℝ) : x*sinc x=sin x := by
    by_cases hx:x=0
    · simp [hx]
    · rw [sinc_of_ne_zero hx]; field_simp
  rw [hs,show cos t = 2*cos (t/2)^2-1 by rw [← cos_two_mul]; congr 1; ring]
  linarith [sin_sq_add_cos_sq (t/2)]

private theorem radPos (u v d : ℝ) (h : v-u < 2*d^2) :
    ∀ᶠ z : ℝ×ℝ in 𝓝 (0,0), 0<z.1 → rad z.1 v * cos (z.1*(d+z.2)) < rad z.1 u := by
  let g (z:ℝ×ℝ) := u-v+2*rad z.1 v*(d+z.2)^2 * sinc (z.1*(d+z.2)/2)^2
  have hg : Continuous g := by unfold g rad; fun_prop
  have h0 : 0 < g (0,0) := by simp [g,rad]; linarith
  filter_upwards [continuousAt_const.eventually_lt hg.continuousAt h0] with z hz
  intro ht
  have eq : 4*(rad z.1 u - rad z.1 v*cos (z.1*(d+z.2)))=z.1^2*g z := by
    rw [cos_sinc]; unfold rad g rad; ring
  have := mul_pos (sq_pos_of_pos ht) hz; linarith

private theorem corrected (a b d K : ℝ) (hd:d≠0) (hs:a+b=d^2) (hK:0<K) :
   ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ δ:ℝ, |δ|<K*ε ∧
     (rad ε a)^2+(rad ε b)^2+2*(rad ε a)*(rad ε b)*cos (ε*d+δ)=4 := by
   rcases lt_or_gt_of_ne hd with h|h
   · have H := nearby a b (-d) K (by linarith) (by simpa using hs) hK
     filter_upwards [H] with ε ⟨δ,hδ,H⟩
     refine ⟨-δ,by simpa using hδ,?_⟩
     rw [show ε*d + -δ = -(ε*(-d)+δ) by ring,cos_neg]; exact H
   · exact nearby a b d K h hs hK

private theorem supportN {I : Type*} [Finite I] (neg : I → Bool) (x w:I→ℝ)
    (hspa : ∀ i j, i≠j → neg i=neg j → w j - w i < 2*(x i-x j)^2) :
    ∀ᶠ z:ℝ×ℝ in 𝓝 (0,0), ∀ i j, i≠j → 0<z.1 →
    sgn' (neg i)*sgn' (neg j)*rad z.1 (w j)*cos (z.1*(x j-x i+z.2)) < rad z.1 (w i) := by
  apply Filter.eventually_all.mpr; intro i; apply Filter.eventually_all.mpr; intro j
  by_cases he : i=j
  · exact .of_forall fun _ hn => False.elim (hn he)
  by_cases hs : neg i = neg j
  · have hw : w j-w i < 2*(x j-x i)^2 := by nlinarith only [hspa i j he hs]
    have H := radPos (w i) (w j) _ hw
    have hk : sgn' (neg i)*sgn' (neg j)=1 := by rw [hs]; cases neg j <;> norm_num [sgn']
    filter_upwards [H] with z hz _ ht; simpa only [hk,one_mul] using hz ht
  · let g (z:ℝ×ℝ) := sgn' (neg i)*sgn' (neg j)*rad z.1 (w j)*cos (z.1*(x j-x i+z.2))
    have hg : Continuous g := by unfold g rad; fun_prop
    have hr : Continuous (fun z:ℝ×ℝ => rad z.1 (w i)) := by unfold rad; fun_prop
    have h0 : g (0,0) < rad 0 (w i) := by
      dsimp [g,rad]; cases hi : neg i <;> cases hj : neg j <;> simp_all [sgn']
    filter_upwards [hg.continuousAt.eventually_lt (hr.continuousAt (x:=(0,0))) h0] with z hz _ _
    exact hz

/-- Realize the oriented edges, with a single bit of angular correction per edge. -/
theorem realize {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (a b : E → I) (neg : I→Bool) (x w : I→ℝ)
    (hspa : ∀i j, i≠j → neg i=neg j → w j-w i < 2*(x i-x j)^2)
    (hdiff : ∀e, neg (a e) ≠ neg (b e))
    (hedge : ∀e, w (a e)+w (b e) = (x (b e)-x (a e))^2)
    (hpos : ∀e, x (a e) ≠ x (b e)) :
    ∃ P : I → Finset E → ℝ²,
      ConvexIndep (Set.range fun u : I × Finset E => P u.1 u.2) ∧
      (∀ {i j : I} {B C : Finset E}, P i B = P j C → i=j) ∧
      (∀ e B, e ∉ B → dist (P (a e) B) (P (b e) (insert e B))=2) := by
  classical
  obtain ⟨M,hM,hM'⟩ := Metric.eventually_nhds_iff.mp (supportN neg x w hspa)
  let K : ℝ := M/(4*(Fintype.card E+1))
  have hK : 0 < K := by dsimp [K]; positivity
  have bound : K*(Fintype.card E+1)=M/4 := by dsimp [K]; field_simp
  have h1 (e:E) := corrected (w (a e)) (w (b e)) (x (b e)-x (a e)) K
    (sub_ne_zero.mpr (hpos e).symm) (hedge e) hK
  have hrad (i:I) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<rad t (w i) := by
    have h : Continuous (rad · (w i)) := by unfold rad; fun_prop
    exact (continuousAt_const.eventually_lt h.continuousAt (by simp [rad] : 0<rad 0 (w i))).filter_mono nhdsWithin_le_nhds
  have hε : ∀ᶠ t in 𝓝[>] (0:ℝ), t<M := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hM)
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨ε,hε1,hr,hεM,hε0⟩ := (((Filter.eventually_all.mpr h1).and
    ((Filter.eventually_all.mpr hrad).and (hε.and h0)))).exists
  choose δ hδ using hε1
  let g (B : Finset E) := ∑ e ∈ B, δ e
  have hg (B:Finset E) : |g B| ≤ Fintype.card E * (K*ε) := calc
    |g B| ≤ ∑ e ∈ B, |δ e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ B, K*ε := Finset.sum_le_sum (fun e _ => (hδ e).1.le)
    _ = B.card*(K*ε) := by simp
    _ ≤ Fintype.card E * (K*ε) := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ B) (by positivity)
  have diff (B C:Finset E) : |(g C-g B)/ε| < M := by
    rw [abs_div,abs_of_pos hε0, div_lt_iff₀ hε0]
    have ha := abs_sub (g C) (g B)
    have hb : (2*Fintype.card E*K)<M := by nlinarith only [bound,hM,hK]
    have hm := mul_lt_mul_of_pos_right hb hε0
    linarith [hg C,hg B,show (2*(Fintype.card E:ℝ)*K)*ε=2*(Fintype.card E * (K*ε)) by ring]
  let T (i:I) (B:Finset E) := ε*x i+g B
  let R (i:I) := sgn' (neg i)*rad ε (w i)
  let P (i:I) (B:Finset E) := polar (R i) (T i B)
  have ray (i j:I) (B C:Finset E) (hij:i≠j) := by
    let z := (g C-g B)/ε
    have hds : dist (ε,z) ((0,0):ℝ×ℝ)<M := by
      rw [Prod.dist_eq,max_lt_iff]; constructor
      · change dist ε 0 < M; simpa only [Real.dist_eq,sub_zero,abs_of_pos hε0] using hεM
      · change dist z 0 < M; simpa only [Real.dist_eq,sub_zero] using diff B C
    exact hM' hds i j hij hε0
  have proj (i j:I) (B C:Finset E) (hij:i≠j) : lin (P i B) (P j C)<lin (P i B) (P i B) := by
    dsimp only [P]; rw [proj_eval,proj_eval,sub_self,cos_zero,mul_one]
    have h := ray i j B C hij
    change sgn' (neg i)*sgn' (neg j)*rad ε (w j)*cos (ε*(x j-x i+(g C-g B)/ε)) < rad ε (w i) at h
    have heq : ε*(x j-x i+(g C-g B)/ε) = T j C-T i B := by dsimp [T]; field_simp; ring
    rw [heq] at h
    have hs : sgn' (neg i)^2=1 := by cases neg i <;> norm_num [sgn']
    have H := mul_lt_mul_of_pos_left h (hr i)
    dsimp only [R]; linear_combination (norm := ring_nf) H - (rad ε (w i))^2*hs
    rfl
  have sep {i j:I} {B C:Finset E} (e : P i B=P j C) : i=j := by
    by_contra ne; have h:=proj i j B C ne; rw [e] at h; exact (lt_irrefl _ h)
  refine ⟨P,?_,fun h=>sep h,?_⟩
  · rintro q ⟨⟨i,B⟩,rfl⟩ hh
    apply lt_irrefl (lin (P i B) (P i B))
    refine convexHull_min ?_ (convex_halfSpace_lt (lin (P i B)).isLinear _) hh
    rintro y ⟨⟨⟨j,C⟩,rfl⟩,hne⟩
    by_cases hij:i=j
    · subst j
      have hd : 0<dist (P i B) (P i C) := dist_pos.mpr (Ne.symm (fun e => hne (Set.mem_singleton_iff.mpr e)))
      have hds := dist_eval (R i) (T i B) (R i) (T i C)
      have ht := sq_pos_of_pos hd
      change lin _ _ < lin _ _; dsimp only [P] at ht ⊢; rw [proj_eval,proj_eval,sub_self,cos_zero]; nlinarith only [hds,ht]
    · exact proj i j B C hij
  · intro e B hn
    have step := (hδ e).2
    have hθ : T (b e) (insert e B)-T (a e) B = ε*(x (b e)-x (a e))+δ e := by
      dsimp [T,g]; rw [Finset.sum_insert hn]; ring
    have d := dist_eval (R (a e)) (T (a e) B) (R (b e)) (T (b e) (insert e B))
    have dd : (R (a e))^2+(R (b e))^2 - 2*(R (a e)*R (b e)*cos (ε*(x (b e)-x (a e))+δ e))=4 := by
      dsimp only [R]; cases ha : neg (a e) <;> cases hb : neg (b e)
      · exact False.elim (hdiff e (ha.trans hb.symm))
      · simp only [sgn',Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]; linarith only [step]
      · simp only [sgn',Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]; linarith only [step]
      · exact False.elim (hdiff e (ha.trans hb.symm))
    rw [hθ,dd] at d; dsimp only [P]; nlinarith only [d,(dist_nonneg : 0≤dist (polar (R (a e)) (T (a e) B)) (polar (R (b e)) (T (b e) (insert e B))))]

end Erdos97.RotFix
