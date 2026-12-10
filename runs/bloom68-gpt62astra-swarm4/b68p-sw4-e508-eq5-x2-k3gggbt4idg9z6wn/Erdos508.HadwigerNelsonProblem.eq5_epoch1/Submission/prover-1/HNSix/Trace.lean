import Submission.HNSix.Fibers
import Submission.HNSix.MomentTrace
import Submission.HNSix.MatchMarks

namespace HNSix.Trace
open Set Filter Metric MeasureTheory MatchGeom MomentTrace HNSix.Fibers
open scoped HNSix.MomentTrace Topology
noncomputable section

/-- The geometric and soft-label versions of a support trace, in a common unit frame `e`. -/
def phase (F : Hue → Set ℂ) (i : Hue) (x : ℂ) (e : Circle) : Set Circle :=
  {u | x + (e : ℂ)*u ∈ F i}

def liftDir (s : ℝ) : Circle := ⟨dir s, mem_sphere_zero_iff_norm.mpr (norm_dir s)⟩

@[simp] lemma liftDir_coe (s : ℝ) : ((liftDir s : Circle) : ℂ) = dir s := rfl
@[fun_prop] lemma continuous_liftDir : Continuous liftDir := continuous_dir.subtype_mk _

lemma closed_phase {F : Hue → Set ℂ} (hF : IsFiveCover F) (i : Hue) (x : ℂ) (e : Circle) :
    IsClosed (phase F i x e) :=
  (MatchGeom.closed_phase hF i).preimage (by fun_prop : Continuous fun u : Circle => x+(e:ℂ)*u)

lemma lift_mem_arc {F : Hue → Set ℂ} {i : Hue} {x : ℂ} {e u : Circle}
    (hi : u ∈ interior (phase F i x e)) {t : ℝ} (ht : dir t = (e:ℂ)*u) :
    t ∈ arc F x i := by
  have htu : e⁻¹ * liftDir t = u := by
    apply Circle.coe_injective
    simp only [Circle.coe_mul, Circle.coe_inv, liftDir_coe, ht, inv_mul_cancel_left₀ (Circle.coe_ne_zero e)]
  have hc : Continuous (fun s : ℝ => e⁻¹ * liftDir s) := by fun_prop
  have hp := hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (htu ▸ hi))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hp] with s hs
  have hm : e⁻¹ * liftDir s ∈ phase F i x e := interior_subset hs
  simpa only [phase, mem_ofPred_eq, Circle.coe_mul,Circle.coe_inv, liftDir_coe,
    mul_inv_cancel_left₀ (Circle.coe_ne_zero e), MatchGeom.trace] using hm

lemma transverse {F : Hue → Set ℂ} (hF : IsFiveCover F) {i : Hue} {x : ℂ} {e u : Circle}
    (hi : u ∈ interior (phase F i x e)) {v : ℂ} (hv : ‖v‖ = 1)
    (htr : det ((e : ℂ)*u) v ≠ 0) : x + (e : ℂ)*u + v ∉ F i := by
  obtain ⟨t,ht⟩ := exists_dir (show ‖(e:ℂ)*u‖=1 by rw [norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul])
  have H := MatchGeom.transverse hF (lift_mem_arc hi ht) hv (ht ▸ htr)
  rwa [ht] at H

lemma skew {u w : Circle} (ne : u ≠ w) (anti : u ≠ -w) : det (u:ℂ) w ≠ 0 := by
  intro h
  have hd := dot_det_sq (u:ℂ) w
  rw [h, Circle.norm_coe, Circle.norm_coe] at hd
  have h0 : dot (u:ℂ) w = 1 ∨ dot (u:ℂ) w = -1 := by
    have h' : (dot (u:ℂ) w - 1) * (dot (u:ℂ) w + 1) = 0 := by linarith only [hd]
    rcases mul_eq_zero.mp h' with h'|h' <;> [left;right] <;> linarith
  have hu' : (u:ℂ).re^2+(u:ℂ).im^2=(1:ℝ) := by simpa only [sq,Complex.normSq_apply] using Circle.normSq_coe u
  have hw' : (w:ℂ).re^2+(w:ℂ).im^2=(1:ℝ) := by simpa only [sq,Complex.normSq_apply] using Circle.normSq_coe w
  rcases h0 with h0|h0
  · apply ne; apply Circle.coe_injective; apply Complex.ext <;>
      nlinarith [hu',hw',show (u:ℂ).re*(w:ℂ).re+(u:ℂ).im*(w:ℂ).im=1 from h0,
        sq_nonneg ((u:ℂ).im-(w:ℂ).im),sq_nonneg ((u:ℂ).re-(w:ℂ).re)]
  · apply anti; apply Circle.coe_injective; apply Complex.ext <;> simp only [Circle.coe_neg,Complex.neg_re,Complex.neg_im] <;>
      nlinarith [hu',hw',show (u:ℂ).re*(w:ℂ).re+(u:ℂ).im*(w:ℂ).im=(-1:ℝ) from h0,
        sq_nonneg ((u:ℂ).im+(w:ℂ).im),sq_nonneg ((u:ℂ).re+(w:ℂ).re)]

lemma det_both_mul (e : Circle) (u v : ℂ) : det ((e:ℂ)*u) ((e:ℂ)*v) = det u v := by
  have h' : (e:ℂ).re ^ 2 + (e:ℂ).im ^ 2 = 1 := by simpa only [sq,Complex.normSq_apply] using Circle.normSq_coe e
  simp only [det,Complex.mul_re,Complex.mul_im]
  linear_combination (u.re*v.im-u.im*v.re)*h'

@[simp] lemma turn_val : (sixthTurn : ℂ) = dir 1 := by
  simp only [sixthTurn, Circle.coe_exp, dir, rate, one_mul]

lemma turn_arg {t : ℝ} {e u : Circle} (hu : dir t = (e:ℂ)*u) :
    dir (t+1) = (e:ℂ)*(sixthTurn*u : Circle) := by
  rw [dir_add,hu,Circle.coe_mul,turn_val]; ring

/-- Relative interior on either end of a unit sixth-turn chord excludes
membership at its other end. -/
lemma turn_excludes {F : Hue → Set ℂ} (hF : IsFiveCover F) {i : Hue} {x : ℂ} (e u : Circle) :
    (u ∈ interior (phase F i x e) → sixthTurn*u ∉ phase F i x e) ∧
    (sixthTurn*u ∈ interior (phase F i x e) → u ∉ phase F i x e) := by
  obtain ⟨t,ht⟩ := exists_dir (show ‖(e:ℂ)*u‖=1 by rw [norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul])
  have hs := turn_arg ht
  obtain ⟨hc,hd⟩ := chord t
  constructor
  · intro hi
    have hh := arc_not_adj hF (lift_mem_arc hi ht)
    intro hm; apply hh
    simpa only [MatchGeom.trace,phase,mem_ofPred_eq,hs] using hm
  · intro hi
    have hn : ‖dir t-dir (t+1)‖=1 := (norm_sub_rev ..).trans hc
    have hd' : det (dir (t+1)) (dir t-dir (t+1)) ≠ 0 := by
      have he : det (dir (t+1)) (dir t-dir (t+1)) = -det (dir t) (dir (t+1)-dir t) := by simp [det];ring
      rwa [he,neg_ne_zero]
    have hh := MatchGeom.transverse hF (lift_mem_arc hi hs) hn hd'
    intro hm; apply hh
    simpa only [phase,mem_ofPred_eq,add_assoc,add_sub_cancel,ht] using hm

def CoveredTwo (F : Hue → Set ℂ) (i j : Hue) (x : ℂ) (e : Circle) :=
  ∀ u, u ∈ phase F i x e ∨ u ∈ phase F j x e

lemma exterior_interior {F : Hue → Set ℂ} (hF : IsFiveCover F) {i j : Hue} {x : ℂ} {e : Circle}
    (h : CoveredTwo F i j x e) {u : Circle} (hn : u ∉ phase F i x e) : u ∈ interior (phase F j x e) :=
  interior_maximal (show (phase F i x e)ᶜ ⊆ phase F j x e from fun p hp => (h p).resolve_left hp)
    (closed_phase hF i x e).isOpen_compl hn

lemma interior_iff_out {F : Hue → Set ℂ} (hF : IsFiveCover F) {i j : Hue} {x : ℂ} {e : Circle}
    (h : CoveredTwo F i j x e) (u : Circle) :
    (u ∈ interior (phase F i x e) ↔ sixthTurn*u ∉ phase F i x e) ∧
    (sixthTurn*u ∈ interior (phase F i x e) ↔ u ∉ phase F i x e) := by
  have H : CoveredTwo F j i x e := fun z => (h z).symm
  have hi := turn_excludes (i:=i) (x:=x) hF e u
  have hj := turn_excludes (i:=j) (x:=x) hF e u
  exact ⟨⟨hi.1,fun hz => exterior_interior hF H (hj.2 (exterior_interior hF h hz))⟩,
    ⟨hi.2,fun hz => exterior_interior hF H (hj.1 (exterior_interior hF h hz))⟩⟩

open scoped Classical in
/-- Weight one on a relative interior, zero in the open exterior, and a
half on the (possibly positive-length) undecided closed boundary. -/
def val (S : Set Circle) (u : Circle) : ℝ := if u∈interior S then 1 else if u∈S then 1/2 else 0

lemma soft {F : Hue → Set ℂ} (hF : IsFiveCover F) {i j : Hue} {x : ℂ} {e : Circle}
    (h : CoveredTwo F i j x e) : SoftLabel (val (phase F i x e)) := by
  classical
  refine ⟨Measurable.ite isOpen_interior.measurableSet measurable_const
    (Measurable.ite (closed_phase hF i x e).measurableSet measurable_const measurable_const),
    .of_forall ?_, .of_forall ?_⟩
  · intro u; unfold val; split_ifs <;> constructor <;> norm_num
  · intro u
    obtain ⟨hu,hv⟩ := interior_iff_out hF h u
    simp only [val,hu,hv]
    have haux : u ∈ phase F i x e ∨ sixthTurn*u ∈ phase F i x e := by
      by_cases h1 : u ∈ phase F i x e
      · exact Or.inl h1
      · exact Or.inr (interior_subset (hv.mpr h1))
    split_ifs <;> norm_num; tauto

lemma plateau {F : Hue → Set ℂ} (hF : IsFiveCover F) {i j : Hue} {x : ℂ} {e : Circle}
    (h : CoveredTwo F i j x e) : (interior (phase F i x e)).Nonempty := by
  classical
  by_contra he
  have h₀ : ∀ u : Circle, u ∈ phase F j x e := by
    intro u
    by_contra hn
    exact he ⟨u,exterior_interior hF (fun z => (h z).symm) hn⟩
  have h₁ : phase F j x e = univ := Set.eq_univ_of_forall h₀
  have h₂ := (turn_excludes (i:=j) (x:=x) hF e (1:Circle)).1
  rw [h₁,interior_univ] at h₂
  exact h₂ (mem_univ _) (mem_univ _)

lemma softOpp {S : Set Circle} (h : SoftLabel (val S)) :
    SoftLabel (fun u : Circle => 1-val S (-u)) := by
  refine ⟨measurable_const.sub (h.measurable.comp (by fun_prop)), .of_forall ?_, ?_⟩
  · intro u; classical unfold val; split_ifs <;> constructor <;> norm_num
  · have hm : MeasurePreserving (fun u : Circle => -u) volume volume := by
      convert! measurePreserving_mul_left (volume : Measure Circle) (-1:Circle) using 1
      ext u; simp
    filter_upwards [hm.quasiMeasurePreserving.ae h.flip] with u hu
    have he : -(sixthTurn*u) = sixthTurn*(-u) := by apply Circle.coe_injective; simp
    rw [he, hu]

lemma cross_val {F : Hue → Set ℂ} (hF : IsFiveCover F) {i : Hue} {x y : ℂ} {e u w t : Circle}
    (hu : u ≠ t) (hum : u ≠ -t) (hw : w ≠ t) (hwm : w ≠ -t)
    (hk : y=x+(e : ℂ)*((u:ℂ)+w+t)) :
    val (phase F i x e) u ≤ 1-val (phase F i y e) (-w) := by
  classical
  have hux : u ∈ interior (phase F i x e) → -w ∉ phase F i y e := by
    intro hi
    have hh := transverse hF hi (show ‖(e:ℂ)*t‖=1 by rw [norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul])
      (show det ((e:ℂ)*u) ((e:ℂ)*t) ≠ 0 by rw [det_both_mul]; exact skew hu hum)
    intro h
    apply hh
    change y+(e:ℂ)*((-w):Circle) ∈ F i at h
    rw [Circle.coe_neg,hk] at h; convert! h using 1; ring
  have hwy : -w ∈ interior (phase F i y e) → u ∉ phase F i x e := by
    intro hi
    have hh := transverse hF hi (show ‖(e:ℂ)*(-t:Circle)‖=1 by rw [norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul])
      (show det ((e:ℂ)*(-w:Circle)) ((e:ℂ)*(-t:Circle)) ≠ 0 by 
        rw [det_both_mul]
        exact skew (fun h => hw <| neg_injective h) (fun h => hwm <| neg_injective h))
    intro h
    apply hh
    change x+(e:ℂ)*u ∈ F i at h
    simp only [Circle.coe_neg,hk]; convert! h using 1; ring
  have su : u ∈ interior (phase F i x e) → u ∈ phase F i x e := fun q => interior_subset q
  have sw : -w ∈ interior (phase F i y e) → -w ∈ phase F i y e := fun q => interior_subset q
  unfold val; split_ifs <;> norm_num <;> tauto

/-- Actual two-circle branch paths produce ALL the off-diagonal inequalities. -/
lemma fiber_cross {F : Hue → Set ℂ} (hF : IsFiveCover F) {a : Hue} {x y : ℂ} {e : Circle}
    {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (hxy : y = x+(e:ℂ)*(d:ℂ)) (u : Circle) (i j : Fin 3) (hij : i≠j) :
    val (phase F a x e) (Fibers.roots d h0 h1 u i) ≤ 1-val (phase F a y e) (- Fibers.roots d h0 h1 u j) := by
  let r := Fibers.roots d h0 h1 u
  have hs : (r 0 : ℂ) + r 1 + r 2 = d := by simpa only [Fin.sum_univ_three, r] using Fibers.sum_roots d h0 h1 u
  obtain ⟨k,hk,hk',hb⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ (r i : ℂ)+ r j + r k = d := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · refine ⟨2, by decide, by decide, ?_⟩
      exact hs
    · refine ⟨1, by decide, by decide, ?_⟩
      change (r 0 : ℂ) + r 2 + r 1 = d
      rw [←hs]; ac_rfl
    · refine ⟨2, by decide, by decide, ?_⟩
      change (r 1 : ℂ) + r 0 + r 2 = d
      rw [←hs]; ac_rfl
    · exact (hij rfl).elim
    · refine ⟨0, by decide, by decide, ?_⟩
      change (r 1 : ℂ) + r 2 + r 0 = d
      rw [←hs]; ac_rfl
    · refine ⟨1, by decide, by decide, ?_⟩
      change (r 2 : ℂ) + r 0 + r 1 = d
      rw [←hs]; ac_rfl
    · refine ⟨0, by decide, by decide, ?_⟩
      change (r 2 : ℂ) + r 1 + r 0 = d
      rw [←hs]; ac_rfl
    · exact (hij rfl).elim
  have hne := Fibers.roots_injective d h0 h1 u
  refine cross_val hF (fun eq => hk (hne eq)) (Fibers.roots_ne_neg d h0 h1 u i k)
      (fun eq => hk' (hne eq)) (Fibers.roots_ne_neg d h0 h1 u j k) ?_
  rw [←hb] at hxy; exact hxy

/-- **Separation of closed two-palettes.** Two distinct centers whose unit circles are
both covered by two named closed supports with a hue in common are at least one unit apart.
The signature gives `Strata.TraceSeparation F` by `fun x y i j k ne _ _ => separated hF ne`.
The proof uses only closed trace sets, not measurable assigned boundary colors. -/
theorem separated {F : Hue → Set ℂ} (hF : IsFiveCover F) {x y : ℂ} {a b c : Hue}
    (hne : x ≠ y)
    (hx : ∀ z : ℂ, dist z x = 1 → z ∈ F a ∨ z ∈ F b)
    (hy : ∀ z : ℂ, dist z y = 1 → z ∈ F a ∨ z ∈ F c) : 1 ≤ dist x y := by
  classical
  by_contra! hdist
  let d : ℝ := ‖y-x‖
  have h0 : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have h1 : d < 1 := by simpa only [d, dist_eq_norm, norm_sub_rev y x] using hdist
  let e : Circle := ⟨(y-x)/(d:ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact div_self h0.ne')⟩
  have hxy : y=x+(e:ℂ)*(d:ℂ) := by
    change y=x+((y-x)/(d:ℂ))*(d:ℂ)
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h0.ne'), add_sub_cancel]
  have hd (z : ℂ) (u : Circle) : dist (z+(e:ℂ)*u) z=1 := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul]
  have Hx : CoveredTwo F a b x e := fun u => hx _ (hd _ u)
  have Hy : CoveredTwo F a c y e := fun u => hy _ (hd _ u)
  have h := abstract_trace h0 h1
    ⟨continuous_roots d h0 h1, continuous_h d h0 h1, roots_zero d h0 h1, h_pos d h0 h1,
      h_lt_half d h0 h1, sum_h d h0 h1⟩
    (continuous_B d h0 h1) (B_coe d h0 h1) (coeff_moment d h0 h1) (soft hF Hx) (softOpp (soft hF Hy))
    (.of_forall (fiber_cross hF h0 h1 hxy))
  exact no_open_plateau h.1 isOpen_interior (plateau hF Hx) (.of_forall fun u hu => by simp [val,hu])

end
end HNSix.Trace
#print axioms HNSix.Trace.separated
