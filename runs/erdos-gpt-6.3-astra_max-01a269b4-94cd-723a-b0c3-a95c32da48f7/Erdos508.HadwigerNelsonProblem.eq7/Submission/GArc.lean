import Submission.GDefs
import Submission.GLink

/-! # Unit arcs, transverse sweep and angular switches -/
namespace Erdos508.Geom
open Real Set Topology Filter
noncomputable section

private lemma GAexp (t : ℝ) : u t = Complex.exp (↑(t*(π/3)) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact (Complex.re_add_im (u t)).symm

lemma uc : Continuous u := by
  simp_rw [funext GAexp]
  fun_prop

lemma un (t : ℝ) : ‖u t‖ = 1 := by
  rw [GAexp, Complex.exp_mul_I, Complex.norm_cos_add_sin_mul_I]

private lemma GAadd (s t : ℝ) : u (s+t) = u s * u t := by
  simp only [GAexp, add_mul, Complex.ofReal_add, Complex.exp_add]

private lemma GAarg (w : ℂ) (h : ‖w‖ = 1) : u (w.arg / (π/3)) = w := by
  have he := Complex.norm_mul_exp_arg_mul_I w
  rw [h, Complex.ofReal_one, one_mul] at he
  rw [GAexp, div_mul_cancel₀ _ (by positivity), he]

lemma uall (w : ℂ) (h : ‖w‖ = 1) : ∃ t, u t = w := ⟨_, GAarg w h⟩

private lemma GAsq (z : ℂ) : ‖z‖ ^ 2 = z.re*z.re + z.im*z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

private lemma GAplus (s t : ℝ) : ‖u s + u t‖^2 = 2 + 2 * cos ((s-t)*(π/3)) := by
  rw [GAsq, sub_mul, Real.cos_sub]
  have f (r : ℝ) := (GAsq (u r)).symm.trans (by rw [un, one_pow] : ‖u r‖^2 = 1)
  have a := f s
  have b := f t
  simp only [Complex.add_re, Complex.add_im, u] at a b ⊢
  linarith

private lemma GAsep {s t : ℝ} (a : 0 < s-t) (b : s-t < 3) :
    u s ≠ u t ∧ u s + u t ≠ 0 := by
  have p : 0 < (s-t)*(π/3) := by positivity
  have q : (s-t)*(π/3) < π := by nlinarith [Real.pi_pos]
  have l := Real.strictAntiOn_cos (show 0 ∈ Icc (0:ℝ) π from ⟨le_rfl,Real.pi_pos.le⟩)
    ⟨p.le,q.le⟩ p
  have r := Real.strictAntiOn_cos ⟨p.le,q.le⟩ (show π ∈ Icc (0:ℝ) π from ⟨Real.pi_pos.le,le_rfl⟩) q
  rw [Real.cos_zero] at l
  rw [Real.cos_pi] at r
  have e := GAplus s t
  constructor
  · intro h
    rw [h, ← two_mul, norm_mul, Complex.norm_two, un] at e
    linarith
  · intro h
    rw [h, norm_zero] at e
    linarith

namespace Cover
variable (C : Cover)

lemma good_dense (p : ℂ) : Dense {t | C.Good p t} := by
  let U (i : Hue) := {t | i ∈ C.P p t}
  have hc (i : Hue) : IsClosed (U i) :=
    (C.closed i).preimage (continuous_const.add uc : Continuous (fun t => p + u t))
  have d : Dense (⋂ i, (frontier (U i))ᶜ) := dense_iInter_of_isOpen
    (fun _ => isClosed_frontier.isOpen_compl)
    (fun i => interior_eq_empty_iff_dense_compl.mp (interior_frontier (hc i)))
  refine d.mono ?_
  intro t ht
  have hh : ∀ᶠ s in 𝓝 t, ∀ i, s ∈ U i ↔ t ∈ U i := by
    apply eventually_all.mpr
    intro i
    have m := mem_iInter.mp ht i
    rw [mem_compl_iff, (hc i).frontier_eq] at m
    by_cases hi : t ∈ U i
    · have hi' : t ∈ interior (U i) := by by_contra n; exact m ⟨hi,n⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp hi'] with s hs using iff_of_true hs hi
    · filter_upwards [(hc i).isOpen_compl.mem_nhds hi] with s hs using iff_of_false hs hi
  exact hh.mono fun _ h => Set.ext h

private lemma GAarc {p : ℂ} {t : ℝ} {i : Hue} (h : C.Live p t i) :
    ∀ᶠ z in 𝓝 (p + u t), dist z p = 1 → i ∈ C.L z := by
  have nt : u t ≠ 0 := norm_ne_zero_iff.mp (by rw [un]; norm_num)
  let f (z : ℂ) := (z-p)/u t
  have ef : f (p+u t) = 1 := by simp [f,nt]
  have cf : ContinuousAt f (p+u t) := by unfold f; fun_prop
  have ca : ContinuousAt (fun z => (f z).arg) (p+u t) :=
    (Complex.continuousAt_arg (by rw [ef]; exact Complex.one_mem_slitPlane :
       f (p + u t) ∈ Complex.slitPlane)).comp cf
  have tend : Tendsto (fun z => (f z).arg / (π/3) + t) (𝓝 (p+u t)) (𝓝 t) := by
    have c : ContinuousAt (fun z => (f z).arg / (π/3) + t) (p+u t) := by fun_prop
    simpa only [ef, Complex.arg_one, zero_div, zero_add] using c.tendsto
  filter_upwards [tend.eventually h] with z hz d
  have n : ‖f z‖ = 1 := by simp [f, un, ← dist_eq_norm, d]
  change i ∈ C.L (p + u ((f z).arg / (π/3) + t)) at hz
  rw [GAadd, GAarg _ n] at hz
  simpa [f, div_mul_cancel₀ _ nt] using hz

lemma sweep {p : ℂ} {t : ℝ} {i : Hue} (h : C.Live p t i) {y : ℂ}
    (d : dist y (p + u t) = 1) (mem : i ∈ C.L y) : y = p ∨ y = p + 2 * u t := by
  by_contra! he
  have n : p + y ≠ (p + u t) + (p + u t) := by
    intro a
    apply he.2
    linear_combination a
  have D : dist (p + u t) p = 1 := by simp [dist_eq_norm_sub,un]
  have q := GLmeet D ((dist_comm _ _).trans d) (Ne.symm he.1) n
    (show {z | dist z p = 1 → i ∈ C.L z} ∈ 𝓝 (p + u t) from C.GAarc h)
  have c : ContinuousAt (fun w : ℂ => (p,w)) y := by fun_prop
  have m : y ∈ closure (interior (C.Q i)) := by rw [← C.reg]; exact mem
  obtain ⟨w,hw,z,hz,dz,dw⟩ := ((mem_closure_iff_frequently.mp m).and_eventually
    (c.eventually q)).exists
  exact C.avoid i z w (hz dz) hw dw

lemma step {p : ℂ} {t : ℝ} {i : Hue} (h : C.Live p t i) : i ∉ C.P p (t+1) := by
  intro m
  have e : ‖u 1 - 1‖ = 1 := by
    have a : ‖u 1 - 1‖^2 = 1 := by
      rw [GAsq]
      simp [u,Real.cos_pi_div_three,Real.sin_pi_div_three]
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    nlinarith [norm_nonneg (u 1 - 1)]
  have d : dist (p + u (t+1)) (p + u t) = 1 := by
    rw [dist_eq_norm_sub, add_sub_add_left_eq_sub, GAadd, ← mul_sub_one, norm_mul, un, e, one_mul]
  have n : ‖p + u (t+1) - p‖ = 1 := by simp [un]
  rcases C.sweep h d m with H|H
  · simp [H] at n
  · rw [H, add_sub_cancel_left, norm_mul, Complex.norm_two, un] at n
    norm_num at n

private lemma GAall {p : ℂ} {t : ℝ} {i : Hue} (s : ∀ j ∈ C.L p, j ≠ i → C.Live p t j) :
    ∀ᶠ r in 𝓝 t, ∀ j, j ∈ C.L p → j ≠ i → C.Live p r j := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ C.L p ∧ j ≠ i
    · exact (s j hj.1 hj.2).eventually_nhds.mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ a b => False.elim (hj ⟨a,b⟩)

-- Sweep out all competing labels along a short translated arc through p.
private lemma GAback {p : ℂ} {t : ℝ} {i : Hue} (hp : i ∈ C.L p)
    (s : ∀ j ∈ C.L p, j ≠ i → C.Live p t j) {y : ℂ} (d : dist p y = 1) (m : i ∈ C.L y) :
    y = p - u t ∨ y = p + u t := by
  let f (r : ℝ) := p - u t + u r
  have ft : Tendsto f (𝓝 t) (𝓝 p) := by
    have c : Continuous f := continuous_const.add uc
    simpa only [f, sub_add_cancel] using c.tendsto t
  have fe : ∀ᶠ r in 𝓝 t, dist (f r) p ≠ 2 := by
    have a := ft.dist (tendsto_const_nhds (x := p))
    exact a.eventually (eventually_ne_nhds (by simp))
  have h : C.Live (p-u t) t i := by
    filter_upwards [C.GAall s,ft.eventually (C.upper p),fe] with r ar ur er
    change i ∈ C.L (f r)
    obtain ⟨j,hj⟩ := C.cover (f r)
    by_cases b : j = i
    · exact b ▸ hj
    have live : C.Live p r j := ar j (ur hj) b
    have e : dist (f r) (p + u r) = 1 := by simp [f,dist_eq_norm_sub,un]
    rcases C.sweep live e hj with he|he
    · rwa [he]
    · exact False.elim (er (by rw [he]; simp [dist_eq_norm_sub, un]))
  rcases C.sweep h (show dist y (p-u t + u t) = 1 by simpa [dist_comm] using d) m with he|he
  · exact Or.inl he
  · exact Or.inr (by rw [he]; ring)

lemma wide {p : ℂ} {t : ℝ} {i : Hue} (hp : i ∈ C.L p)
    (s : ∀ j ∈ C.L p, j ≠ i → C.Live p t j) : ∀ y : ℂ, dist p y = 1 → i ∉ C.L y := by
  intro y d m
  have a : ∀ᶠ r in 𝓝[>] t, t < r := self_mem_nhdsWithin
  have b := (C.GAall s).and (eventually_lt_nhds (show t < t+3 by linarith))
  obtain ⟨r,tr,hr,rt⟩ := (a.and (b.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ne,na⟩ := GAsep (sub_pos.mpr tr) (show r-t < 3 by linarith)
  rcases C.GAback hp s d m with ht|ht <;> rcases C.GAback hp hr d m with he|he
  · exact ne (by linear_combination he - ht)
  · exact na (by linear_combination ht - he)
  · exact na (by linear_combination he - ht)
  · exact ne (by linear_combination ht - he)

/- Mixed intersections at a switch -/

attribute [local fun_prop] uc

private def GApt (p : ℂ) (s r : ℝ) := p + (u (s+1) + u (r-1))

private lemma GAcenter (p : ℂ) (t : ℝ) : GApt p t t = p + u t := by
  have b : u 1 + u (-1) = 1 := by
    apply Complex.ext <;> simp [u,Real.cos_pi_div_three]; norm_num
  unfold GApt
  rw [sub_eq_add_neg, GAadd, GAadd, ← mul_add, b, mul_one]

private lemma GApatch (p : ℂ) (t : ℝ) : ∀ᶠ w : ℝ × ℝ in 𝓝 (t,t),
    ∀ A B : Set Hue, (∀ i ∈ A, C.Live p (w.1+1) i) → (∀ i ∈ B, C.Live p (w.2-1) i) →
      C.L (GApt p w.1 w.2) ⊆ C.P p t \ (A ∪ B) := by
  have c : Continuous (fun w : ℝ × ℝ => GApt p w.1 w.2) := by unfold GApt; fun_prop
  have v := (c.tendsto (t,t)).eventually
    (show ∀ᶠ z in 𝓝 (GApt p t t), C.L z ⊆ C.P p t by rw [GAcenter]; exact C.upper _)
  have a : Continuous (fun w : ℝ × ℝ => w.1+1-(w.2-1)) := by fun_prop
  have b : ∀ᶠ w : ℝ × ℝ in 𝓝 (t,t), w.1+1-(w.2-1) ∈ Ioo (0:ℝ) 3 :=
    (a.tendsto (t,t)).eventually (Ioo_mem_nhds (by dsimp; linarith) (by dsimp; linarith))
  filter_upwards [v,b] with w V H
  intro A B f g i hi
  refine ⟨V hi, ?_⟩
  obtain ⟨ne,na⟩ := GAsep H.1 H.2
  change i ∈ C.L (p + (u (w.1+1) + u (w.2-1))) at hi
  rintro (ha|hb)
  · have d : dist (p + (u (w.1+1) + u (w.2-1))) (p + u (w.1+1)) = 1 := by
      simp [dist_eq_norm_sub,un]
    rcases C.sweep (f i ha) d hi with h|h
    · exact na (by linear_combination h)
    · exact ne (by linear_combination -h)
  · have d : dist (p + (u (w.1+1) + u (w.2-1))) (p + u (w.2-1)) = 1 := by
      simp [dist_eq_norm_sub,un]
    rcases C.sweep (g i hb) d hi with h|h
    · exact na (by linear_combination h)
    · exact ne (by linear_combination h)

private lemma GAcross {a t : ℝ} (p : ℂ) (l : t-1 < a) (h : a < t) :
    1 < dist (GApt p a t) p ∧ dist (GApt p t a) p < 1 := by
  let b := 2*(π/3)
  have B : b ∈ Icc (0:ℝ) π := by unfold b; constructor <;> linarith [Real.pi_pos]
  have cb : cos b = -(1/2:ℝ) := by
    rw [show b = π - π/3 by unfold b; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have k := Real.pi_pos
  have i : (a+1-(t-1))*(π/3) ∈ Icc (0:ℝ) π := by constructor <;> nlinarith
  have j : (t+1-(a-1))*(π/3) ∈ Icc (0:ℝ) π := by constructor <;> nlinarith
  have m := Real.strictAntiOn_cos i B (by unfold b; nlinarith)
  have n := Real.strictAntiOn_cos B j (by unfold b; nlinarith)
  simp only [GApt,dist_eq_norm_sub,add_sub_cancel_left]
  constructor
  · nlinarith [GAplus (a+1) (t-1), norm_nonneg (u (a+1) + u (t-1))]
  · nlinarith [GAplus (t+1) (a-1)]

-- Connected arcs of the same colour cannot reach both sides of a unit circle
-- whose centre also carries that colour.
private lemma GAstraddle {a t : ℝ} {p : ℂ} {i : Hue} (l : t-1 < a) (h : a < t)
    (ip : i ∈ C.L p) (arc : ∀ s ∈ Icc a t, GApt p s t ∈ C.Q i ∧ GApt p t s ∈ C.Q i) : False := by
  obtain ⟨d,e⟩ := GAcross p l h
  have D : ∀ᶠ w in 𝓝 p, 1 < dist (GApt p a t) w :=
    (continuous_const.dist continuous_id).continuousAt.eventually (lt_mem_nhds d)
  have E : ∀ᶠ w in 𝓝 p, dist (GApt p t a) w < 1 :=
    (continuous_const.dist continuous_id).continuousAt.eventually (gt_mem_nhds e)
  have m : p ∈ closure (interior (C.Q i)) := by rw [← C.reg]; exact ip
  obtain ⟨w,hw,hd,he⟩ := ((mem_closure_iff_frequently.mp m).and_eventually (D.and E)).exists
  rcases le_total (dist (GApt p t t) w) 1 with k|k
  · have cf : Continuous (fun r => dist (GApt p r t) w) := by unfold GApt; fun_prop
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc' h.le cf.continuousOn (show (1:ℝ) ∈ _ from ⟨k,hd.le⟩)
    exact C.avoid i _ w (arc r hr).1 hw eq
  · have cf : Continuous (fun r => dist (GApt p t r) w) := by unfold GApt; fun_prop
    obtain ⟨r,hr,eq⟩ := intermediate_value_Icc h.le cf.continuousOn (show (1:ℝ) ∈ _ from ⟨he.le,k⟩)
    exact C.avoid i _ w (arc r hr).2 hw eq

private lemma GAextend {S G : Set ℝ} {t : ℝ} (hc : IsClosed S) (g : Dense G)
    (h : ∀ᶠ s in 𝓝[<] t, s ∈ G → s ∈ S) : ∃ a, t-1 < a ∧ a < t ∧ Icc a t ⊆ S := by
  have b : t-1 < t := by linarith
  have V := (eventually_nhdsWithin_iff.mp h).and (eventually_gt_nhds b)
  obtain ⟨l,r,⟨lt,tr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp V
  obtain ⟨a,la,at'⟩ := exists_between lt
  refine ⟨a,(sub ⟨la,at'.trans tr⟩).2,at',?_⟩
  have q : Ioo a t ⊆ S := by
    intro x hx
    have m := (mem_closure_iff_frequently.mp (g x)).and_eventually (Ioo_mem_nhds hx.1 hx.2)
    apply hc.closure_subset
    apply mem_closure_iff_frequently.mpr
    exact m.mono fun s hs => (sub ⟨la.trans hs.2.1,hs.2.2.trans tr⟩).1 hs.2.2 hs.1
  rw [← closure_Ioo at'.ne]
  exact closure_minimal q hc

/-- A switch between the two neighbour palettes requires more than one residual
label at the middle site if all residual labels occur at the centre. -/
theorem transfer (p : ℂ) (t : ℝ) (A B : Set Hue) (G : Set ℝ) (g : Dense G)
    (h : (C.P p t \ (A ∪ B)).ncard ≤ 1) (hp : C.P p t \ (A ∪ B) ⊆ C.L p)
    (old : ∀ᶠ s in 𝓝[<] t, s ∈ G → ∀ i ∈ A, C.Live p (s-1) i ∧ C.Live p (s+1) i)
    (new : ∃ᶠ s in 𝓝[>] t, ∀ i ∈ B, C.Live p (s-1) i ∧ C.Live p (s+1) i) : False := by
  obtain ⟨i,ip,only⟩ : ∃ i ∈ C.L p, C.P p t \ (A ∪ B) ⊆ {i} := by
    by_cases n : (C.P p t \ (A ∪ B)).Nonempty
    · obtain ⟨i,hi⟩ := n
      exact ⟨i,hp hi,fun _ hj => (Set.ncard_le_one_iff_subsingleton.mp h) hj hi⟩
    · obtain ⟨i,hi⟩ := C.cover p
      exact ⟨i,hi,fun j hj => False.elim (n ⟨j,hj⟩)⟩
  have one (z : ℂ) (s : C.L z ⊆ C.P p t \ (A ∪ B)) : z ∈ C.Q i := by
    obtain ⟨j,hj⟩ := C.cover z
    have e : j = i := only (s hj)
    exact e ▸ hj
  have patch := C.GApatch p t
  rw [nhds_prod_eq,eventually_prod_iff] at patch
  obtain ⟨U,hU,V,hV,K⟩ := patch
  let S := {s | GApt p s t ∈ C.Q i ∧ GApt p t s ∈ C.Q i}
  have cs : IsClosed S := by
    have c : Continuous (fun s => GApt p s t) := by unfold GApt; fun_prop
    have d : Continuous (fun s => GApt p t s) := by unfold GApt; fun_prop
    exact ((C.closed i).preimage c).inter ((C.closed i).preimage d)
  have e : ∀ᶠ s in 𝓝[<] t, s ∈ G → s ∈ S := by
    filter_upwards [old, (hU.and hV).filter_mono nhdsWithin_le_nhds] with s f H gs
    have m : ∃ᶠ r in 𝓝 t, GApt p s r ∈ C.Q i ∧ GApt p r s ∈ C.Q i := by
      apply ((new.filter_mono nhdsWithin_le_nhds).and_eventually (hU.and hV)).mono
      rintro r ⟨b,u,v⟩
      constructor
      · exact one _ (K H.1 v A B (fun j hj => (f gs j hj).2) (fun j hj => (b j hj).1))
      · apply one
        rw [union_comm]
        exact K u H.2 B A (fun j hj => (b j hj).2) (fun j hj => (f gs j hj).1)
    have c : Continuous (fun r => GApt p s r) := by unfold GApt; fun_prop
    have d : Continuous (fun r => GApt p r s) := by unfold GApt; fun_prop
    exact ⟨(C.closed i).mem_of_frequently_of_tendsto (m.mono fun _ h => h.1) (c.tendsto t),
      (C.closed i).mem_of_frequently_of_tendsto (m.mono fun _ h => h.2) (d.tendsto t)⟩
  obtain ⟨a,la,at',arc⟩ := GAextend cs g e
  exact C.GAstraddle la at' ip (fun _ hs => arc hs)

end Cover
end
end Erdos508.Geom
