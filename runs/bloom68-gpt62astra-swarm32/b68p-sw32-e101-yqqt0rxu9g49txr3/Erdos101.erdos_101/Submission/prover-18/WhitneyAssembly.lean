import Submission.ConeLens
import Submission.WhitneyCover

/-! Combine positive-angle cone lenses with finite Whitney rectangle counting to produce
physically well-spaced true marks on a compact rank patch. -/

namespace E101WhitneyAssembly
noncomputable section
open Erdos101.ConeLens E101Whitney Set Metric
open scoped InnerProductSpace

private lemma close_pair {δ t : ℝ} {p q z u : Plane} (ha : ‖(z-t•u)-p‖ ≤ δ*t/16)
    (hb : ‖(z+t•u)-q‖ ≤ δ*t/16) : ‖(q-p)-(2*t)•u‖ ≤ (δ/4)*(2*t) := by
  have he : (q-p)-(2*t)•u = ((z-t•u)-p)-((z+t•u)-q) := by rw [two_mul,add_smul]; abel
  rw [he]
  have := norm_sub_le ((z-t•u)-p) ((z+t•u)-q)
  nlinarith [norm_nonneg ((z-t•u)-p)]

private lemma horiz_chord {D G : Set Plane} {f : Plane → Plane} {δ k t : ℝ}
    {z a b u v : Plane} (ang : AngleOn D G f δ k) (gD : G ⊆ D)
    (ag : a ∈ G) (bg : b ∈ G) (hδ : 0 < δ) (h₁ : δ ≤ 1) (ht : 0<t) (hk : k≤t/2)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (ha : ‖(z-t•u)-a‖ ≤ δ*t/16)
    (hb : ‖(z+t•u)-b‖ ≤ δ*t/16) {y : ℝ} (hy : |y| ≤ δ*t/16)
    (hm : z-(2*t)•u+y•v ∈ D) (hp : z+(2*t)•u+y•v ∈ D) :
    (δ/2)*‖f b-f a‖ ≤ ⟪f (z+(2*t)•u+y•v),u⟫_ℝ - ⟪f (z-(2*t)•u+y•v),u⟫_ℝ := by
  have hv' : ‖y•v‖ ≤ δ*t/16 := by simpa [norm_smul,hv,Real.norm_eq_abs] using hy
  have hneg : ‖-u‖ = 1 := by simpa using hu
  have hP : ‖((z-(2*t)•u+y•v)-a)-t•(-u)‖ ≤ δ/4*t := by
    rw [show ((z-(2*t)•u+y•v)-a)-t•(-u) = ((z-t•u)-a)+y•v by rw [two_mul,add_smul,smul_neg]; abel]
    nlinarith only [norm_add_le ((z-t•u)-a) (y•v),ha,hv',mul_pos hδ ht]
  have hQ : ‖((z+(2*t)•u+y•v)-b)-t•u‖ ≤ δ/4*t := by
    rw [show ((z+(2*t)•u+y•v)-b)-t•u = ((z+t•u)-b)+y•v by rw [two_mul,add_smul]; abel]
    nlinarith only [norm_add_le ((z+t•u)-b) (y•v),hb,hv',mul_pos hδ ht]
  have qab := close_pair ha hb
  have eP := project_of_near hδ h₁ ht hneg hP (ang ag hm (hk.trans (length_of_near h₁ ht.le hneg hP)))
  have eQ := project_of_near hδ h₁ ht hu hQ (ang bg hp (hk.trans (length_of_near h₁ ht.le hu hQ)))
  have eAB := project_of_near hδ h₁ (show 0 < 2*t by positivity) hu qab
    (ang ag (gD bg) ((show k≤(2*t)/2 by linarith).trans (length_of_near h₁ (by positivity) hu qab)))
  rw [inner_neg_right,inner_sub_left] at eP
  rw [inner_sub_left] at eQ eAB
  linarith only [eAB,eP,eQ,mul_nonneg (show 0≤δ/2 by positivity)
    (norm_nonneg (f (z-(2*t)•u+y•v)-f a)),mul_nonneg (show 0≤δ/2 by positivity)
    (norm_nonneg (f (z+(2*t)•u+y•v)-f b))]

/-- The entire image oscillation of the enlarged rank ball supplies a (possibly empty)
physical disk which pulls into the smaller rank ball. No compactness of the inverse
image and no continuity or measurability of the selector is used. -/
private theorem physical_radius {i e : Plane} {D : Set Plane} {f F : Plane → Plane}
    {r c M : ℝ} (hi : i ∈ D) (hr : 0 ≤ r) (hc : 0 < c)
    (hM : ∀ y ∈ D, ‖y-i‖ ≤ 5*r → ‖f y-e‖ ≤ M)
    (pull : ∀ w, 2*r ≤ ‖F w-i‖ → ∀ y ∈ D, ‖y-i‖ ≤ 5*r → c*‖f y-e‖ ≤ ‖w-e‖) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ c*M ∧ MapsTo F (ball e d) (ball i (2*r)) ∧
      ∀ y ∈ D, ‖y-i‖ ≤ 5*r → ‖f y-e‖ ≤ (1/c)*d := by
  let V : Set ℝ := {v | ∃ y ∈ D, ‖y-i‖ ≤ 5*r ∧ v = ‖f y-e‖}
  have hi' : ‖f i-e‖ ∈ V := ⟨i,hi,by simpa using (mul_nonneg (by norm_num : (0:ℝ)≤5) hr),rfl⟩
  have ne : V.Nonempty := ⟨_,hi'⟩
  have ub : M ∈ upperBounds V := by rintro v ⟨y,hy,hr',rfl⟩; exact hM _ hy hr'
  have bdd : BddAbove V := ⟨_,ub⟩
  have v0 : 0 ≤ sSup V := (norm_nonneg _).trans (le_csSup bdd hi')
  refine ⟨c*sSup V,mul_nonneg hc.le v0,mul_le_mul_of_nonneg_left (csSup_le ne ub) hc.le,?_,?_⟩
  · intro w hw
    change dist w e < _ at hw
    rw [dist_eq_norm] at hw
    change dist (F w) i < _
    rw [dist_eq_norm]
    by_contra! hfar
    have vs : sSup V ≤ ‖w-e‖/c := by
      apply csSup_le ne
      rintro v ⟨y,hy,hry,rfl⟩
      exact (le_div_iff₀ hc).mpr (by simpa [mul_comm] using pull w hfar y hy hry)
    exact hw.not_ge (by simpa [mul_comm] using (le_div_iff₀ hc).mp vs)
  · intro y hy hry
    calc ‖f y-e‖ ≤ sSup V := le_csSup bdd ⟨_,hy,hry,rfl⟩
         _ = (1/c)*(c*sSup V) := by field_simp

/-- Parametrization of a slab of long chords and its projection to the rank height. -/
private def path (z u v : Plane) (t y τ : ℝ) : Plane :=
  z + ((4*τ-2)*t) • u + y • v

private lemma path_in {z u v : Plane} {δ t y τ : ℝ}
    (hδ : δ ≤ 1) (ht : 0 ≤ t) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hy : |y| ≤ δ*t/16) (hτ : τ ∈ Icc (0:ℝ) 1) : path z u v t y τ ∈ closedBall z (8*t) := by
  have ht' : |(4*τ-2)*t| ≤ 2*t := by
    rw [abs_mul,abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hτ.1],by linarith [hτ.2]⟩) ht
  change dist _ _ ≤ _
  rw [dist_eq_norm,show path z u v t y τ-z=((4*τ-2)*t)•u+y•v by dsimp [path]; abel]
  calc ‖((4*τ-2)*t)•u+y•v‖ ≤ ‖((4*τ-2)*t)•u‖ + ‖y•v‖ := norm_add_le _ _
       _ ≤ 8*t := by
         simp only [norm_smul,Real.norm_eq_abs,hu,hv,mul_one]
         nlinarith only [ht,ht',hy,mul_le_mul_of_nonneg_right hδ ht]

private lemma path_vertical {z u v : Plane} (hv : ‖v‖=1) (ortho : ⟪u,v⟫_ℝ=0)
    (i : Plane) (t y τ : ℝ) : |y - ⟪i-z,v⟫_ℝ| ≤ dist (path z u v t y τ) i := by
  have he : ⟪path z u v t y τ - i,v⟫_ℝ = y - ⟪i-z,v⟫_ℝ := by
    simp only [path,inner_sub_left,inner_add_left,real_inner_smul_left,ortho,mul_zero,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one]; ring
  rw [← he,dist_eq_norm]; simpa only [hv,mul_one] using abs_real_inner_le_norm (path z u v t y τ-i) v

open MeasureTheory
set_option linter.style.existsImplication false
/-- Deterministic regular-patch extraction. `G` consists of true ranks of good marks,
`f` selects a physical vertex over rank points of `D`, and `F` is a global physical to
rank map. Its only required property is the displayed two-point monotonicity at marks.
If `h`-balls at large heights are in a small bad set and `G` supplies the two indicated
nets, quadratically many actual, separated physical events survive in one physical ball.
No `a.e.` or limit assertions enter the conclusion and no regularity of the selector is used. -/
theorem finite_patch (δ : ℝ) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ η > (0:ℝ), η ≤ δ/16 ∧ ∃ θ > (0:ℝ),
      ∀ {D G : Set Plane} {f F : Plane → Plane} {k t K hmin : ℝ} {z : Plane} (h : Plane → ℝ),
      G ⊆ D → closedBall z (8*t) ⊆ D → InjOn f G → AngleOn D G f δ k →
      (∀ w, ∀ a ∈ G, 0 ≤ ⟪w-f a,F w-a⟫_ℝ) →
      0 < t → 0 ≤ K → 0 < hmin → k ≤ η*(hmin/8) →
      (∀ i ∈ closedBall z (8*t), hmin ≤ h i ∧ h i ≤ t) →
      Net G z (32*t) (η*t) →
      (∀ i ∈ closedBall z (8*t), Net G i (8*h i) (η*(h i/8))) →
      ∀ {bad : Set Plane}, volume bad ≠ ⊤ →
      (∀ i ∈ closedBall z (8*t), K < h i → ball i (h i) ⊆ bad) →
      volume.real bad ≤ (θ^2*t^2)*Real.pi →
      ∃ (o : Plane) (H : ℝ), 0 < H ∧ ∃ Q : Finset Plane,
        (Q : Set Plane) ⊆ G ∩ closedBall z (9*t) ∧ θ^2*t^2 ≤ K^2*Q.card ∧
        (∀ q ∈ Q, f q ∈ ball o H) ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → (θ*H*hmin)/t ≤ dist (f a) (f b)) := by
  classical
  obtain ⟨C,hC,η₁,hη₁,hηδ₁,lens⟩ := local_lens (V:=Plane) δ 32 hδ h₁
  obtain ⟨c0,h0,η₀,hη₀,hηδ₀,disk⟩ := physical_disk (V:=Plane) δ hδ h₁
  let η := min η₁ η₀
  have hη : 0 < η := lt_min hη₁ hη₀
  have η1 : η ≤ η₁ := min_le_left ..
  have η0 : η ≤ η₀ := min_le_right ..
  have ηδ : η ≤ δ/16 := η1.trans hηδ₁
  have ηone : η ≤ 1 := by linarith only [ηδ,h₁]
  let W := (2+2*c0)*C
  have hW : 0 < W := by dsimp [W]; positivity
  let c := δ^2*c0/(3200*W)
  have hc : 0 < c := by dsimp [c]; positivity
  let θ := c/80
  have hθ : 0 < θ := by dsimp [θ]; positivity
  refine ⟨η,hη,ηδ,θ,hθ,?_⟩
  intro D G f F k t K hmin z h gD patchD inj ang mon ht hK hm hk hr bigNet localNet bad fBad large small
  let S := closedBall z (8*t)
  have zS : z ∈ S := mem_closedBall_self (by positivity)
  have hmt : hmin ≤ t := (hr z zS).1.trans (hr z zS).2
  have Spos {i} (hi : i ∈ S) : 0 < h i := hm.trans_le (hr _ hi).1
  have hkt : k ≤ η*t := hk.trans (mul_le_mul_of_nonneg_left (by linarith) hη.le)
  let u : Plane := !₂[(1:ℝ),0]
  have hu : ‖u‖=1 := by norm_num [u,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  obtain ⟨v,hv,ortho⟩ := plane_perp u hu
  obtain ⟨a,ag,ha⟩ := bigNet (z-t•u) (by simp only [sub_sub_cancel_left,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht,hu,mul_one]; linarith)
  obtain ⟨b,bg,hb⟩ := bigNet (z+t•u) (by simp only [add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos ht,hu,mul_one]; linarith)
  have ηt : η*t ≤ δ*t/16 := by nlinarith only [mul_le_mul_of_nonneg_right ηδ ht.le]
  have len := length_of_near h₁ (show 0 ≤ 2*t by positivity) hu (close_pair (ha.trans ηt) (hb.trans ηt))
  have ne : b ≠ a := by rintro rfl; simp only [sub_self,norm_zero] at len; linarith
  let H0 := ‖f b-f a‖
  have hH0 : 0 < H0 := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he ↦ ne (inj bg ag he)))
  let H := W*H0
  have hH : 0 < H := mul_pos hW hH0
  have ηBig : η*t ≤ η₁*t := mul_le_mul_of_nonneg_right η1 ht.le
  have bigB : Bound D f z (f a) (32*t) (C*H0) :=
    lens gD ang plane_perp ht (hkt.trans ηBig) hu ag bg (ha.trans ηBig) (hb.trans ηBig) (fun x hx ↦ by
      obtain ⟨p,hg,he⟩ := bigNet x hx; exact ⟨p,hg,he.trans ηBig⟩)
  choose A hA using (show ∀ i, ∃ p, i ∈ S → p ∈ G ∧ ‖i-p‖ ≤ η*(h i/8) from by
    intro i; by_cases hi : i ∈ S
    · obtain ⟨p,pg,hp⟩ := localNet i hi i (by simp [le_of_lt (Spos hi)])
      exact ⟨p,fun _ ↦ ⟨pg,hp⟩⟩
    · exact ⟨i,fun he ↦ (hi he).elim⟩)
  have ri {i} (hi : i ∈ S) : ‖i-z‖ ≤ 8*t := by simpa only [←dist_eq_norm] using (mem_closedBall.mp hi)
  have Ai {i} (hi : i ∈ S) : ‖A i-z‖ ≤ 9*t := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (A i) i z
    rw [norm_sub_rev (A i) i] at h1
    have ehi : η*(h i/8) ≤ h i/8 := by simpa using mul_le_mul_of_nonneg_right ηone (show 0 ≤ h i/8 by linarith [Spos hi])
    linarith only [h1,ri hi,(hA i hi).2,ehi,(hr i hi).2,ht]
  have AiB {i} (hi : i ∈ S) : ‖f (A i)-f a‖ ≤ C*H0 :=
    bigB _ (gD (hA i hi).1) (le_trans (Ai hi) (by linarith))
  have localRadius (i) (hi : i ∈ S) :
      ∃ d : ℝ, 0 ≤ d ∧ d ≤ c0*(2*C*H0) ∧ MapsTo F (ball (f (A i)) d) (ball i (2*h i)) ∧
        ∀ w ∈ D, ‖w-i‖ ≤ 5*h i → ‖f w-f (A i)‖ ≤ (1/c0)*d := by
    have hs : 0 < h i/8 := by linarith [Spos hi]
    have ηloc := mul_le_mul_of_nonneg_right η0 hs.le
    have net : Net G i (64*(h i/8)) (η₀*(h i/8)) := by
      intro x hx
      obtain ⟨q,hg,he⟩ := localNet i hi x (by linarith only [hx])
      exact ⟨q,hg,he.trans ηloc⟩
    apply physical_radius (patchD hi) (Spos hi).le h0
    · intro y hyd hry
      have hbnd : ‖y-z‖ ≤ 32*t := by
        linarith only [norm_sub_le_norm_sub_add_norm_sub y i z,hry,ri hi,(hr i hi).2,ht]
      have tri := norm_sub_le_norm_sub_add_norm_sub (f y) (f a) (f (A i))
      rw [norm_sub_rev (f a) (f (A i))] at tri
      nlinarith only [tri,bigB y hyd hbnd,AiB hi]
    · intro w hfar y hyd hry
      apply disk gD ang plane_perp hs (le_trans hk (le_trans (mul_le_mul_of_nonneg_left
        (show hmin/8 ≤ h i/8 by linarith [(hr i hi).1]) hη.le) ηloc)) (hA i hi).1 ((hA i hi).2.trans ηloc)
        net (mon w) (by linarith only [hfar]) _ hyd (by linarith only [hry])
  choose d hd using (show ∀ i, ∃ d : ℝ, i ∈ S → 0 ≤ d ∧ d ≤ c0*(2*C*H0) ∧
    MapsTo F (ball (f (A i)) d) (ball i (2*h i)) ∧
    ∀ w ∈ D, ‖w-i‖ ≤ 5*h i → ‖f w-f (A i)‖ ≤ (1/c0)*d from by
    intro i; by_cases hi : i ∈ S
    · obtain ⟨r,hr⟩ := localRadius i hi; exact ⟨r,fun _ ↦ hr⟩
    · exact ⟨0,fun he ↦ (hi he).elim⟩)
  have rankDisk (i) (hi : i ∈ S) : ball i (h i) ⊆ ball z (10*t) := by
    intro y hy
    rw [mem_ball,dist_eq_norm] at hy ⊢
    linarith only [norm_sub_le_norm_sub_add_norm_sub y i z,hy,ri hi,(hr i hi).2,ht]
  have physDisk (i) (hi : i ∈ S) : ball (f (A i)) (d i) ⊆ ball (f a) H := by
    intro w hw
    rw [mem_ball,dist_eq_norm] at hw ⊢
    dsimp only [H,W]
    nlinarith only [norm_sub_le_norm_sub_add_norm_sub w (f (A i)) (f a),hw,(hd i hi).2.1,AiB hi,
      mul_pos hC hH0]
  let l := -(δ*t/16)
  let g := δ*t/16
  have hl : l ≤ g := by dsimp [l,g]; nlinarith only [mul_nonneg hδ.le ht.le]
  have yy {y : ℝ} (hy : y ∈ Icc l g) : |y| ≤ δ*t/16 := abs_le.mpr hy
  have pS : ∀ y ∈ Icc l g, ∀ τ ∈ Icc (0:ℝ) 1, path z u v t y τ ∈ S :=
    fun _ hy _ hτ ↦ path_in h₁ ht.le hu hv (yy hy) hτ
  have p0 (y : ℝ) : path z u v t y 0 = z-(2*t)•u+y•v := by norm_num [path,sub_eq_add_neg]
  have p1 (y : ℝ) : path z u v t y 1 = z+(2*t)•u+y•v := by norm_num [path]
  have chords {y : ℝ} (hy : y ∈ Icc l g) : (δ/2)*H0 ≤
      ⟪f (path z u v t y 1),u⟫_ℝ-⟪f (path z u v t y 0),u⟫_ℝ := by
    rw [p0,p1]
    apply horiz_chord ang gD ag bg hδ h₁ ht (hkt.trans ?_) hu hv (ha.trans ηt) (hb.trans ηt) (yy hy)
    · exact patchD (p0 _ ▸ pS _ hy _ (left_mem_Icc.mpr zero_le_one))
    · exact patchD (p1 _ ▸ pS _ hy _ (right_mem_Icc.mpr zero_le_one))
    · nlinarith only [ηt,mul_le_mul_of_nonneg_right h₁ ht.le,ht]
  have osc (i) (hi : i ∈ S) (w) (hw : w ∈ S) (hb : w ∈ ball i (5*h i)) :
      |⟪f w,u⟫_ℝ-⟪f (A i),u⟫_ℝ| ≤ (1/c0)*d i := by
    rw [←inner_sub_left]
    exact ((abs_real_inner_le_norm (f w-f (A i)) u).trans_eq (by rw [hu,mul_one])).trans
      ((hd i hi).2.2.2 w (patchD hw) (by rw [mem_ball,dist_eq_norm] at hb; exact hb.le))
  have coeff : (c*(10*t)*H)*(20*(1/c0)) ≤ (g-l)*((δ/2)*H0) := by
    dsimp only [c,H,g,l]
    apply le_of_eq; field_simp [hW.ne',h0.ne']; ring
  have small' : volume.real bad ≤ (c^2/16*(10*t)^2)*Real.pi := by
    refine small.trans (mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le)
    dsimp only [θ]; nlinarith only [mul_nonneg (sq_nonneg c) (sq_nonneg t)]
  obtain ⟨T,Tsub,Tcard,Treg,Tsep⟩ := regular_core (S:=S) (isCompact_closedBall ..) h d
    (fun w ↦ ⟪f w,u⟫_ℝ) (fun i ↦ f (A i)) F z (f a) (show 0<10*t by positivity) hH hK hc
    (show 0<1/c0 by positivity) hm (fun i hi ↦ (hr i hi).1)
    (fun i hi ↦ le_trans (hr i hi).2 (by linarith)) (fun i hi ↦ (hd i hi).1)
    rankDisk physDisk (fun i hi ↦ (hd i hi).2.2.1) fBad large small' (path z u v t) hl
    (fun y _ ↦ by change Continuous (fun τ : ℝ ↦ z+((4*τ-2)*t)•u+y•v); fun_prop) pS (fun i ↦ ⟪i-z,v⟫_ℝ)
    (fun y _ τ _ i _ ↦ path_vertical hv ortho i t y τ) (fun i ↦ ⟪f (A i),u⟫_ℝ) osc
    (fun _ ↦ chords) coeff
  have sep {i j} (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
      (θ*H*hmin)/t ≤ dist (f (A i)) (f (A j)) := by
    have e := Tsep i hi j hj hne
    convert e using 1; dsimp [θ]; ring
  have ia : InjOn A T := by
    intro i hi j hj he
    by_contra hn
    have b := sep hi hj hn
    rw [he,dist_self] at b
    exact (show 0 < θ*H*hmin/t by positivity).not_ge b
  refine ⟨f a,H,hH,T.image A,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(hA i (Tsub hi)).1,by rw [mem_closedBall,dist_eq_norm]; exact Ai (Tsub hi)⟩
  · rw [Finset.card_image_of_injOn ia]
    dsimp only [θ]; nlinarith only [Tcard,mul_nonneg (sq_nonneg c) (sq_nonneg t)]
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq; exact (Treg i hi).2.2.2
  · intro q hq r hr hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    exact sep hi hj (fun he ↦ hne (congrArg A he))

end
end E101WhitneyAssembly
