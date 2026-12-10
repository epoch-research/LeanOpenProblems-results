import Submission.SphericalCoordinates

/-! # Actual motion graphs between a finite sphere cloud and its Witt chart

The affine isometry group in the Witt chart injects into spherical orthogonal motions.
Its image consists of every compact motion whose graph meets the chart. The remaining
compact motions have no matches on a spherical cloud in a simultaneous `Good` frame.
-/

namespace Erdos1083.SphericalCoordinates

open WittStereographic
open scoped RealInnerProductSpace BigOperators

variable {d : ℕ}

abbrev AffMotion (d : ℕ) := E d ≃ᵃⁱ[ℝ] E d
abbrev HomSite (d : ℕ) := ℝ × V d

/-- The two actual Euclidean coordinate projections of the split chart. -/
noncomputable def src (R : Frame d) (p : E (d+1) × E (d+1)) : E d := WithLp.toLp 2 (affine R p).1
noncomputable def dst (R : Frame d) (p : E (d+1) × E (d+1)) : E d := WithLp.toLp 2 (affine R p).2

noncomputable def rot (g : AffMotion d) : V d ≃ₗ[ℝ] V d :=
  let e := WithLp.linearEquiv 2 ℝ (V d)
  (e.symm.trans g.linearIsometryEquiv.toLinearEquiv).trans e

theorem B_norm_sq (x : V d) : B d x x = ‖(WithLp.toLp 2 x : E d)‖ ^ 2 :=
  real_inner_self_eq_norm_sq (WithLp.toLp 2 x : E d)

theorem rot_preserves (g : AffMotion d) (x : V d) : B d (rot g x) (rot g x) = B d x x := by
  rw [B_norm_sq,B_norm_sq]
  change ‖g.linearIsometryEquiv (WithLp.toLp 2 x : E d)‖^2 = _
  rw [LinearIsometryEquiv.norm_map]

theorem B_denom (x : V d) : 1+B d x x ≠ 0 := by rw [B_norm_sq]; positivity

theorem eval_affMotion (g : AffMotion d) (x : E d) : (g x).ofLp = rot g x.ofLp + (g 0).ofLp := by
  have h := g.map_vadd 0 x
  change g (x+0) = g.linearIsometryEquiv x + g 0 at h
  rw [add_zero] at h
  exact congrArg WithLp.ofLp h

/-- Lift an affine isometry in the chart to an actual orthogonal map on the given sphere. -/
noncomputable def liftMotion (R : Frame d) (g : AffMotion d) : Frame d := by
  let m := motionEquiv (B d) (rot g) (g 0).ofLp (B_denom _)
  let h := ((frameSplit R).trans m).trans (frameSplit R).symm
  refine ⟨h,fun x => ?_⟩
  have hd : frameSplit R (h x) = motionLinear (B d) (rot g) (g 0).ofLp (frameSplit R x) :=
    (frameSplit R).apply_symm_apply _
  have hq := motionLinear_qf (B d) (B_symm d) (rot g) (g 0).ofLp (rot_preserves g) (B_denom _) (frameSplit R x)
  rw [← hd, dot_frame, dot_frame, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
  nlinarith [norm_nonneg (h x), norm_nonneg x]

@[simp] theorem split_liftMotion (R : Frame d) (g : AffMotion d) (x : E (d+1)) :
    frameSplit R (liftMotion R g x) = motionLinear (B d) (rot g) (g 0).ofLp (frameSplit R x) :=
  (frameSplit R).apply_symm_apply _

theorem liftMotion_injective (R : Frame d) : Function.Injective (liftMotion R) := by
  intro g h hh
  have he : motionLinear (B d) (rot g) (g 0).ofLp = motionLinear (B d) (rot h) (h 0).ofLp := by
    apply LinearMap.ext
    intro p
    have hu := congrArg (fun w : Frame d => frameSplit R (w ((frameSplit R).symm p))) hh
    simpa only [split_liftMotion, LinearEquiv.apply_symm_apply] using hu
  ext x : 1
  apply WithLp.ofLp_injective 2
  rw [eval_affMotion g x, eval_affMotion h x]
  exact affine_eq_of_motionLinear_eq (B d) (B_symm d) (rot_preserves g) (B_denom _) he x.ofLp

/-- Incidence equivalence on every unit cloud in a common open chart. -/
theorem liftMotion_matches {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (g : AffMotion d) {p : E (d+1) × E (d+1)} (h : p∈P×ˢP) :
    liftMotion R g p.1 = p.2 ↔ g (src R p) = dst R p := by
  rw [← (frameSplit R).injective.eq_iff, split_liftMotion]
  have hc := compact_graph_iff (B d) (B_symm d) (rot g) (g 0).ofLp (rot_preserves g) (B_denom _)
    (label_null hp R h) (hg.pair _ (Finset.mem_product.mp h).1 _ (Finset.mem_product.mp h).2)
  change (motionLinear (B d) (rot g) (g 0).ofLp (label R p).1 = (label R p).2) ↔ _
  rw [hc, ← (WithLp.ofLp_injective 2).eq_iff, eval_affMotion g (src R p)]
  exact eq_comm

/-- Realize a norm-preserving affine formula on untwisted tuples by a genuine
Euclidean-space affine isometry equivalence. -/
theorem exists_affine_of_raw (L : V d →ₗ[ℝ] V d) (t : V d)
    (h : ∀ x, B d (L x) (L x) = B d x x) :
    ∃ g : AffMotion d, (g 0).ofLp=t ∧ ∀ x, rot g x=L x := by
  have hn x : ‖(WithLp.toLp 2 (L x) : E d)‖ = ‖(WithLp.toLp 2 x : E d)‖ := by
    have hq := h x
    rw [B_norm_sq, B_norm_sq] at hq
    nlinarith [norm_nonneg (WithLp.toLp 2 (L x) : E d), norm_nonneg (WithLp.toLp 2 x : E d)]
  have hi : Function.Injective L := by
    intro x y he
    have hz := hn (x-y)
    rw [map_sub,he,sub_self] at hz
    have h0 : (WithLp.toLp 2 (x-y) : E d) = 0 := norm_eq_zero.mp (by simpa using hz.symm)
    exact sub_eq_zero.mp (congrArg WithLp.ofLp h0)
  let e := WithLp.linearEquiv 2 ℝ (V d)
  let m : E d ≃ₗ[ℝ] E d := (e.trans (.ofInjectiveEndo L hi)).trans e.symm
  let O : E d ≃ₗᵢ[ℝ] E d := ⟨m,fun x => hn x.ofLp⟩
  let g := O.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ (E d) (WithLp.toLp 2 t))
  have he x : (g (WithLp.toLp 2 x)).ofLp = L x + t := by
    change t + L x = _
    exact add_comm t (L x)
  have hz : (g 0).ofLp = t := by simpa using he 0
  refine ⟨g,hz,fun x => ?_⟩
  have hh := he x
  rw [eval_affMotion g (WithLp.toLp 2 x), hz] at hh
  exact add_right_cancel hh

/-- Relative homogeneous coordinates of a spherical orthogonal motion. -/
noncomputable def block (R H : Frame d) : HomSite d ≃ₗ[ℝ] HomSite d :=
  ((frameSplit R).symm.trans H.toLinearEquiv).trans (frameSplit R)

@[simp] theorem block_split (R H : Frame d) (x : E (d+1)) :
    block R H (frameSplit R x) = frameSplit R (H x) := by simp [block]

@[simp] theorem block_dot (R H : Frame d) (x y : HomSite d) :
    dot (B d) (block R H x) (block R H y) = dot (B d) x y := by
  obtain ⟨u,rfl⟩ := (frameSplit R).surjective x
  obtain ⟨v,rfl⟩ := (frameSplit R).surjective y
  rw [block_split,block_split,dot_frame,dot_frame,H.inner_map_map]

/-- The compact motion is regular in this real Witt chart. -/
def Admissible (R H : Frame d) : Prop := 1 + (block R H ((1:ℝ),(0:V d))).1 ≠ 0

/-- Reverse chart: every admissible spherical motion is itself the lift of a unique
affine isometry. This global assertion does not need the matched sites to span. -/
theorem exists_unique_lift {R H : Frame d} (hR : Admissible R H) :
    ∃! g : AffMotion d, liftMotion R g = H := by
  let T := block R H
  let e0 : HomSite d := (1,0)
  let b := (T e0).1
  let v := (T e0).2
  let σ := (LinearMap.fst ℝ ℝ (V d)).comp (T.toLinearMap.comp (LinearMap.inr ℝ ℝ (V d)))
  let A := (LinearMap.snd ℝ ℝ (V d)).comp (T.toLinearMap.comp (LinearMap.inr ℝ ℝ (V d)))
  have hhead (a : ℝ) (x : V d) : (T (a,x)).1 = a*b + σ x := by
    have h : (a,x) = a•e0+(0,x) := by simp [e0]
    rw [h, map_add, map_smul]; rfl
  have htail (a : ℝ) (x : V d) : (T (a,x)).2 = a•v + A x := by
    have h : (a,x) = a•e0+(0,x) := by simp [e0]
    rw [h, map_add, map_smul]; rfl
  have hb : 1+b ≠ 0 := hR
  let c := fun x : V d => (1-σ x)/(1+b)
  let siteAt := fun x : V d => (c x,x)
  let z := fun x : V d => (siteAt x,T (siteAt x))
  let t := (1+b)⁻¹ • v
  let O := A-σ.smulRight t
  have hw x : weight (z x) = 1 := by
    change c x + (T (c x,x)).1 = 1
    rw [hhead]; dsimp only [c]; field_simp [hb]; ring
  have hc x : chart (z x) = (x,O x+t) := by
    simp only [chart,hw,inv_one,one_smul]
    refine Prod.ext ?_ ?_
    · rfl
    change (T (c x,x)).2 = A x - σ x • t + t
    rw [htail]; dsimp only [c,t]
    simp only [div_eq_mul_inv, mul_smul, sub_smul, one_smul]; abel
  have hn x y : compactPair (B d) (z x) (z y) = 0 := by
    change dot _ (siteAt x) (siteAt y) - dot _ (T _) (T _) = 0
    rw [show dot (B d) (T (siteAt x)) (T (siteAt y)) = _ from block_dot R H _ _]; exact sub_self _
  have hnorm (x : V d) : B d (O x) (O x) = B d x x := by
    have hh := (compactPair_zero_iff_flatQuad_sub (B d) (B_symm d) (hn x x) (hn 0 0)
      (by simp [hw]) (by simp [hw])).mp (hn x 0)
    rwa [hc x, hc 0, flatQuad, Prod.fst_sub, Prod.snd_sub, map_zero, zero_add, sub_zero,
      add_sub_cancel_right, sub_eq_zero, eq_comm] at hh
  obtain ⟨g,hg0,hg⟩ := exists_affine_of_raw O t hnorm
  have hz x : motionLinear (B d) (rot g) (g 0).ofLp (siteAt x) = T (siteAt x) := by
    apply (compact_graph_iff (B d) (B_symm d) (rot g) (g 0).ofLp (rot_preserves g) (B_denom _)
      (p := z x) (hn x x) (by simp [hw])).mpr
    rw [hc,hg0]; simp only [hg]
  -- The entire weight-one slice spans the compact source space.
  have he0 : motionLinear (B d) (rot g) (g 0).ofLp e0 = T e0 := by
    have hx : siteAt 0 = (1+b)⁻¹ • e0 := by simp [siteAt,c,e0]
    have he := hz 0
    rw [hx, map_smul,map_smul] at he
    exact (smul_right_injective _ (inv_ne_zero hb)) he
  have hall (w : HomSite d) : motionLinear (B d) (rot g) (g 0).ofLp w = T w := by
    have h : w = siteAt w.2 + (w.1-c w.2) • e0 := by ext <;> simp [siteAt,e0]
    rw [h,map_add,map_add,map_smul,map_smul,he0,hz]
  have hH : liftMotion R g = H := by
    ext x : 1
    apply (frameSplit R).injective
    exact (split_liftMotion R g x).trans ((hall _).trans (block_split R H x))
  exact ⟨g,hH,fun _ he => liftMotion_injective R (he.trans hH.symm)⟩
/-- Excluded motions here have zero chart weight on **every** match, and so can be discarded
without any finiteness or dimension assumption on the set of relevant motions. -/
theorem weight_zero_of_not_admissible {R H : Frame d} (h : ¬ Admissible R H) (x : E (d+1)) :
    weight (label R (x,H x)) = 0 := by
  let u : HomSite d := (1,0)
  have hh : (block R H u).1 = -1 := by
    change ¬ (1+(block R H u).1 ≠ 0) at h; push Not at h; linarith
  have hv : (block R H u).2 = 0 := by
    have hn := block_dot R H u u
    change (block R H u).1 * (block R H u).1 + B d (block R H u).2 (block R H u).2 = 1*1+B d 0 0 at hn
    rw [hh,B_norm_sq] at hn
    simpa using hn
  have he := block_dot R H u (frameSplit R x)
  rw [block_split] at he
  simp only [dot,hh,hv,map_zero,LinearMap.zero_apply, add_zero,neg_one_mul] at he
  change -(frameSplit R (H x)).1 = 1*(frameSplit R x).1+B d 0 (frameSplit R x).2 at he
  change (frameSplit R x).1 + (frameSplit R (H x)).1 = 0
  simp only [map_zero, LinearMap.zero_apply, add_zero, one_mul] at he
  linarith

theorem admissible_of_match {P : Finset (E (d+1))} {R H : Frame d} (hR : Good R P)
    {x y : E (d+1)} (hx : x∈P) (hy : y∈P) (he : H x = y) : Admissible R H := by
  by_contra h
  exact hR.pair x hx y hy (he ▸ weight_zero_of_not_admissible h x)
/-- Anchor a linear isometry on difference vectors at the given chart pair. -/
noncomputable def anchor (R : Frame d) (p : E (d+1) × E (d+1)) (O : E d ≃ₗᵢ[ℝ] E d) : AffMotion d :=
  O.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ (E d) (dst R p - O (src R p)))

theorem anchor_incident (R : Frame d) (p q : E (d+1) × E (d+1)) (O : E d ≃ₗᵢ[ℝ] E d) :
    anchor R p O (src R q) = dst R q ↔ dst R q-dst R p = O (src R q-src R p) := by
  change dst R p - O (src R p) + O (src R q) = dst R q ↔ _
  rw [map_sub]; constructor <;> intro h
  · rw [← h]; abel
  · have := sub_eq_iff_eq_add.mp h; rw [this]; abel

/-- A stationary orthogonal direction graph, through a charted red match, gives ONE
physical spherical graph through the red and every associated blue pair. -/
theorem lift_anchor_matches {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (O : E d ≃ₗᵢ[ℝ] E d) {p : E (d+1) × E (d+1)} (ha : p ∈ P×ˢP) :
    let H := liftMotion R (anchor R p O)
    H p.1 = p.2 ∧ ∀ q∈P×ˢP, H q.1 = q.2 ↔ dst R q-dst R p = O (src R q-src R p) := by
  dsimp only
  refine ⟨(liftMotion_matches hp hg _ ha).mpr ((anchor_incident _ _ _ _).mpr (by simp)), ?_⟩
  intro q hq
  exact (liftMotion_matches hp hg _ hq).trans (anchor_incident _ _ _ _)

/-- The physical subset matched by the spherical motion. -/
noncomputable def sphereBag (H : Frame d) (Z : Finset (E (d+1) × E (d+1))) :=
  Z.filter fun p => H p.1 = p.2

/-- Charted labels need not form a Cartesian product; arbitrary tagged subsets work. -/
noncomputable def wittBag (R : Frame d) (g : AffMotion d) (Z : Finset (E (d+1) × E (d+1))) :=
  Z.filter fun p => g (src R p) = dst R p

theorem bags_eq {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (g : AffMotion d) (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ P×ˢP) :
    sphereBag (liftMotion R g) Z = wittBag R g Z := by
  ext p; simp only [sphereBag,wittBag, Finset.mem_filter]
  exact and_congr_right fun hp' => liftMotion_matches hp hg g (hZ hp')

/-- Any finite family of spherical motions with at least one match per motion has an
injective representation by affine motions, exactly preserving every match subbag.
This can transfer local rich-motion estimates to the original spherical label count. -/
theorem realize_motion_family {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (G : Finset (Frame d)) (hG : ∀ H∈G, ∃ x∈P, H x ∈ P) :
    ∃ f : G → AffMotion d, Function.Injective f ∧
      ∀ H : G, liftMotion R (f H) = H.1 ∧ ∀ Z ⊆ P×ˢP, wittBag R (f H) Z = sphereBag H.1 Z := by
  classical
  have h (H : G) : ∃ g : AffMotion d, liftMotion R g = H.1 := by
    obtain ⟨x,hx,hm⟩ := hG _ H.2
    exact (exists_unique_lift (admissible_of_match hg hx hm rfl)).exists
  choose f hf using h
  refine ⟨f,fun i j hij => Subtype.ext ((hf i).symm.trans ((congrArg (liftMotion R) hij).trans (hf j))), fun H => ⟨hf H,?_⟩⟩
  intro Z hZ
  simpa [hf H] using (bags_eq hp hg (f H) Z hZ).symm

/-- Transfer the complete sum of any statistic of local match cardinalities. Empty bags may
be present in the family. The *same* affine family works for all source/target subfamilies,
powers, and thresholds. -/
theorem sum_over_motion_families {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d}
    (hg : Good R P) (G : Finset (Frame d)) : ∃ U : Finset (AffMotion d),
      ∀ Z ⊆ P×ˢP, ∀ (F : ℕ → ℝ), F 0=0 → ∑ H ∈ G, F (sphereBag H Z).card =
        ∑ g∈U, F (wittBag R g Z).card := by
  classical
  let T := G.filter fun H => ∃ x∈P, H x ∈ P
  obtain ⟨f,hi,hf⟩ := realize_motion_family hp hg T (fun _ h => (Finset.mem_filter.mp h).2)
  use Finset.univ.image f
  intro Z hZ F hF
  rw [Finset.sum_image hi.injOn]
  simp only [fun i : T => (hf i).2 Z hZ]
  rw [Finset.sum_coe_sort T (fun H => F (sphereBag H Z).card)]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _) _ _
  · intro H h
    have hno : ¬ ∃ x∈P, H x ∈ P := fun hh => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h).1,hh⟩)
    have hem : sphereBag H Z = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have heq := Finset.mem_filter.mp hz
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hZ heq.1)
      exact hno ⟨z.1,ha,heq.2.symm ▸ hb⟩
    simp [hem,hF]
  · intro _ _; rfl
end Erdos1083.SphericalCoordinates
