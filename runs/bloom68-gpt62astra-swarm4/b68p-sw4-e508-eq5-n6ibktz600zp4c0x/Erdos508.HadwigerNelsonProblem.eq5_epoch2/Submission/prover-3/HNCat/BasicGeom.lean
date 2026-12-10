import Submission.HNCat.Base

/-!
# Geometric consequences of the open model

`part` is the actual open pin set; it need not equal the interior of its closure.
All distances here are Euclidean distances on `ℂ`.
-/

namespace HNCat

open Set Filter Topology

variable {M : OpenModel} {i j k : Digit} {p q : ℂ}

theorem isClosed_supp (M : OpenModel) (i : Digit) : IsClosed (supp M i) := isClosed_closure

theorem col_mem_allowed (M : OpenModel) (x : ℂ) : M.col x ∈ allowed M x := M.in_support x

/-- The union of the unit circles centered in an open set is open. -/
theorem isOpen_unitNeighbors {U : Set ℂ} (hU : IsOpen U) :
    IsOpen {y | ∃ x ∈ U, dist x y = 1} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro y ⟨x, hx, hxy⟩
  have hc : Continuous (fun z : ℂ => x + (z - y)) := by fun_prop
  have ht := (hc.tendsto y).eventually (hU.mem_nhds (show x + (y - y) ∈ U by simpa))
  filter_upwards [ht] with z hz
  refine ⟨x + (z - y), hz, ?_⟩
  calc dist (x + (z - y)) z = dist (x + (z - y)) (y + (z - y)) := by congr 1; abel
    _ = 1 := (dist_add_right _ _ _).trans hxy

/-- A point at distance one from an open pin is not even in its closed support. -/
theorem unit_exclusion (hp : p ∈ M.part i) (hd : dist p q = 1) : q ∉ supp M i := by
  intro hq
  have hN := (isOpen_unitNeighbors (M.isOpen_part i)).mem_nhds (show
    q ∈ {y | ∃ x ∈ M.part i, dist x y = 1} from ⟨p, hp, hd⟩)
  obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := mem_closure_iff_nhds.mp hq _ hN
  exact M.proper hxy ((M.pin hx).trans (M.pin hy).symm)

/-- The same exclusion with the regularized open color `interior (supp M i)`. -/
theorem unit_exclusion_interior (hp : p ∈ interior (supp M i)) (hd : dist p q = 1) :
    q ∉ supp M i := by
  intro hq
  have hN := (isOpen_unitNeighbors (U := interior (supp M i)) isOpen_interior).mem_nhds (show
    q ∈ {y | ∃ x ∈ interior (supp M i), dist x y = 1} from ⟨p, hp, hd⟩)
  obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := mem_closure_iff_nhds.mp hq _ hN
  exact unit_exclusion hy ((dist_comm y x).trans hxy) (interior_subset hx)

/-- A preconnected subset of a single support strictly straddling the circle about `y`
excludes its digit at `y` (and hence, by closedness, in a neighborhood of `y`). -/
theorem strict_crossing {C : Set ℂ} (hC : IsPreconnected C) (hsub : C ⊆ supp M i)
    {a b y : ℂ} (ha : a ∈ C) (hb : b ∈ C) (hlt : dist a y < 1) (hgt : 1 < dist b y) :
    y ∉ supp M i := by
  intro hy
  have hnear : ∀ᶠ z in 𝓝 y, dist a z < 1 :=
    (continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const hlt
  have hfar : ∀ᶠ z in 𝓝 y, 1 < dist b z :=
    continuousAt_const.eventually_lt (continuous_const.dist continuous_id).continuousAt hgt
  obtain ⟨z, hz, hz₁, hz₂⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (hnear.and hfar)).exists
  obtain ⟨w, hw, hwz⟩ := hC.intermediate_value ha hb
    (f := fun c => dist c z) (continuous_id.dist continuous_const).continuousOn ⟨hz₁.le, hz₂.le⟩
  exact unit_exclusion hz ((dist_comm z w).trans hwz) (hsub hw)

theorem dist_le_one_of_preconnected_supp {C : Set ℂ} (hC : IsPreconnected C)
    (hsub : C ⊆ supp M i) {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) : dist a b ≤ 1 := by
  by_contra! h
  exact strict_crossing hC hsub ha hb (y := a) (by simp) (by rwa [dist_comm]) (hsub ha)

theorem diam_preconnected_supp_le_one {C : Set ℂ} (hC : IsPreconnected C)
    (hsub : C ⊆ supp M i) : Metric.diam C ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun _ hx _ hy =>
    dist_le_one_of_preconnected_supp hC hsub hx hy

/-- In particular this also holds for the ambient-set version of a support component. -/
theorem component_diam_le_one (M : OpenModel) (i : Digit) (x : ℂ) :
    Metric.diam (connectedComponentIn (supp M i) x) ≤ 1 :=
  diam_preconnected_supp_le_one isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)

/-! ## Four short-chord steps in an arbitrary open set -/

/-- In the coordinate system where a forward step is close to `1`, `face t` and
`face (-t)` are the endpoints of a vertical chord of the unit circle. -/
private noncomputable def face (t : ℝ) : ℂ :=
  (Real.sqrt (1 - t ^ 2) : ℂ) + (t : ℂ) * Complex.I

private noncomputable def chord (t : ℝ) : ℂ := ((2 * t : ℝ) : ℂ) * Complex.I

@[fun_prop] private theorem continuous_face : Continuous face := by unfold face; fun_prop
@[fun_prop] private theorem continuous_chord : Continuous chord := by unfold chord; fun_prop

@[simp] private theorem face_zero : face 0 = 1 := by simp [face]
@[simp] private theorem chord_zero : chord 0 = 0 := by simp [chord]

private theorem norm_face {t : ℝ} (ht : t ^ 2 ≤ 1) : ‖face t‖ = 1 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ht)
  have h : ‖face t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [face, Complex.mul_re, Complex.mul_im]
    nlinarith
  nlinarith [norm_nonneg (face t)]

private theorem face_sub_chord (t : ℝ) : face t - chord t = face (-t) := by
  simp [face, chord]
  ring

/-- Normalized four-step chart. Use the chords in directions `I` and `(face t)*I`.
Their two signed half-lengths are real linear coordinates because `0 < t`. -/
private theorem four_steps_zero_one {U : Set ℂ} (hU : IsOpen U) (h0 : 0 ∈ U) (h1 : 1 ∈ U) :
    ∀ᶠ x in 𝓝 (0 : ℂ), x ∈ U ∧ ∃ u ∈ U, ∃ v ∈ U, ∃ w ∈ U,
      dist 0 u = 1 ∧ dist u v = 1 ∧ dist v w = 1 ∧ dist w x = 1 := by
  have hf : ∀ᶠ t : ℝ in 𝓝 0, face t ∈ U :=
    (continuous_face.tendsto 0).eventually (hU.mem_nhds (by simpa))
  have hs : ∀ᶠ t : ℝ in 𝓝 0, t ^ 2 < 1 :=
    (continuous_id.pow 2).continuousAt.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨t, ht, htU, ht1⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually (hf.and hs)).exists
  let s := face t
  have hsi : s.im = t := by simp [s, face]
  have hsn : ‖s‖ = 1 := norm_face ht1.le
  let b (x : ℂ) : ℝ := -x.re / (2*t)
  let a (x : ℂ) : ℝ := x.im / 2 - s.re * b x
  have hb : Continuous b := by dsimp [b]; fun_prop
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb0 : b 0 = 0 := by simp [b]
  have ha0 : a 0 = 0 := by simp [a, hb0]
  have hdec (x : ℂ) : chord (a x) + s * chord (b x) = x := by
    apply Complex.ext
    · simp [chord, Complex.mul_re, Complex.mul_im, hsi]
      dsimp [b]
      field_simp [ht.ne']
    · simp [chord, Complex.mul_re, Complex.mul_im, a]; ring
  have hmem {f : ℂ → ℂ} (hc : Continuous f) (hx : f 0 ∈ U) : ∀ᶠ x in 𝓝 0, f x ∈ U :=
    (hc.tendsto 0).eventually (hU.mem_nhds hx)
  have hsmall {f : ℂ → ℝ} (hc : Continuous f) (hx : f 0 = 0) : ∀ᶠ x in 𝓝 0, f x ^ 2 < 1 :=
    (hc.pow 2).continuousAt.eventually_lt continuousAt_const (by simp [hx])
  filter_upwards [hU.mem_nhds h0, hsmall ha ha0, hsmall hb hb0,
    hmem (continuous_face.comp ha) (by simpa [ha0]),
    hmem (continuous_chord.comp ha) (by simpa [ha0]),
    hmem (f := fun x => chord (a x) + s * face (b x)) (by fun_prop) (by simpa [ha0, hb0] using htU)]
    with x hx hax hbx hu hv hw
  refine ⟨hx, face (a x), hu, chord (a x), hv, chord (a x) + s * face (b x), hw, ?_, ?_, ?_, ?_⟩
  · simpa using norm_face hax.le
  · rw [dist_eq_norm, face_sub_chord, norm_face (by simpa using hax.le)]
  · simp [dist_eq_norm, hsn, norm_face hbx.le]
  · conv_lhs => rhs; rw [← hdec x]
    rw [dist_add_left, dist_eq_norm, ← mul_sub, face_sub_chord, norm_mul, hsn,
      norm_face (by simpa using hbx.le), one_mul]

/-- In an arbitrary open `W`, if `p` has a unit neighbor in `W`, *every* point
sufficiently close to `p` is reached by a walk of four unit edges, all in `W`. -/
theorem eventually_four_unit_steps {W : Set ℂ} (hW : IsOpen W) (hp : p ∈ W) (hq : q ∈ W)
    (hd : dist p q = 1) : ∀ᶠ x in 𝓝 p, x ∈ W ∧ ∃ u ∈ W, ∃ v ∈ W, ∃ w ∈ W,
      dist p u = 1 ∧ dist u v = 1 ∧ dist v w = 1 ∧ dist w x = 1 := by
  let d := q - p
  have hdn : ‖d‖ = 1 := by simpa [d, ← dist_eq_norm, dist_comm] using hd
  have hd0 : d ≠ 0 := by intro e; simp [e] at hdn
  let F (z : ℂ) := p + d*z
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hF0 : F 0 = p := by simp [F]
  have hF1 : F 1 = q := by simp [F, d]
  have hFd (z w : ℂ) : dist (F z) (F w) = dist z w := by
    change dist (p + d*z) (p + d*w) = _
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hdn, one_mul]
  have h4 := four_steps_zero_one (hW.preimage hF) (by simpa [hF0] using hp)
    (by simpa [hF1] using hq)
  let G (z : ℂ) := (z - p) / d
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hG0 : G p = 0 := by simp [G]
  have hFG (x : ℂ) : F (G x) = x := by
    change p + d * ((x-p)/d) = x
    field_simp; ring
  have ht : Tendsto G (𝓝 p) (𝓝 0) := hG0 ▸ hG.tendsto p
  filter_upwards [ht.eventually h4] with x hx
  obtain ⟨hx, u, hu, v, hv, w, hw, e₁, e₂, e₃, e₄⟩ := hx
  refine ⟨hFG x ▸ hx, F u, hu, F v, hv, F w, hw, ?_, (hFd _ _).trans e₂, (hFd _ _).trans e₃, ?_⟩
  · rw [← hF0, hFd]; exact e₁
  · rw [← hFG x, hFd]; exact e₄

/-! ## Binary open patches and pure pairs -/

private theorem binary_two_step {W : Set ℂ} (hbin : ∀ x ∈ W, M.col x ∈ ({i,j} : Set Digit))
    {x y z : ℂ} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (hxy : dist x y = 1)
    (hyz : dist y z = 1) : M.col x = M.col z := by
  have hx' := hbin _ hx
  have hy' := hbin _ hy
  have hz' := hbin _ hz
  have hn := M.proper hxy
  have hn' := M.proper hyz
  simp only [mem_insert_iff, mem_singleton_iff] at hx' hy' hz'
  grind

/-- On an open binary patch, every site with a unit neighbor in the patch has a
monochromatic *ambient* neighborhood. No measurability or continuity of `col` is assumed. -/
theorem binary_active_locally_monochrome {W : Set ℂ} (hW : IsOpen W)
    (hbin : ∀ x ∈ W, M.col x ∈ ({i,j} : Set Digit)) (hp : p ∈ W) (hq : q ∈ W)
    (hd : dist p q = 1) : ∀ᶠ x in 𝓝 p, M.col x = M.col p := by
  filter_upwards [eventually_four_unit_steps hW hp hq hd] with x hx
  obtain ⟨hx, u, hu, v, hv, w, hw, e₁, e₂, e₃, e₄⟩ := hx
  exact ((binary_two_step hbin hp hu hv e₁ e₂).trans (binary_two_step hbin hv hw hx e₃ e₄)).symm

/-- Finite closed lists are upper semicontinuous (for arbitrary digit restrictions). -/
theorem isOpen_allowed_subset (M : OpenModel) (D : Set Digit) : IsOpen {x | allowed M x ⊆ D} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have h : ∀ᶠ y in 𝓝 x, ∀ d : Digit, d ∈ allowed M y → d ∈ D := by
    rw [Filter.eventually_all]
    intro d
    by_cases hd : d ∈ D
    · exact Eventually.of_forall fun _ _ => hd
    · have hx' : x ∈ (supp M d)ᶜ := fun he => hd (hx he)
      filter_upwards [(isClosed_supp M d).isOpen_compl.mem_nhds hx'] with y hy
      exact fun he => (hy he).elim
  filter_upwards [h] with y hy
  exact fun _ => hy _

/-- Every open color accumulating at a locally monochrome point has its local digit. -/
theorem allowed_eq_singleton_of_locally_monochrome (h : ∀ᶠ x in 𝓝 p, M.col x = M.col p) :
    allowed M p = {M.col p} := by
  ext d
  constructor
  · intro hd
    obtain ⟨x, hx, he⟩ := ((mem_closure_iff_frequently.mp hd).and_eventually h).exists
    exact (M.pin hx).symm.trans he
  · rintro rfl
    exact col_mem_allowed M p

/-- A pure pair cannot see even a sublist of the same pair at unit distance. -/
theorem pure_pair_unit_exclusion (hp : allowed M p = {i,j}) (hd : dist p q = 1) :
    ¬allowed M q ⊆ {i,j} := by
  intro hq
  let W := {z | allowed M z ⊆ ({i,j} : Set Digit)}
  have hpW : p ∈ W := hp.subset
  have hbin (x) (hx : x ∈ W) := hx (col_mem_allowed M x)
  have h := binary_active_locally_monochrome (isOpen_allowed_subset M _) hbin hpW hq hd
  have he := allowed_eq_singleton_of_locally_monochrome h
  have hqcol := hq (col_mem_allowed M q)
  rw [← hp, he] at hqcol
  exact M.proper hd (mem_singleton_iff.mp hqcol).symm

/-- The exclusion persists on the entire rim of a link point, not just at a pure pair. -/
theorem link_unit_exclusion (hL : Link M p i j) (hd : dist p q = 1) :
    ¬allowed M q ⊆ {i,j} := by
  intro hq
  have hc : Continuous (fun x : ℂ => q + (x-p)) := by fun_prop
  have hN := (hc.tendsto p).eventually ((isOpen_allowed_subset M ({i,j} : Set Digit)).mem_nhds
    (show q + (p-p) ∈ {z | allowed M z ⊆ {i,j}} by simpa using hq))
  obtain ⟨x, hx, hy⟩ := ((mem_closure_iff_frequently.mp hL.2).and_eventually hN).exists
  apply pure_pair_unit_exclusion hx (q := q + (x-p)) _ hy
  calc dist x (q + (x-p)) = dist (p + (x-p)) (q + (x-p)) := by rw [add_sub_cancel]
    _ = 1 := (dist_add_right _ _ _).trans hd

/-! ## The open lune cannot be binary -/

/-- Propagate the local conclusion along any preconnected subset of the active sites. -/
theorem binary_active_preconnected_eq {W C : Set ℂ} (hW : IsOpen W)
    (hbin : ∀ x ∈ W, M.col x ∈ ({i,j} : Set Digit)) (hC : IsPreconnected C)
    (hactive : ∀ x ∈ C, x ∈ W ∧ ∃ y ∈ W, dist x y = 1) (hp : p ∈ C) (hq : q ∈ C) :
    M.col p = M.col q := by
  apply hC.constant _ hp hq
  intro x hx
  obtain ⟨hxW, y, hyW, hxy⟩ := hactive x hx
  have he := binary_active_locally_monochrome hW hbin hxW hyW hxy
  exact (continuousAt_const.congr_of_eventuallyEq he).continuousWithinAt

/-- Sites from which `a` is strictly close and `b` is strictly far. -/
def openLune (a b : ℂ) : Set ℂ := {z | dist a z < 1 ∧ 1 < dist b z}

theorem isOpen_openLune (a b : ℂ) : IsOpen (openLune a b) :=
  (isOpen_lt (continuous_const.dist continuous_id) continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.dist continuous_id))

private noncomputable def dir (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem sq_norm_unit_sub_real {u : ℂ} (hu : ‖u‖ = 1) (r : ℝ) :
    ‖u - (r : ℂ)‖ ^ 2 = 1 + r ^ 2 - 2*r*u.re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq u, hu]
  simp [Complex.mul_re]
  ring

private theorem norm_sixty_chord : ‖dir (Real.pi/3) - 1‖ = 1 := by
  have hn : ‖dir (Real.pi/3)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hre : (dir (Real.pi/3)).re = 1/2 := (Complex.exp_ofReal_mul_I_re _).trans Real.cos_pi_div_three
  have h := sq_norm_unit_sub_real hn 1
  norm_num [hre] at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg (dir (Real.pi/3) - 1)]

/-- Translate a radius-one arc slightly toward `b`, rather than shrinking its radius.
Then the whole arc of directions `[-π/3,π/3]` pointing away from `b` lies in the lune,
and shifting the angle by `π/3` still gives a unit edge. -/
theorem exists_active_arc_in_lune {a b : ℂ} (hab : a ≠ b) :
    ∃ C : Set ℂ, IsPreconnected C ∧ (∀ x ∈ C, x ∈ openLune a b ∧
      ∃ y ∈ openLune a b, dist x y = 1) ∧ ∃ x ∈ C, ∃ y ∈ C, dist x y = 1 := by
  let L := ‖a-b‖
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  let δ := min L 1 / 2
  have hδ : 0 < δ := half_pos (lt_min hL zero_lt_one)
  have hδL : δ < L := by dsimp [δ]; linarith [min_le_left L 1]
  have hδ1 : δ < 1 := by dsimp [δ]; linarith [min_le_right L 1]
  let e := (a-b) / (L : ℂ)
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have heL : e * (L : ℂ) = a-b := div_mul_cancel₀ _ hLc
  have he : ‖e‖ = 1 := by rw [show ‖e‖ = ‖a-b‖ / ‖(L:ℂ)‖ from norm_div _ _,
    Complex.norm_of_nonneg hL.le]; exact div_self hL.ne'
  let θ := Real.pi / 3
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hn (t : ℝ) : ‖dir t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hre (t : ℝ) : (dir t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have hcθ : Real.cos θ = 1/2 := Real.cos_pi_div_three
  have hstep : ‖dir θ - 1‖ = 1 := norm_sixty_chord
  let γ (t : ℝ) := a + e*(dir t - (δ:ℂ))
  have hcont : Continuous γ := by dsimp [γ, dir]; fun_prop
  have hγ (t : ℝ) (ht : t ∈ Icc (-θ) θ) : γ t ∈ openLune a b := by
    have hcos : 1/2 ≤ (dir t).re := by
      rw [hre, ← hcθ, ← Real.cos_abs t]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) _ (abs_le.mpr ht)
      dsimp [θ]; linarith [Real.pi_pos]
    constructor
    · rw [dist_comm, dist_eq_norm, show γ t - a = e*(dir t - (δ:ℂ)) by simp [γ],
        norm_mul, he, one_mul]
      apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [sq_norm_unit_sub_real (hn t)]
      nlinarith [mul_pos hδ (show 0 < 2*(dir t).re - δ by linarith)]
    · have heq : γ t - b = e * (dir t - ((δ-L : ℝ) : ℂ)) := by
        calc γ t - b = e * (L:ℂ) + e*(dir t - (δ:ℂ)) := by rw [heL]; dsimp [γ]; ring
          _ = _ := by push_cast; ring
      rw [dist_comm, dist_eq_norm, heq, norm_mul, he, one_mul]
      apply (sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp
      rw [sq_norm_unit_sub_real (hn t)]
      nlinarith [sq_nonneg (δ-L), mul_pos (sub_pos.mpr hδL) (show 0 < (dir t).re by linarith)]
  have hedge (t : ℝ) : dist (γ t) (γ (t+θ)) = 1 := by
    have hadd : dir (t+θ) = dir t * dir θ := by simp [dir, add_mul, Complex.exp_add]
    have hdif : γ (t+θ) - γ t = e*dir t*(dir θ - 1) := by dsimp [γ]; rw [hadd]; ring
    rw [dist_comm, dist_eq_norm, hdif, norm_mul, norm_mul, hstep, hn, he, one_mul, one_mul]
  refine ⟨γ '' Icc (-θ) 0, isPreconnected_Icc.image _ hcont.continuousOn, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hγ _ ⟨ht.1, ht.2.trans hθ.le⟩, γ (t+θ),
      hγ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hedge t⟩
  · refine ⟨γ (-θ), mem_image_of_mem _ ⟨le_rfl, by linarith⟩, γ 0,
      mem_image_of_mem _ ⟨by linarith, le_rfl⟩, ?_⟩
    simpa using hedge (-θ)

theorem not_binary_on_lune (M : OpenModel) (i j : Digit) {a b : ℂ} (hab : a ≠ b) :
    ¬∀ x ∈ openLune a b, M.col x ∈ ({i,j} : Set Digit) := by
  intro hbin
  obtain ⟨_, hC, hactive, _, hx, _, hy, hd⟩ := exists_active_arc_in_lune hab
  exact M.proper hd (binary_active_preconnected_eq (isOpen_openLune a b) hbin hC hactive hx hy)

/-! ## Components of three different supports -/

private theorem remaining_pair (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ u v : Digit, ∀ d : Digit, d ≠ i → d ≠ j → d ≠ k → d ∈ ({u,v} : Set Digit) := by
  let S : Finset Digit := {i,j,k}
  have hc : Sᶜ.card = 2 := by
    rw [Finset.card_compl]
    simp [S, hij, hik, hjk, Digit]
  obtain ⟨u, v, _, he⟩ := Finset.card_eq_two.mp hc
  refine ⟨u,v,fun d hi hj hk => ?_⟩
  have hd : d ∈ Sᶜ := by simp [S, hi, hj, hk]
  rw [he] at hd
  simpa using hd

/-- More generally than components, three preconnected pieces in three distinct
supports have at most one point in common. -/
theorem three_preconnected_inter_subsingleton (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {A B C : Set ℂ} (hA : IsPreconnected A) (hsA : A ⊆ supp M i)
    (hB : IsPreconnected B) (hsB : B ⊆ supp M j) (hC : IsPreconnected C) (hsC : C ⊆ supp M k) :
    (A ∩ B ∩ C).Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨u, v, huv⟩ := remaining_pair hij hik hjk
  apply not_binary_on_lune M u v hab
  intro x hx
  have hex {d : Digit} {V : Set ℂ} (hV : IsPreconnected V) (hsV : V ⊆ supp M d)
      (ha : a ∈ V) (hb : b ∈ V) : M.col x ≠ d := by
    intro he
    have hm := M.in_support x
    rw [he] at hm
    exact strict_crossing hV hsV ha hb hx.1 hx.2 hm
  exact huv _ (hex hA hsA ha.1.1 hb.1.1) (hex hB hsB ha.1.2 hb.1.2) (hex hC hsC ha.2 hb.2)

theorem three_components_inter_subsingleton (M : OpenModel) {i j k : Digit}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p q r : ℂ) :
    (connectedComponentIn (supp M i) p ∩ connectedComponentIn (supp M j) q ∩
      connectedComponentIn (supp M k) r).Subsingleton :=
  three_preconnected_inter_subsingleton hij hik hjk
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)

theorem three_supports_totallyDisconnected (M : OpenModel) {i j k : Digit}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsTotallyDisconnected (supp M i ∩ supp M j ∩ supp M k) := by
  intro C hsub hC
  have h := three_preconnected_inter_subsingleton hij hik hjk hC (fun _ hx => (hsub hx).1.1)
    hC (fun _ hx => (hsub hx).1.2) hC (fun _ hx => (hsub hx).2)
  simpa using h

/-! ## The whole triple locus, not just one fixed list -/

/-- A finite-closed-sum argument. At a point in `B \\ A`, take a relatively clopen
piece of `B` missing `A`. This piece and its complement in the union are both closed. -/
private theorem td_closed_union {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B)
    (hA : IsTotallyDisconnected A) (hB : IsTotallyDisconnected B) : IsTotallyDisconnected (A ∪ B) := by
  let : LocallyCompactSpace B := hBc.locallyCompactSpace
  let : TotallyDisconnectedSpace B := totallyDisconnectedSpace_subtype_iff.mpr hB
  intro C hsub hC
  by_cases hs : C ⊆ A
  · exact hA C hs hC
  obtain ⟨x, hx, hxa⟩ := not_subset.mp hs
  have hxb := (hsub hx).resolve_left hxa
  let f : B → X := Subtype.val
  have hN : f ⁻¹' Aᶜ ∈ 𝓝 (⟨x,hxb⟩ : B) :=
    (hAc.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxa
  obtain ⟨V, hV, hxV, hVA⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp hN
  let U := f '' V
  let T := A ∪ (f '' Vᶜ)
  have hu : IsClosed U := hBc.isClosedMap_subtype_val _ hV.isClosed
  have ht : IsClosed T := hAc.union (hBc.isClosedMap_subtype_val _ hV.compl.isClosed)
  have hdis : ∀ {z}, z ∈ U → z ∈ T → False := by
    rintro _ ⟨v, hv, rfl⟩ (hva | ⟨w, hw, he⟩)
    · exact hVA hv hva
    · exact hw ((Subtype.ext he : w = v) ▸ hv)
  have hcov : C ⊆ U ∪ T := by
    intro z hz
    rcases hsub hz with h | h
    · exact Or.inr (Or.inl h)
    · by_cases hv : (⟨z,h⟩ : B) ∈ V
      · exact Or.inl ⟨_,hv,rfl⟩
      · exact Or.inr (Or.inr ⟨_,hv,rfl⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC U T hu ht hcov
    (eq_empty_of_forall_notMem fun _ hz => hdis hz.2.1 hz.2.2) with h | h
  · apply hB C _ hC
    intro z hz
    obtain ⟨v, _, rfl⟩ := h hz
    exact v.property
  · exact (hdis (show x ∈ U from ⟨_,hxV,rfl⟩) (h hx)).elim

/-- The triple locus itself is closed and totally disconnected. -/
theorem triple_closed_totallyDisconnected (M : OpenModel) :
    IsClosed (triple M) ∧ IsTotallyDisconnected (triple M) := by
  classical
  let D := {d : Digit × Digit × Digit // d.1 ≠ d.2.1 ∧ d.1 ≠ d.2.2 ∧ d.2.1 ≠ d.2.2}
  let F (d : D) := supp M d.val.1 ∩ supp M d.val.2.1 ∩ supp M d.val.2.2
  have hc (d : D) : IsClosed (F d) := ((isClosed_supp M _).inter (isClosed_supp M _)).inter (isClosed_supp M _)
  have ht (d : D) : IsTotallyDisconnected (F d) :=
    three_supports_totallyDisconnected M d.property.1 d.property.2.1 d.property.2.2
  have he : triple M = ⋃ d, F d := by
    ext x
    constructor
    · rintro ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩
      exact mem_iUnion.mpr ⟨⟨⟨i,j,k⟩,hij,hik,hjk⟩, ⟨hi,hj⟩, hk⟩
    · intro hx
      obtain ⟨⟨⟨i,j,k⟩,hij,hik,hjk⟩,h⟩ := mem_iUnion.mp hx
      exact ⟨i,j,k,hij,hik,hjk,h.1.1,h.1.2,h.2⟩
  have hfin (s : Finset D) : IsClosed (⋃ d ∈ s, F d) ∧ IsTotallyDisconnected (⋃ d ∈ s, F d) := by
    induction s using Finset.induction_on with
    | empty => simpa using And.intro (isClosed_empty (X := ℂ)) isTotallyDisconnected_empty
    | insert d s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(hc d).union ih.1, td_closed_union (hc d) ih.1 (ht d) ih.2⟩
  rw [he]
  simpa using hfin Finset.univ

/-- In particular the triple trace in any closed (e.g. compact) window has a clopen basis. -/
theorem clopenBasis_closed_subset_triple {K : Set ℂ} (hK : IsClosed K) (hsub : K ⊆ triple M) :
    TopologicalSpace.IsTopologicalBasis {U : Set K | IsClopen U} := by
  let : LocallyCompactSpace K := hK.locallyCompactSpace
  let : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.mpr
    (fun A hA => (triple_closed_totallyDisconnected M).2 A (hA.trans hsub))
  exact loc_compact_Haus_tot_disc_of_zero_dim

/-! ## Relative regularity of lists on radius circles -/

theorem mem_triple_iff_two_lt_ncard : p ∈ triple M ↔ 2 < (allowed M p).ncard := by
  rw [two_lt_ncard_iff]
  constructor
  · rintro ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩
    exact ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
    exact ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩

/-- Remove the relative frontiers of the five closed traces. This works for *any*
continuous parametrization; in particular it does not assert ambient local constancy. -/
theorem exists_dense_open_list_trace (M : OpenModel) {X : Type*} [TopologicalSpace X]
    (f : X → ℂ) (hf : Continuous f) : ∃ G : Set X, IsOpen G ∧ Dense G ∧
      ∀ x ∈ G, ∀ᶠ y in 𝓝 x, allowed M (f y) = allowed M (f x) := by
  let F (d : Digit) := f ⁻¹' supp M d
  let V (d : Digit) := (frontier (F d))ᶜ
  have hV (d : Digit) : IsOpen (V d) := isClosed_frontier.isOpen_compl
  have hdV (d : Digit) : Dense (V d) := interior_eq_empty_iff_dense_compl.mp
    (interior_frontier ((isClosed_supp M d).preimage hf))
  refine ⟨⋂ d, V d, isOpen_iInter_of_finite hV, ?_, ?_⟩
  · rw [← sInter_range]
    exact (finite_range V).dense_sInter (forall_mem_range.mpr hV) (forall_mem_range.mpr hdV)
  · intro x hx
    have h : ∀ᶠ y in 𝓝 x, ∀ d : Digit, (y ∈ F d ↔ x ∈ F d) := by
      rw [Filter.eventually_all]
      intro d
      by_cases hxd : x ∈ F d
      · have hn := mem_interior_iff_mem_nhds.mp ((mem_interior_iff_notMem_frontier hxd).mpr
            (mem_iInter.mp hx d))
        filter_upwards [hn] with y hy using iff_of_true hy hxd
      · have hn := ((isClosed_supp M d).preimage hf).isOpen_compl.mem_nhds hxd
        filter_upwards [hn] with y hy using iff_of_false hy hxd
    filter_upwards [h] with y hy using Set.ext (fun d => hy d)

/-- No angular neighborhood on a nonzero-radius circle can be contained in the triple locus. -/
theorem not_eventually_circle_mem_triple (M : OpenModel) (o : ℂ) {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    ¬∀ᶠ s in 𝓝 t, circleMap o R s ∈ triple M := by
  intro h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h
  let m := min r Real.pi / 2
  have hm : 0 < m := half_pos (lt_min hr Real.pi_pos)
  have hmr : m < r := by dsimp [m]; linarith [min_le_left r Real.pi]
  have hmπ : m < 2*Real.pi := by dsimp [m]; linarith [min_le_right r Real.pi, Real.pi_pos]
  let C := circleMap o R '' Icc t (t+m)
  have hsub : C ⊆ triple M := by
    rintro _ ⟨u,hu,rfl⟩
    apply hball
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2]
  have hC : IsPreconnected C := isPreconnected_Icc.image _ (continuous_circleMap o R).continuousOn
  have he := (triple_closed_totallyDisconnected M).2 C hsub hC
    (mem_image_of_mem _ (left_mem_Icc.mpr (by linarith)))
    (mem_image_of_mem _ (right_mem_Icc.mpr (by linarith)))
  have hlt : |t - (t+m)| < 2*Real.pi := by simpa [abs_of_pos hm] using hmπ
  have hEq := eq_of_circleMap_eq hR hlt he
  linarith

theorem regular_circle_ncard_le_two {o : ℂ} {R t : ℝ} (hR : R ≠ 0)
    (h : ∀ᶠ s in 𝓝 t, allowed M (circleMap o R s) = allowed M (circleMap o R t)) :
    (allowed M (circleMap o R t)).ncard ≤ 2 := by
  by_contra! hgt
  apply not_eventually_circle_mem_triple M o hR t
  filter_upwards [h] with s hs
  rwa [mem_triple_iff_two_lt_ncard, hs]

/-- On every circle of positive radius there is a dense open set of real angles
where lists are locally constant along the circle and have at most two digits. -/
theorem exists_dense_open_regular_angles (M : OpenModel) (o : ℂ) {R : ℝ} (hR : R ≠ 0) :
    ∃ G : Set ℝ, IsOpen G ∧ Dense G ∧ ∀ t ∈ G,
      (∀ᶠ s in 𝓝 t, allowed M (circleMap o R s) = allowed M (circleMap o R t)) ∧
      (allowed M (circleMap o R t)).ncard ≤ 2 := by
  obtain ⟨G,hG,hd,h⟩ := exists_dense_open_list_trace M _ (continuous_circleMap o R)
  exact ⟨G,hG,hd,fun t ht => ⟨h t ht, regular_circle_ncard_le_two hR (h t ht)⟩⟩

/-! ## Transverse unit circles and two regular parents -/

open scoped RealInnerProductSpace

/-- For an arc staying locally in one support, any transverse crossing of a unit
circle rules out that support at the circle's center. The hypothesis on the tangent
is exactly nonvanishing of the derivative of squared distance, up to a factor of two. -/
theorem transverse_arc_exclusion {γ : ℝ → ℂ} {t : ℝ} {v y : ℂ} (hc : Continuous γ)
    (hv : HasDerivAt γ v t) (hs : ∀ᶠ s in 𝓝 t, γ s ∈ supp M i) (hd : dist (γ t) y = 1)
    (htrans : ⟪γ t - y, v⟫ ≠ 0) : y ∉ supp M i := by
  let f (s : ℝ) := ‖γ s - y‖ ^ 2
  have hder : deriv f t ≠ 0 := ((hv.sub_const y).norm_sq.deriv ▸ mul_ne_zero (by norm_num) htrans)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hs
  let B := Metric.ball t r
  have hn : B ∈ 𝓝 t := Metric.ball_mem_nhds t hr
  have hmin : ∃ a ∈ B, f a < f t := by
    by_contra! h
    have hm : IsLocalMin f t := mem_of_superset hn h
    exact hder hm.deriv_eq_zero
  have hmax : ∃ b ∈ B, f t < f b := by
    by_contra! h
    have hm : IsLocalMax f t := mem_of_superset hn h
    exact hder hm.deriv_eq_zero
  obtain ⟨a,ha,halt⟩ := hmin
  obtain ⟨b,hb,hbgt⟩ := hmax
  have hC : IsPreconnected (γ '' B) := (convex_ball t r).isPreconnected.image _ hc.continuousOn
  have hsub : γ '' B ⊆ supp M i := by rintro _ ⟨s,hs,rfl⟩; exact hball hs
  apply strict_crossing hC hsub (mem_image_of_mem γ ha) (mem_image_of_mem γ hb)
  · rw [← hd, dist_eq_norm, dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp halt
  · rw [← hd, dist_eq_norm, dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hbgt

private theorem nonparallel_inner_tangent {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : v ≠ u) (hnneg : v ≠ -u) : ⟪v, u*Complex.I⟫ ≠ 0 := by
  intro h
  have hu0 : u ≠ 0 := by intro he; simp [he] at hu
  have hsu : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu]; norm_num
  have hdet : v.im*u.re - v.re*u.im = 0 := by
    rw [Complex.inner] at h
    simp [Complex.mul_re, Complex.mul_im] at h
    linarith
  have him : (v/u).im = 0 := by simpa [Complex.div_im, hsu] using hdet
  have hn : ‖v/u‖ = 1 := by simp [hu, hv]
  have hre := Complex.sq_norm_sub_sq_im (v/u)
  rw [hn, him] at hre
  have hr : (v/u).re ^ 2 = 1 := by linarith
  rcases sq_eq_one_iff.mp hr with h | h
  · apply hne
    have he : v/u = 1 := Complex.ext (by simpa using h) (by simpa using him)
    simpa using (div_eq_iff hu0).mp he
  · apply hnneg
    have he : v/u = -1 := Complex.ext (by simpa using h) (by simpa using him)
    simpa using (div_eq_iff hu0).mp he

/-- A digit that persists near a parent angle is excluded at its sum with any
nonparallel second unit direction. Only the first parent needs regularity. -/
theorem regular_parent_exclusion {o v : ℂ} {t : ℝ}
    (hs : ∀ᶠ s in 𝓝 t, i ∈ allowed M (circleMap o 1 s)) (hv : ‖v‖ = 1)
    (hne : v ≠ circleMap 0 1 t) (hnneg : v ≠ -circleMap 0 1 t) :
    i ∉ allowed M (circleMap o 1 t + v) := by
  apply transverse_arc_exclusion (continuous_circleMap o 1) (hasDerivAt_circleMap o 1 t) hs
  · simpa [dist_eq_norm] using hv
  · rw [sub_add_cancel_left, inner_neg_left]
    exact neg_ne_zero.mpr (nonparallel_inner_tangent (by simp [norm_circleMap_zero]) hv hne hnneg)

/-- Two nonparallel regular parents exclude their entire union of lists, on an
*ambient neighborhood* of the sum. -/
theorem two_parent_exclusion {o : ℂ} {t s : ℝ}
    (ht : ∀ᶠ r in 𝓝 t, allowed M (circleMap o 1 r) = allowed M (circleMap o 1 t))
    (hs : ∀ᶠ r in 𝓝 s, allowed M (circleMap o 1 r) = allowed M (circleMap o 1 s))
    (hne : circleMap 0 1 t ≠ circleMap 0 1 s) (hnneg : circleMap 0 1 t ≠ -circleMap 0 1 s) :
    ∀ᶠ z in 𝓝 (o + circleMap 0 1 t + circleMap 0 1 s),
      Disjoint (allowed M z) (allowed M (circleMap o 1 t) ∪ allowed M (circleMap o 1 s)) := by
  let D := allowed M (circleMap o 1 t) ∪ allowed M (circleMap o 1 s)
  have hbase (r : ℝ) : circleMap o 1 r = o + circleMap 0 1 r := by simp [circleMap]
  have hn (r : ℝ) : ‖circleMap 0 1 r‖ = 1 := by simp [norm_circleMap_zero]
  have hx : allowed M (o + circleMap 0 1 t + circleMap 0 1 s) ⊆ Dᶜ := by
    intro d hd hor
    rcases hor with h | h
    · apply regular_parent_exclusion (i := d) _ (hn s) hne.symm (fun eq => hnneg (by rw [eq, neg_neg]))
      · rwa [hbase]
      · filter_upwards [ht] with r hr using hr.symm ▸ h
    · apply regular_parent_exclusion (i := d) _ (hn t) hne hnneg
      · rwa [hbase, add_right_comm]
      · filter_upwards [hs] with r hr using hr.symm ▸ h
  have hN := (isOpen_allowed_subset M Dᶜ).mem_nhds hx
  filter_upwards [hN] with z hz using Set.disjoint_left.mpr (fun _ h => hz h)

/-- One regular endpoint suffices for disjoint lists on a unit chord of the unit rim. -/
theorem regular_unit_chord_disjoint {o : ℂ} {t s : ℝ}
    (ht : ∀ᶠ r in 𝓝 t, allowed M (circleMap o 1 r) = allowed M (circleMap o 1 t))
    (hd : dist (circleMap o 1 t) (circleMap o 1 s) = 1) :
    Disjoint (allowed M (circleMap o 1 t)) (allowed M (circleMap o 1 s)) := by
  let u := circleMap 0 1 t
  let v := circleMap 0 1 s
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = 1 := by simp [v]
  have hbase (r : ℝ) : circleMap o 1 r = o + circleMap 0 1 r := by simp [circleMap]
  have hn : ‖v-u‖ = 1 := by rwa [hbase t, hbase s, dist_add_left, dist_comm, dist_eq_norm] at hd
  have hne : v-u ≠ u := by
    intro he
    have hvu : v = 2*u := by linear_combination he
    rw [hvu, norm_mul, hu] at hv
    norm_num at hv
  have hneg : v-u ≠ -u := by
    intro he
    have hv0 : v = 0 := by linear_combination he
    simp [hv0] at hv
  refine Set.disjoint_left.mpr fun d hd => ?_
  have h := regular_parent_exclusion (v := v-u) (i := d)
    (ht.mono fun _ he => he.symm ▸ hd) hn hne hneg
  have he : circleMap o 1 t + (v-u) = circleMap o 1 s := by
    rw [hbase t, hbase s]; dsimp [v,u]; abel
  rwa [he] at h

theorem dist_circleMap_sixty (o : ℂ) (t : ℝ) :
    dist (circleMap o 1 t) (circleMap o 1 (t+Real.pi/3)) = 1 := by
  rw [dist_comm, dist_eq_norm]
  have he : circleMap o 1 (t+Real.pi/3) - circleMap o 1 t = dir t*(dir (Real.pi/3)-1) := by
    simp [circleMap, dir, add_mul, Complex.exp_add]; ring
  rw [he, norm_mul, norm_sixty_chord, mul_one]; exact Complex.norm_exp_ofReal_mul_I t

theorem regular_sixty_disjoint {o : ℂ} {t : ℝ}
    (ht : ∀ᶠ r in 𝓝 t, allowed M (circleMap o 1 r) = allowed M (circleMap o 1 t)) :
    Disjoint (allowed M (circleMap o 1 t)) (allowed M (circleMap o 1 (t+Real.pi/3))) :=
  regular_unit_chord_disjoint ht (dist_circleMap_sixty o t)

/-- A singleton list on a link's unit rim avoids *both* endpoints of the edge. -/
theorem link_singleton_avoids (hL : Link M p i j) (hd : dist p q = 1) (hk : allowed M q = {k}) :
    k ≠ i ∧ k ≠ j := by
  have he := link_unit_exclusion hL hd
  rw [hk, singleton_subset_iff, mem_insert_iff, mem_singleton_iff, not_or] at he
  exact he

private theorem six_shift_iff {P : ℕ → Prop} (hc : P 6 ↔ P 0) :
    (∀ k : Fin 6, P (k.val+1)) ↔ ∀ k : Fin 6, P k.val := by
  constructor
  · intro h k
    cases he : k.val with
    | zero => exact hc.mp (h 5)
    | succ n => exact h ⟨n, by omega⟩
  · intro h k
    by_cases he : k.val + 1 < 6
    · exact h ⟨_,he⟩
    · rw [show k.val+1 = 6 by omega]; exact hc.mpr (h 0)

/-- All six rotates can be taken regular on a single dense open set, invariant
(in both directions) under adding 60 degrees to the angular parameter. -/
theorem exists_sixty_invariant_regular_angles (M : OpenModel) (o : ℂ) {R : ℝ} (hR : R ≠ 0) :
    ∃ G : Set ℝ, IsOpen G ∧ Dense G ∧ (∀ t, t+Real.pi/3 ∈ G ↔ t ∈ G) ∧ ∀ t ∈ G,
      (∀ᶠ s in 𝓝 t, allowed M (circleMap o R s) = allowed M (circleMap o R t)) ∧
      (allowed M (circleMap o R t)).ncard ≤ 2 := by
  let f (t : ℝ) := allowed M (circleMap o R t)
  let a := Real.pi/3
  let U := {t | ∀ᶠ s in 𝓝 t, f s = f t}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t (ht : ∀ᶠ s in 𝓝 t, f s = f t)
    filter_upwards [ht, ht.eventually_nhds] with y hy he
    change ∀ᶠ s in 𝓝 y, f s = f y
    simpa [hy] using he
  have hD : Dense U := by
    obtain ⟨V,_,hd,hh⟩ := exists_dense_open_list_trace M _ (continuous_circleMap o R)
    exact hd.mono fun x hx => hh x hx
  have hper (t) : f (t+6*a) = f t := by
    rw [show 6*a = 2*Real.pi by dsimp [a]; ring]
    exact congrArg (allowed M) (periodic_circleMap o R t)
  have hcycle (t) : t + 6*a ∈ U ↔ t ∈ U := by
    change (∀ᶠ s in 𝓝 (t+6*a), f s = f (t+6*a)) ↔ ∀ᶠ s in 𝓝 t, f s = f t
    rw [← map_add_right_nhds, eventually_map]
    simp only [hper]
  let V (k : Fin 6) := (fun x : ℝ => x + (k.val:ℝ)*a) ⁻¹' U
  let G := ⋂ k, V k
  have hop (k : Fin 6) : IsOpen (V k) := hU.preimage (by fun_prop)
  have hdV (k : Fin 6) : Dense (V k) := hD.preimage (isOpenMap_add_right _)
  have hG (t : ℝ) : t ∈ G ↔ ∀ k : Fin 6, t + (k.val:ℝ)*a ∈ U := mem_iInter
  refine ⟨G, isOpen_iInter_of_finite hop, ?_, ?_, ?_⟩
  · dsimp only [G]; rw [← sInter_range]
    exact (finite_range V).dense_sInter (forall_mem_range.mpr hop) (forall_mem_range.mpr hdV)
  · intro t
    rw [hG, hG]
    change (∀ k : Fin 6, t+a+(k.val:ℝ)*a ∈ U) ↔ _
    have he (k : Fin 6) : t+a+(k.val:ℝ)*a = t+((k.val+1:ℕ):ℝ)*a := by push_cast; ring
    simp only [he]
    exact six_shift_iff (P := fun n => t+(n:ℝ)*a ∈ U) (by simpa using hcycle t)
  · intro t ht
    have he : t ∈ U := by simpa using (hG t).mp ht 0
    exact ⟨he, regular_circle_ncard_le_two hR he⟩

end HNCat
