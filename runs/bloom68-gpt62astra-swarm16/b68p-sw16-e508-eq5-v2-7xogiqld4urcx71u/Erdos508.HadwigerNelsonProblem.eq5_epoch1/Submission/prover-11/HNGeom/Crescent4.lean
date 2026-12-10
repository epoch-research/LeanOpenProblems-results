import Mathlib

/-! # Images of open windows under a sum of two rotations

The two summands can move independently. Their angular velocities span the plane
except when they are parallel, and those parallel configurations contain no
parameter window. At a regular configuration the real inverse function theorem
makes the image of a neighborhood a neighborhood in `ℂ`.

`interior_image_nonempty` is the basic window theorem. `exists_open_window`
refines it at a specified point, and `subset_closure_preimage` and
`dense_open_preimage_window` are its ambient-set and subtype pullback rules.
-/

noncomputable section

open Set Filter Complex
open scoped Topology ComplexConjugate

namespace RotateDense

/-- Sum of two independently rotated vectors, translated by `c`. -/
def rotateSum (a b c : ℂ) (t : ℝ × ℝ) : ℂ :=
  c + (Circle.exp t.1 : ℂ) * a + (Circle.exp t.2 : ℂ) * b

@[fun_prop] theorem continuous_rotateSum (a b c : ℂ) : Continuous (rotateSum a b c) := by
  unfold rotateSum
  simp only [Circle.coe_exp]
  fun_prop

private def rot (a : ℂ) (s : ℝ) : ℂ := (Circle.exp s : ℂ) * a

private theorem rot_ne_zero {a : ℂ} (ha : a ≠ 0) (s : ℝ) : rot a s ≠ 0 :=
  mul_ne_zero (Circle.coe_ne_zero _) ha

private theorem hasStrictDerivAt_rot (a : ℂ) (s : ℝ) :
    HasStrictDerivAt (rot a) (rot a s * I) s := by
  have h : HasStrictDerivAt (fun r : ℝ => (r : ℂ)) 1 s := by
    simpa only [ofRealCLM_apply, ofReal_one] using! ofRealCLM.hasStrictDerivAt (x := s)
  simpa only [rot, Circle.coe_exp, one_mul, mul_right_comm _ I a] using!
    ((h.mul_const I).cexp.mul_const a)

/-- The two columns of the real derivative, viewed as a linear map into `ℂ`. -/
private def columns (u v : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℝ u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    (ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem hasStrictFDerivAt_rotateSum (a b c : ℂ) (t : ℝ × ℝ) :
    HasStrictFDerivAt (rotateSum a b c) (columns (rot a t.1 * I) (rot b t.2 * I)) t := by
  have h₁ := (hasStrictDerivAt_rot a t.1).hasStrictFDerivAt.comp t hasStrictFDerivAt_fst
  have h₂ := (hasStrictDerivAt_rot b t.2).hasStrictFDerivAt.comp t hasStrictFDerivAt_snd
  exact (h₁.const_add c).fun_add h₂

/-- Solve the two real coordinate equations by Cramer's rule. -/
private theorem range_columns {u v : ℂ} (h : (u * conj v).im ≠ 0) :
    (columns u v).range = ⊤ := by
  let d := u.im * v.re - u.re * v.im
  have hd : d ≠ 0 := by
    simpa only [d, Complex.mul_im, conj_im, conj_re, mul_neg, sub_eq_add_neg,
      add_comm] using h
  apply LinearMap.range_eq_top.mpr
  intro z
  refine ⟨((z.im * v.re - z.re * v.im) / d, (u.im * z.re - u.re * z.im) / d), ?_⟩
  change ((z.im * v.re - z.re * v.im) / d) • u + ((u.im * z.re - u.re * z.im) / d) • v = z
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    field_simp [hd] <;> dsimp [d] <;> ring

/-- A rotating nonzero vector cannot stay on the real axis on any neighborhood:
if its imaginary part vanishes locally, both that part and its derivative vanish.
The latter is the real part of the vector. -/
private theorem frequently_im_rot_ne_zero {k : ℂ} (hk : k ≠ 0) (s : ℝ) :
    ∃ᶠ r in 𝓝 s, (rot k r).im ≠ 0 := by
  by_contra h
  have he : (fun r => (rot k r).im) =ᶠ[𝓝 s] fun _ => 0 := by
    change ∀ᶠ r in 𝓝 s, (rot k r).im = 0
    simpa only [not_frequently, not_ne_iff] using h
  have hD : HasDerivAt (fun r => (rot k r).im) (rot k s).re s := by
    simpa only [Function.comp_def, imCLM_apply, Complex.mul_I_im] using
      imCLM.hasFDerivAt.comp_hasDerivAt s (hasStrictDerivAt_rot k s).hasDerivAt
  have hre : (rot k s).re = 0 :=
    hD.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he)
  exact rot_ne_zero hk s (Complex.ext hre he.eq_of_nhds)

private theorem exists_regular {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U, ((rot a t.1 * I) * conj (rot b t.2 * I)).im ≠ 0 := by
  obtain ⟨⟨s, q⟩, hx⟩ := hne
  let k := a * I * conj (rot b q * I)
  have hk : k ≠ 0 := by simp [k, ha, rot_ne_zero hb]
  have hslice : ∀ᶠ r in 𝓝 s, (r, q) ∈ U :=
    (continuous_id.prodMk (continuous_const (y := q))).continuousAt (hU.mem_nhds hx)
  obtain ⟨r, hr, hrU⟩ := ((frequently_im_rot_ne_zero hk s).and_eventually hslice).exists
  exact ⟨(r, q), hrU, by simpa only [rot, k, mul_assoc] using hr⟩

/-- Every nonempty open parameter window has image with nonempty interior. -/
theorem interior_image_nonempty {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) : (interior (rotateSum a b c '' U)).Nonempty := by
  obtain ⟨t, ht, hreg⟩ := exists_regular ha hb hU hne
  refine ⟨rotateSum a b c t, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← (hasStrictFDerivAt_rotateSum a b c t).map_nhds_eq_of_surj (range_columns hreg)]
  exact image_mem_map (hU.mem_nhds ht)

/-- In *every* neighborhood of `x` one can choose an open nonempty window
whose image is open. The window accumulates at `x`; it need not contain `x`
when the two radii are aligned. -/
theorem exists_open_window {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {x : ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ x ∈ closure V ∧ IsOpen (rotateSum a b c '' V) := by
  let f := rotateSum a b c
  obtain ⟨A, hAU, hA, hxA⟩ := mem_nhds_iff.mp hU
  let O := interior (f '' A)
  let V := A ∩ f ⁻¹' O
  have hV : IsOpen V := hA.inter (isOpen_interior.preimage (continuous_rotateSum a b c))
  have him : f '' V = O := (image_inter_preimage f A O).trans (inter_eq_right.mpr interior_subset)
  have hxV : x ∈ closure V := by
    refine mem_closure_iff.mpr fun T hT hxT => ?_
    obtain ⟨z, hz⟩ := interior_image_nonempty (c := c) ha hb (hT.inter hA) ⟨x, hxT, hxA⟩
    obtain ⟨p, hp, rfl⟩ := interior_subset hz
    exact ⟨p, hp.1, hp.2, interior_mono (image_mono inter_subset_right) hz⟩
  refine ⟨V, inter_subset_left.trans hAU, hV, closure_nonempty_iff.mp ⟨_, hxV⟩, hxV, ?_⟩
  change IsOpen (f '' V)
  rw [him]
  exact isOpen_interior

/-- Even a critical value is approached by interior points of the image of
any prescribed parameter neighborhood. -/
theorem mem_closure_interior_image {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {x : ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 x) :
    rotateSum a b c x ∈ closure (interior (rotateSum a b c '' U)) := by
  obtain ⟨V, hVU, _, _, hxV, hO⟩ := exists_open_window (c := c) ha hb hU
  exact closure_mono (interior_maximal (image_mono hVU) hO)
    (mem_closure_image (continuous_rotateSum a b c).continuousAt hxV)

/-- Pullback of a relatively dense set to an open parameter window. In ambient
set notation `W ⊆ closure D` suffices; neither `W` nor `D` needs to be open. -/
theorem subset_closure_preimage {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {U : Set (ℝ × ℝ)} {W D : Set ℂ} (hU : IsOpen U) (hm : MapsTo (rotateSum a b c) U W)
    (hD : W ⊆ closure D) : U ⊆ closure (U ∩ rotateSum a b c ⁻¹' D) := by
  intro x hx
  refine mem_closure_iff.mpr fun T hT hxt => ?_
  obtain ⟨z, hz⟩ := interior_image_nonempty (c := c) ha hb (hT.inter hU) ⟨x, hxt, hx⟩
  have hzW : z ∈ W := hm.image_subset (image_mono inter_subset_right (interior_subset hz))
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff.mp (hD hzW) _ isOpen_interior hz
  obtain ⟨p, hp, rfl⟩ := interior_subset hy
  exact ⟨p, hp.1, hp.2, hyD⟩

/-- Subtype form of `subset_closure_preimage`: the actual preimage of a dense
set in `W` is dense in the parameter window `U`. -/
theorem dense_preimage_window {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {U : Set (ℝ × ℝ)} {W : Set ℂ} (hU : IsOpen U) (hm : MapsTo (rotateSum a b c) U W)
    {D : Set W} (hD : Dense D) : Dense (hm.restrict ⁻¹' D) := by
  have hD' : W ⊆ closure (Subtype.val '' D) := fun z hz => closure_subtype.mp (hD ⟨z, hz⟩)
  intro x
  apply closure_subtype.mpr
  refine closure_mono ?_ (subset_closure_preimage ha hb hU hm hD' x.property)
  rintro t ⟨ht, w, hw, hwt⟩
  refine ⟨⟨t, ht⟩, ?_, rfl⟩
  change (⟨rotateSum a b c t, hm ht⟩ : W) ∈ D
  exact (Subtype.ext hwt : w = ⟨rotateSum a b c t, hm ht⟩) ▸ hw

/-- Dense open sets relative to `W` pull back to dense open sets relative to `U`. -/
theorem dense_open_preimage_window {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {U : Set (ℝ × ℝ)} {W : Set ℂ} (hU : IsOpen U) (hm : MapsTo (rotateSum a b c) U W)
    {D : Set W} (hD : Dense D) (ho : IsOpen D) :
    Dense (hm.restrict ⁻¹' D) ∧ IsOpen (hm.restrict ⁻¹' D) :=
  ⟨dense_preimage_window ha hb hU hm hD, ho.preimage ((continuous_rotateSum a b c).restrict hm)⟩

end RotateDense

/-! # Unit equilateral triangles along a segment in an open lune

`exists_triangle` gives the three unit-length conditions and all three vertex
memberships. The explicit witnesses are certified by `triangle_middle`,
`triangle_upper`, and `triangle_lower`, including at the breakpoints.
-/

noncomputable section

open Set
open scoped ComplexConjugate

namespace LunePath

/-- The open unit disk about `0` with the closed unit disk about `1` removed. -/
def zone : Set ℂ := {z | ‖z‖ < 1 ∧ 1 < ‖z - 1‖}

theorem isOpen_zone : IsOpen zone :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)

/-- The segment in question is the restriction to `[-1/2, 1/2]`. -/
def path (t : ℝ) : ℂ := Complex.mk (-17 / 20) t

theorem isometry_path : Isometry path :=
  fun s t => Complex.edist_of_re_eq (z := path s) (w := path t) rfl

@[fun_prop] theorem continuous_path : Continuous path := isometry_path.continuous

theorem dist_endpoints : dist (path (-1 / 2)) (path (1 / 2)) = 1 := by
  rw [isometry_path.dist_eq, Real.dist_eq]
  norm_num

theorem isPathConnected_path_image : IsPathConnected (path '' Icc (-1 / 2) (1 / 2)) :=
  ((convex_Icc _ _).isPathConnected ⟨0, by norm_num⟩).image continuous_path

theorem isConnected_path_image : IsConnected (path '' Icc (-1 / 2) (1 / 2)) :=
  isPathConnected_path_image.isConnected

/-- A triangle with specified base point `p` and displacements `d`, `e`. -/
abbrev TriangleInZone (p d e : ℂ) : Prop :=
  ‖d‖ = 1 ∧ ‖e‖ = 1 ∧ ‖d - e‖ = 1 ∧ p ∈ zone ∧ p + d ∈ zone ∧ p + e ∈ zone

def midD : ℂ := Complex.mk (√3 / 2) (1 / 2)
def midE : ℂ := Complex.mk (√3 / 2) (-(1 / 2))
def upperD : ℂ := Complex.mk (24 / 25) (7 / 25)
def upperE : ℂ := Complex.mk ((24 + 7 * √3) / 50) ((7 - 24 * √3) / 50)

@[simp] theorem conj_path (t : ℝ) : conj (path t) = path (-t) := rfl

theorem conj_mem_zone {z : ℂ} (hz : z ∈ zone) : conj z ∈ zone := by
  constructor
  · simpa only [Complex.norm_conj] using hz.1
  · rw [show conj z - 1 = conj (z - 1) by simp, Complex.norm_conj]
    exact hz.2

theorem TriangleInZone.conj {z d e : ℂ} (h : TriangleInZone z d e) :
    TriangleInZone (conj z) (conj d) (conj e) := by
  obtain ⟨hd, he, hde, hz, hzd, hze⟩ := h
  refine ⟨?_, ?_, ?_, conj_mem_zone hz, ?_, ?_⟩
  · simpa only [Complex.norm_conj] using hd
  · simpa only [Complex.norm_conj] using he
  · rwa [← map_sub, Complex.norm_conj]
  · simpa only [map_add] using conj_mem_zone hzd
  · simpa only [map_add] using conj_mem_zone hze

private theorem sqrt_three_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem sqrt_three_lo : (173 / 100 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
private theorem sqrt_three_hi : (√3 : ℝ) < 174 / 100 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

private theorem norm_one_of_coords {z : ℂ} (h : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, h, Real.sqrt_one]

/-- The box controls the norm about `0`. For the other disk, `2x < y²`
   suffices since `(x-1)² + y² = 1 + x² + y² - 2x`. -/
private theorem mem_zone_of_bounds {z : ℂ} (a b : ℝ)
    (hx : |z.re| ≤ a) (hy : |z.im| ≤ b) (hin : a ^ 2 + b ^ 2 < 1)
    (hout : 2 * z.re < z.im ^ 2) : z ∈ zone := by
  have sq_bound {x r : ℝ} (h : |x| ≤ r) : x ^ 2 ≤ r ^ 2 :=
    sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  constructor
  · apply (sq_lt_one_iff₀ (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simpa only [sq] using
      (add_le_add (sq_bound hx) (sq_bound hy)).trans_lt hin
  · apply Complex.one_lt_normSq_iff.mp
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    nlinarith only [hout, sq_nonneg z.re]

theorem path_mem_zone {t : ℝ} (ht : t ∈ Icc (-1 / 2) (1 / 2)) : path t ∈ zone := by
  apply mem_zone_of_bounds (17 / 20) (1 / 2)
  · norm_num [path]
  · change |t| ≤ 1 / 2
    exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  · norm_num
  · change 2 * (-17 / 20) < t ^ 2
    linarith only [sq_nonneg t]

theorem path_image_subset_zone : path '' Icc (-1 / 2) (1 / 2) ⊆ zone :=
  image_subset_iff.mpr fun _ ht => path_mem_zone ht

private theorem middle_tip {t : ℝ} (ht : |t| ≤ 1 / 4) : path t + midD ∈ zone := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  have hy : (1 / 4 : ℝ) ≤ t + 1 / 2 := by linarith
  apply mem_zone_of_bounds (1 / 50) (3 / 4)
  · change |(-17 / 20 + √3 / 2 : ℝ)| ≤ _
    apply abs_le.mpr
    constructor <;> linarith only [sqrt_three_lo, sqrt_three_hi]
  · change |t + 1 / 2| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · norm_num
  · change 2 * (-17 / 20 + √3 / 2) < (t + 1 / 2) ^ 2
    linarith only [sqrt_three_hi, pow_le_pow_left₀ (by norm_num) hy 2]

/-- The symmetric pair works on the closed middle interval. -/
theorem triangle_middle {t : ℝ} (ht : |t| ≤ 1 / 4) : TriangleInZone (path t) midD midE := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  have hp := path_mem_zone (t := t) ⟨by linarith, by linarith⟩
  have hE := conj_mem_zone (middle_tip (t := -t) (by simpa only [abs_neg] using ht))
  rw [map_add, conj_path, neg_neg, show conj midD = midE from rfl] at hE
  refine ⟨?_, ?_, ?_, hp, middle_tip ht, hE⟩ <;> apply norm_one_of_coords <;>
    simp only [midD, midE, Complex.sub_re, Complex.sub_im] <;> nlinarith only [sqrt_three_sq]

/-- The tilted pair works on the entire closed upper interval. -/
theorem triangle_upper {t : ℝ} (ht : t ∈ Icc (1 / 4) (1 / 2)) :
    TriangleInZone (path t) upperD upperE := by
  obtain ⟨ht₁, ht₂⟩ := ht
  have hp := path_mem_zone (t := t) ⟨by linarith, ht₂⟩
  have hD : path t + upperD ∈ zone := by
    have hy : (53 / 100 : ℝ) ≤ t + 7 / 25 := by linarith
    apply mem_zone_of_bounds (11 / 100) (39 / 50)
    · norm_num [path, upperD]
    · change |t + 7 / 25| ≤ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · norm_num
    · change 2 * (-17 / 20 + 24 / 25) < (t + 7 / 25) ^ 2
      linarith only [pow_le_pow_left₀ (by norm_num) hy 2]
  have hE : path t + upperE ∈ zone := by
    apply mem_zone_of_bounds (1 / 5) (1 / 2)
    · change |(-17 / 20 + (24 + 7 * √3) / 50 : ℝ)| ≤ _
      apply abs_le.mpr
      constructor <;> linarith only [sqrt_three_lo, sqrt_three_hi]
    · change |t + (7 - 24 * √3) / 50| ≤ _
      apply abs_le.mpr
      constructor <;> linarith only [ht₁, ht₂, sqrt_three_lo, sqrt_three_hi]
    · norm_num
    · apply lt_of_lt_of_le _ (sq_nonneg _)
      change 2 * (-17 / 20 + (24 + 7 * √3) / 50) < 0
      linarith only [sqrt_three_hi]
  refine ⟨?_, ?_, ?_, hp, hD, hE⟩ <;> apply norm_one_of_coords <;>
    simp only [upperD, upperE, Complex.sub_re, Complex.sub_im] <;> nlinarith only [sqrt_three_sq]

/-- Reflection gives the witnesses for the closed lower interval. -/
theorem triangle_lower {t : ℝ} (ht : t ∈ Icc (-1 / 2) (-1 / 4)) :
    TriangleInZone (path t) (conj upperD) (conj upperE) := by
  have hu := triangle_upper (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [conj_path, neg_neg] using hu.conj

/-- Every point of the segment belongs to a unit equilateral triangle in the lune. -/
theorem exists_triangle {t : ℝ} (ht : t ∈ Icc (-1 / 2) (1 / 2)) :
    ∃ d e : ℂ, ‖d‖ = 1 ∧ ‖e‖ = 1 ∧ ‖d - e‖ = 1 ∧
      path t ∈ zone ∧ path t + d ∈ zone ∧ path t + e ∈ zone := by
  by_cases hu : 1 / 4 < t
  · exact ⟨upperD, upperE, triangle_upper ⟨hu.le, ht.2⟩⟩
  by_cases hl : t < -1 / 4
  · exact ⟨conj upperD, conj upperE, triangle_lower ⟨ht.1, hl.le⟩⟩
  · exact ⟨midD, midE, triangle_middle (abs_le.mpr ⟨by linarith, by linarith⟩)⟩

end LunePath

/-! # Reducing two linked color components to three colors on the lune

Normalize the two shared points to `0` and `1` using the placement
`z ↦ x + (y - x) * z`. For each point in the placed lune, the unit shell
meets each preconnected set by the intermediate value theorem. Such a point
cannot belong to either of the two corresponding open colors.
-/

open Set

namespace Components

private def place (x y z : ℂ) : ℂ := x + (y - x) * z

private theorem place_zero (x y : ℂ) : place x y 0 = x := by simp [place]
private theorem place_one (x y : ℂ) : place x y 1 = y := by simp [place]

private theorem norm_place_sub_place {x y : ℂ} (hxy : ‖x - y‖ = 1) (p q : ℂ) :
    ‖place x y p - place x y q‖ = ‖p - q‖ := by
  calc
    ‖place x y p - place x y q‖ = ‖(y - x) * (p - q)‖ := by simp [place, mul_sub]
    _ = ‖p - q‖ := by rw [norm_mul, norm_sub_rev y x, hxy, one_mul]

private theorem isOpenMap_place {x y : ℂ} (hxy : ‖x - y‖ = 1) :
    IsOpenMap (place x y) := by
  have h : ‖y - x‖ = 1 := (norm_sub_rev y x).trans hxy
  have hne : y - x ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  exact (isOpenMap_add_left x).comp (Homeomorph.mulLeft₀ (y - x) hne).isOpenMap

private theorem place_straddles {x y z : ℂ} (hxy : ‖x - y‖ = 1) (hz : z ∈ LunePath.zone) :
    ‖place x y z - x‖ ≤ 1 ∧ 1 ≤ ‖place x y z - y‖ := by
  have hx := norm_place_sub_place hxy z 0
  have hy := norm_place_sub_place hxy z 1
  rw [place_zero, sub_zero] at hx
  rw [place_one] at hy
  exact ⟨hx.le.trans hz.1.le, hz.2.le.trans hy.ge⟩

/-- One endpoint may be in the closure: translate a nearby point of the color
by `p - q` to obtain the other endpoint inside the same open color. -/
private theorem avoid_closure {S : Set ℂ} (hS : IsOpen S)
    (hf : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ ≠ 1) {p q : ℂ} (hp : p ∈ S) (hq : q ∈ closure S) :
    ‖p - q‖ ≠ 1 := by
  have hW : IsOpen ((fun t : ℂ => p - q + t) ⁻¹' S) :=
    hS.preimage (continuous_const.add continuous_id)
  have hqW : p - q + q ∈ S := by simpa only [sub_add_cancel] using hp
  obtain ⟨t, htW, htS⟩ := mem_closure_iff.mp hq _ hW hqW
  simpa only [add_sub_cancel_right] using hf (p - q + t) htW t htS

private theorem excluded_of_straddle {S K : Set ℂ} (hS : IsOpen S)
    (hf : ∀ p ∈ S, ∀ q ∈ S, ‖p - q‖ ≠ 1) (hK : IsPreconnected K) (hKS : K ⊆ closure S)
    {x y p : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hnear : ‖p - x‖ ≤ 1) (hfar : 1 ≤ ‖p - y‖) :
    p ∉ S := by
  have hc : ContinuousOn (fun t : ℂ => ‖p - t‖) K :=
    (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨t, ht, heq⟩ := hK.intermediate_value hx hy hc
    (show (1 : ℝ) ∈ Icc ‖p - x‖ ‖p - y‖ from ⟨hnear, hfar⟩)
  exact fun hp => avoid_closure hS hf hp (hKS ht) heq

/-- If two distinct open colors have preconnected sets in their closures linking
both ends of a unit segment, the other three colors pull back to a dense-open
unit-avoiding coloring on `LunePath.zone`. No disjointness is required. -/
theorem exists_three_of_linked
    (O : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hf : ∀ i, ∀ p ∈ O i, ∀ q ∈ O i, ‖p - q‖ ≠ 1)
    (a b : Fin 5) (hab : a ≠ b) (x y : ℂ) (hxy : ‖x - y‖ = 1)
    (K₁ K₂ : Set ℂ) (hK₁ : IsPreconnected K₁) (hK₂ : IsPreconnected K₂)
    (hK₁a : K₁ ⊆ closure (O a)) (hK₂b : K₂ ⊆ closure (O b))
    (hx₁ : x ∈ K₁) (hy₁ : y ∈ K₁) (hx₂ : x ∈ K₂) (hy₂ : y ∈ K₂) :
    ∃ U : Fin 3 → Set ℂ, (∀ i, IsOpen (U i)) ∧ (LunePath.zone ⊆ closure (⋃ i, U i)) ∧
      (∀ i, ∀ p ∈ U i, ∀ q ∈ U i, ‖p - q‖ ≠ 1) := by
  classical
  let s : Finset (Fin 5) := ({a, b} : Finset (Fin 5))ᶜ
  have hs : s.card = 3 := by
    simp only [s, Finset.card_compl, Fintype.card_fin, Finset.card_pair hab]
  let e : Fin 3 ≃ ↥s := (Finset.equivFinOfCardEq hs).symm
  let U (j : Fin 3) : Set ℂ := place x y ⁻¹' O (e j).val
  have hc : Continuous (place x y) := continuous_const.add (continuous_const.mul continuous_id)
  refine ⟨U, fun j => (hO (e j).val).preimage hc, ?_, ?_⟩
  · have hd' := hd.preimage (isOpenMap_place hxy)
    refine (hd'.open_subset_closure_inter LunePath.isOpen_zone).trans (closure_mono ?_)
    rintro z ⟨hz, hzO⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzO
    obtain ⟨hnear, hfar⟩ := place_straddles hxy hz
    have ha := excluded_of_straddle (hO a) (hf a) hK₁ hK₁a hx₁ hy₁ hnear hfar
    have hb := excluded_of_straddle (hO b) (hf b) hK₂ hK₂b hx₂ hy₂ hnear hfar
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hib : i ≠ b := fun h => hb (h ▸ hi)
    have his : i ∈ s := by simp [s, hia, hib]
    obtain ⟨j, hj⟩ := e.surjective (⟨i, his⟩ : ↥s)
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change place x y z ∈ O (e j).val
    rw [hj]
    exact hi
  · intro j p hp q hq hpq
    exact hf (e j).val _ hp _ hq ((norm_place_sub_place hxy p q).trans hpq)

end Components

/-! # Dense open three-color rigidity for a sliding unit triangle

In an open region with three dense open hues, every point lying on a unit
equilateral triangle in that region belongs to the interior of the closure of
exactly one hue. Two successive small triangle rotations suffice: the four
terminal vertices can simultaneously be placed in the dense open patches.
Consequently the normalized unit lune, where a unit triangle can slide through
a unit-separated pair, cannot be covered densely with three such hues. -/
open Set Filter
open scoped Topology

namespace TriRigidity

private def regular (A : Set ℂ) : Set ℂ := interior (closure A)

private lemma open_avoid_closed {A : Set ℂ} (hA : IsOpen A)
    (hFree : ∀ p ∈ A, ∀ q ∈ A, ‖p-q‖ ≠ 1) {p q : ℂ}
    (hp : p ∈ A) (hq : q ∈ closure A) : ‖p-q‖ ≠ 1 := by
  let U := (fun z : ℂ => p-q+z) ⁻¹' A
  have hU : IsOpen U := hA.preimage (continuous_const.add continuous_id)
  have hqU : q ∈ U := by simpa [U] using hp
  obtain ⟨z, hz, hzA⟩ := mem_closure_iff.mp hq U hU hqU
  simpa using hFree (p-q+z) hz z hzA

private lemma regular_avoid_closed {A : Set ℂ} (hA : IsOpen A)
    (hFree : ∀ p ∈ A, ∀ q ∈ A, ‖p-q‖ ≠ 1) {p q : ℂ}
    (hp : p ∈ regular A) (hq : q ∈ closure A) : ‖q-p‖ ≠ 1 := by
  let U := (fun z : ℂ => p-q+z) ⁻¹' regular A
  have hU : IsOpen U := isOpen_interior.preimage (continuous_const.add continuous_id)
  have hqU : q ∈ U := by simpa [U] using hp
  obtain ⟨z, hz, hzA⟩ := mem_closure_iff.mp hq U hU hqU
  have H := open_avoid_closed hA hFree hzA (interior_subset (s := closure A) hz)
  rw [show z-(p-q+z) = q-p by abel] at H
  exact H

private lemma three : ∀ b c : Fin 3, b ≠ c → ∃ a, ∀ i, i≠b → i≠c → i=a := by decide

/-- A proper open unit triangle whose two other vertices have regular hues
has a unique regular hue at the third vertex. -/
private lemma fill {O : Fin 3 → Set ℂ} {W : Set ℂ}
    (hO : ∀ i, IsOpen (O i)) (hd : W ⊆ closure (⋃ i, O i))
    (hf : ∀ i, ∀ p ∈ O i, ∀ q ∈ O i, ‖p-q‖ ≠ 1) (hW : IsOpen W)
    {x y z : ℂ} (hx : x ∈ W)
    (hy : y ∈ ⋃ i, regular (O i)) (hz : z ∈ ⋃ i, regular (O i))
    (hxy : ‖x-y‖=1) (hxz : ‖x-z‖=1) (hyz : ‖y-z‖=1) :
    ∃! i, x ∈ regular (O i) := by
  obtain ⟨b, hb⟩ := mem_iUnion.mp hy
  obtain ⟨c, hc⟩ := mem_iUnion.mp hz
  have hbc : b ≠ c := by
    rintro rfl
    exact regular_avoid_closed (hO _) (hf _) hc (interior_subset hb) hyz
  have hxb : x ∉ closure (O b) := fun h => regular_avoid_closed (hO _) (hf _) hb h hxy
  have hxc : x ∉ closure (O c) := fun h => regular_avoid_closed (hO _) (hf _) hc h hxz
  obtain ⟨a, huniq⟩ := three b c hbc
  have hcover : W ⊆ ⋃ i, closure (O i) := by rwa [← closure_iUnion_of_finite]
  have hV : IsOpen (W ∩ (closure (O b))ᶜ ∩ (closure (O c))ᶜ) :=
    (hW.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl
  have hsub : W ∩ (closure (O b))ᶜ ∩ (closure (O c))ᶜ ⊆ closure (O a) := by
    intro w hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hw.1.1)
    rwa [huniq i (fun e => hw.1.2 (e ▸ hi)) (fun e => hw.2 (e ▸ hi))] at hi
  refine ⟨a, interior_maximal hsub hV ⟨⟨hx,hxb⟩,hxc⟩, ?_⟩
  intro i hi
  exact huniq i (fun e => hxb (e ▸ interior_subset hi)) (fun e => hxc (e ▸ interior_subset hi))

-- Keep the current window open and nonempty while placing one terminal in D.
private lemma refine_window {U : Set (ℝ × ℝ)} {W D : Set ℂ}
    {a b x : ℂ} (ha : a≠0) (hb : b≠0) (hU : IsOpen U) (hne : U.Nonempty)
    (hw : MapsTo (RotateDense.rotateSum a b x) U W) (hD : IsOpen D) (hd : W ⊆ closure D) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ MapsTo (RotateDense.rotateSum a b x) V D := by
  let F := RotateDense.rotateSum a b x
  let V := U ∩ F ⁻¹' D
  refine ⟨V, inter_subset_left, hU.inter (hD.preimage (RotateDense.continuous_rotateSum ..)),
    ?_, fun _ h => h.2⟩
  exact (hne.mono (RotateDense.subset_closure_preimage ha hb hU hw hd)).of_closure

private lemma tri_rot (u : Circle) (x d e : ℂ) (hd : ‖d‖=1) (he : ‖e‖=1)
    (hde : ‖d-e‖=1) : ‖x-(x+↑u*d)‖=1 ∧ ‖x-(x+↑u*e)‖=1 ∧ ‖(x+↑u*d)-(x+↑u*e)‖=1 := by
  simp [← mul_sub, hd, he, hde, Circle.norm_coe]

/-- In a dense open three-palette, each vertex of an interior unit triangle
is contained in exactly one regular open hue. -/
theorem triangle_unique {O : Fin 3 → Set ℂ} {W : Set ℂ}
    (hO : ∀ i, IsOpen (O i)) (hd : W ⊆ closure (⋃ i, O i))
    (hf : ∀ i, ∀ p ∈ O i, ∀ q ∈ O i, ‖p-q‖ ≠ 1) (hW : IsOpen W)
    {x d e : ℂ} (hx : x ∈ W) (hxd : x+d ∈ W) (hxe : x+e ∈ W)
    (hd' : ‖d‖=1) (he' : ‖e‖=1) (hde : ‖d-e‖=1) :
    ∃! i, x ∈ interior (closure (O i)) := by
  have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (hd'.trans_ne one_ne_zero)
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (he'.trans_ne one_ne_zero)
  have hde0 : d-e ≠ 0 := norm_ne_zero_iff.mp (hde.trans_ne one_ne_zero)
  have hed0 : e-d ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hde0).symm
  let F := fun a b : ℂ => RotateDense.rotateSum a b x
  have hF (a b) : Continuous (F a b) := RotateDense.continuous_rotateSum ..
  let U := (F d 0 ⁻¹' W ∩ F e 0 ⁻¹' W) ∩
    (F d (-d) ⁻¹' W ∩ F d (e-d) ⁻¹' W) ∩ (F e (-e) ⁻¹' W ∩ F e (d-e) ⁻¹' W)
  have hU : IsOpen U := (((hW.preimage (hF ..)).inter (hW.preimage (hF ..))).inter
    ((hW.preimage (hF ..)).inter (hW.preimage (hF ..)))).inter
    ((hW.preimage (hF ..)).inter (hW.preimage (hF ..)))
  have hzF (a b) : F a b (0,0) = x+a+b := by simp [F,RotateDense.rotateSum]
  have hU0 : (0,0) ∈ U := by
    simp only [U, mem_inter_iff, mem_preimage, hzF, add_zero]
    simp [hxd, hxe, hx, show x+d+(e-d)=x+e by abel, show x+e+(d-e)=x+d by abel]
  let D := ⋃ i, O i
  have hD : IsOpen D := isOpen_iUnion hO
  obtain ⟨U1, h1, ho1, hn1, hm1⟩ := refine_window (x:=x) hd0 (neg_ne_zero.mpr hd0) hU ⟨_,hU0⟩
    (fun _ (h : _ ∈ U) => h.1.2.1) hD hd
  obtain ⟨U2, h2, ho2, hn2, hm2⟩ := refine_window (x:=x) hd0 hed0 ho1 hn1
    (fun _ h => (h1 h).1.2.2) hD hd
  obtain ⟨U3, h3, ho3, hn3, hm3⟩ := refine_window (x:=x) he0 (neg_ne_zero.mpr he0) ho2 hn2
    (fun _ h => (h1 (h2 h)).2.1) hD hd
  obtain ⟨_, h4, _, ⟨t, ht⟩, hm4⟩ := refine_window (x:=x) he0 hde0 ho3 hn3
    (fun _ h => (h1 (h2 (h3 h))).2.2) hD hd
  have hrD : D ⊆ ⋃ i, regular (O i) := iUnion_mono (fun i => interior_maximal subset_closure (hO i))
  let u := Circle.exp t.1
  let v := Circle.exp t.2
  let y := x+(u:ℂ)*d
  let z := x+(u:ℂ)*e
  have h0 := h1 (h2 (h3 (h4 ht)))
  have hYW : y ∈ W := by simpa [F, RotateDense.rotateSum, y, u] using h0.1.1.1
  have hZW : z ∈ W := by simpa [F, RotateDense.rotateSum, z, u] using h0.1.1.2
  have hrev : ‖e-d‖=1 := (norm_sub_rev e d).trans hde
  have hn1 := tri_rot v y (-d) (e-d) (by simpa using hd') hrev (by rwa [show -d-(e-d)=-e by abel, norm_neg])
  have hn2 := tri_rot v z (-e) (d-e) (by simpa using he') hde (by rwa [show -e-(d-e)=-d by abel, norm_neg])
  obtain ⟨i, hi, _⟩ := fill hO hd hf hW hYW
    (hrD (hm1 (h2 (h3 (h4 ht))))) (hrD (hm2 (h3 (h4 ht)))) hn1.1 hn1.2.1 hn1.2.2
  obtain ⟨j, hj, _⟩ := fill hO hd hf hW hZW
    (hrD (hm3 (h4 ht))) (hrD (hm4 ht)) hn2.1 hn2.2.1 hn2.2.2
  obtain ⟨hxy,hxz,hyz⟩ := tri_rot u x d e hd' he' hde
  exact fill hO hd hf hW hx (mem_iUnion.mpr ⟨i,hi⟩) (mem_iUnion.mpr ⟨j,hj⟩) hxy hxz hyz

/-- No three open unit-independent sets have union dense in the unit lune. -/
theorem no_three_lune (O : Fin 3 → Set ℂ) (hO : ∀ i, IsOpen (O i))
    (hd : LunePath.zone ⊆ closure (⋃ i, O i))
    (hf : ∀ i, ∀ p ∈ O i, ∀ q ∈ O i, ‖p-q‖ ≠ 1) : False := by
  let S := LunePath.path '' Icc (-1/2) (1/2)
  have hu : ∀ z ∈ S, ∃! i, z ∈ regular (O i) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨d,e,hd',he',hde,hx,hy,hz⟩ := LunePath.exists_triangle ht
    exact triangle_unique hO hd hf LunePath.isOpen_zone hx hy hz hd' he' hde
  let p := LunePath.path (-1/2)
  let q := LunePath.path (1/2)
  have hp : p ∈ S := ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩
  have hq : q ∈ S := ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩
  obtain ⟨a, ha, _⟩ := hu p hp
  obtain ⟨b, hb, _⟩ := hu q hq
  have heq : a=b := by
    by_contra hab
    let U := regular (O a)
    let V := ⋃ j : {i // i ≠ a}, regular (O j)
    have hc : S ⊆ U ∪ V := by
      intro z hz
      obtain ⟨i, hi, _⟩ := hu z hz
      by_cases h : i = a
      · left; simpa only [h] using hi
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    have hs : IsPreconnected S := LunePath.isConnected_path_image.isPreconnected
    have hne : (S ∩ V).Nonempty := ⟨q, hq, mem_iUnion.mpr ⟨⟨b,Ne.symm hab⟩,hb⟩⟩
    obtain ⟨z, hzS, hzU, hzV⟩ := hs U V isOpen_interior (isOpen_iUnion fun _ => isOpen_interior)
      hc ⟨p, hp, ha⟩ hne
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzV
    exact i.property ((hu z hzS).unique hi hzU)
  have hpq : ‖p-q‖=1 := by simpa only [← dist_eq_norm] using LunePath.dist_endpoints
  subst b
  exact regular_avoid_closed (hO a) (hf a) hb (interior_subset ha) hpq

/-- Unit-separated common endpoints cannot lie on two connected subsets of
two distinct closed hue supports in a dense open five-palette. -/
theorem no_linked_unit (O : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (O i)) (hd : Dense (⋃ i, O i))
    (hf : ∀ i, ∀ p ∈ O i, ∀ q ∈ O i, ‖p-q‖ ≠ 1)
    {a b : Fin 5} (hab : a≠b) {x y : ℂ} (hxy : ‖x-y‖=1) {Ka Kb : Set ℂ}
    (hKa : IsPreconnected Ka) (hKb : IsPreconnected Kb)
    (hK'a : Ka ⊆ closure (O a)) (hK'b : Kb ⊆ closure (O b))
    (hxa : x ∈ Ka) (hya : y ∈ Ka) (hxb : x ∈ Kb) (hyb : y ∈ Kb) : False := by
  obtain ⟨U, hU, hdU, hfU⟩ := Components.exists_three_of_linked O hO hd hf a b hab x y hxy
    Ka Kb hKa hKb hK'a hK'b hxa hya hxb hyb
  exact no_three_lune U hU hdU hfU

end TriRigidity