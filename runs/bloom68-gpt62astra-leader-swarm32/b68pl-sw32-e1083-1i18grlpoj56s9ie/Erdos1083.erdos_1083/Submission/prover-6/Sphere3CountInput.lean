import Submission.DistanceEstimateImports

/-! # Sphere3 Count Input and its supporting estimates -/

section File_WittStereographic
/-  # The spherical-to-affine split quadric chart -/
namespace Erdos1083.WittStereographic
variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
abbrev HomPair (K E : Type*) := (K × E) × (K × E)
def weight (p : HomPair K E) : K := p.1.1 + p.2.1
noncomputable def chart (p : HomPair K E) : E × E :=
  ((weight p)⁻¹ • p.1.2, (weight p)⁻¹ • p.2.2)
variable (B : LinearMap.BilinForm K E)
def dot (p q : K × E) : K := p.1 * q.1 + B p.2 q.2
def compactPair (p q : HomPair K E) : K := dot B p.1 q.1 - dot B p.2 q.2
def flatQuad (z : E × E) : K := B z.1 z.1 - B z.2 z.2
noncomputable def lift (z : E × E) : HomPair K E :=
  (((1 - flatQuad B z) / 2, z.1), ((1 + flatQuad B z) / 2, z.2))
@[simp] theorem weight_lift (z : E × E) : weight (lift B z) = 1 := by
  simp only [weight, lift]; ring
@[simp] theorem chart_lift (z : E × E) : chart (lift B z) = z := by
  simp only [chart, weight_lift, inv_one, one_smul]
  rfl
@[simp] theorem compactPair_self_lift (z : E × E) : compactPair B (lift B z) (lift B z) = 0 := by
  simp only [compactPair, lift, dot, flatQuad]; ring
theorem lift_chart {p : HomPair K E} (hc : compactPair B p p = 0) (hw : weight p ≠ 0) :
    lift B (chart p) = (weight p)⁻¹ • p := by
  obtain ⟨⟨a, x⟩, b, y⟩ := p
  change a * a + B x x - (b * b + B y y) = 0 at hc
  change a + b ≠ 0 at hw
  apply Prod.ext <;> apply Prod.ext
  · simp only [lift, chart, flatQuad, weight, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Prod.smul_fst]
    field_simp [hw]
    linear_combination -hc
  · rfl
  · simp only [lift, chart, flatQuad, weight, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Prod.smul_fst, Prod.smul_snd]
    field_simp [hw]
    linear_combination hc
  · rfl
theorem compactPair_lift (hB : B.IsSymm) (z z' : E × E) :
    2 * compactPair B (lift B z) (lift B z') = -flatQuad B (z - z') := by
  rcases z with ⟨x,y⟩
  rcases z' with ⟨x',y'⟩
  simp only [compactPair, lift, dot, flatQuad, Prod.fst_sub, Prod.snd_sub, map_sub,
    LinearMap.sub_apply, ← hB.eq x x', ← hB.eq y y']
  ring
omit [CharZero K] in
@[simp] theorem compactPair_smul_smul (a b : K) (p q : HomPair K E) :
    compactPair B (a • p) (b • q) = (a * b) * compactPair B p q := by
  simp only [compactPair, dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_smul,
    LinearMap.smul_apply]
  ring
theorem compactPair_zero_iff_flatQuad_sub (hB : B.IsSymm) {p q : HomPair K E}
    (hp : compactPair B p p = 0) (hq : compactPair B q q = 0)
    (hpw : weight p ≠ 0) (hqw : weight q ≠ 0) :
    compactPair B p q = 0 ↔ flatQuad B (chart p - chart q) = 0 := by
  have h := compactPair_lift B hB (chart p) (chart q)
  rw [lift_chart B hp hpw, lift_chart B hq hqw, compactPair_smul_smul] at h
  constructor
  · intro hz
    rw [hz, mul_zero, mul_zero, zero_eq_neg] at h
    exact h
  · intro hz
    rw [hz, neg_zero] at h
    simpa [hpw, hqw] using h
noncomputable def angularMap (z : E × E) : HomPair K E →ₗ[K] E × E where
  toFun u := (u.1.2 - weight u • z.1, u.2.2 - weight u • z.2)
  map_add' u v := by
    have hw : weight (u + v) = weight u + weight v := by simp [weight]; abel
    ext <;> simp [hw, add_smul] <;> abel
  map_smul' c u := by
    have hw : weight (c • u) = c * weight u := by simp [weight, mul_add]
    apply Prod.ext <;> simp [hw, smul_sub, mul_smul]
@[simp] theorem angularMap_lift (z : E × E) : angularMap z (lift B z) = 0 := by
  change ((lift B z).1.2 - weight (lift B z) • z.1, (lift B z).2.2 - weight (lift B z) • z.2) = 0
  simp only [weight_lift, one_smul]
  change (z.1 - z.1, z.2 - z.2) = 0
  simp
omit [CharZero K] in
theorem angularMap_eq_smul_sub_chart (z : E × E) {p : HomPair K E} (hp : weight p ≠ 0) :
    angularMap z p = weight p • (chart p - z) := by
  apply Prod.ext <;> simp [angularMap, chart, smul_sub, smul_smul, hp]
omit [CharZero K] in
theorem angularMap_secant {p q : HomPair K E} (hp : weight p ≠ 0) (hq : weight q ≠ 0) (c : K) :
    angularMap (chart p) (q - c • p) = weight q • (chart q - chart p) := by
  rw [map_sub, map_smul, angularMap_eq_smul_sub_chart _ hp, sub_self, smul_zero, smul_zero,
    sub_zero, angularMap_eq_smul_sub_chart _ hq]
noncomputable def angularSpace (p : HomPair K E) : Submodule K (HomPair K E) where
  carrier := {u | dot B p.1 u.1 = 0 ∧ dot B p.2 u.2 = 0}
  add_mem' {u v} hu hv := by
    change dot B _ _ = 0 ∧ dot B _ _ = 0
    rcases hu with ⟨h₁,h₂⟩; rcases hv with ⟨j₁,j₂⟩
    simp only [dot, Prod.fst_add, Prod.snd_add, map_add, mul_add] at *
    constructor
    · linear_combination h₁+j₁
    · linear_combination h₂+j₂
  smul_mem' c u hu := by
    obtain ⟨h₁,h₂⟩ := hu
    change dot B _ _ = 0 ∧ dot B _ _ = 0
    simp only [dot, Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul] at *
    constructor
    · linear_combination c * h₁
    · linear_combination c * h₂
  zero_mem' := by simp [dot]
omit [CharZero K] in
private theorem compactPair_of_mem {p u : HomPair K E} (hu : u ∈ angularSpace B p) :
    compactPair B p u = 0 := by
  obtain ⟨h₁,h₂⟩ := hu
  simp [compactPair, h₁, h₂]
theorem angularMap_zero_iff {z : E × E} {u : HomPair K E} (h : compactPair B (lift B z) u = 0) :
    angularMap z u = 0 ↔ u = weight u • lift B z := by
  rcases z with ⟨x,y⟩
  rcases u with ⟨⟨a,v⟩, b,w⟩
  constructor
  · intro he
    have hv : v - (a+b) • x = 0 := congrArg Prod.fst he
    have hw : w - (a+b) • y = 0 := congrArg Prod.snd he
    replace hv := sub_eq_zero.mp hv
    replace hw := sub_eq_zero.mp hw
    subst v; subst w
    simp only [compactPair, lift, dot, flatQuad, map_smul, smul_eq_mul] at h
    apply Prod.ext <;> apply Prod.ext
    · simp only [lift, weight, flatQuad, Prod.smul_fst, smul_eq_mul]
      linear_combination h
    · rfl
    · simp only [lift, weight, flatQuad, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      linear_combination -h
    · rfl
  · intro he
    calc
      angularMap (x,y) ((a, _), b, _) = angularMap (x,y) (weight ((a, _), b, _) • lift B (x,y)) :=
        congrArg _ he
      _ = 0 := by rw [map_smul, angularMap_lift, smul_zero]
theorem angularMap_injective (z : E × E) (hp : dot B (lift B z).1 (lift B z).1 ≠ 0) :
    Function.Injective ((angularMap z).domRestrict (angularSpace B (lift B z))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have he := (angularMap_zero_iff B (compactPair_of_mem B u.property)).mp hu
  have h₀ : dot B (lift B z).1 u.1.1 = 0 := u.property.1
  rw [he] at h₀
  have h₁ : weight u.1 * dot B (lift B z).1 (lift B z).1 = 0 := by
    simpa [dot, mul_add, mul_left_comm] using h₀
  have hw : weight u.1 = 0 := (mul_eq_zero.mp h₁).resolve_right hp
  exact Subtype.ext (by simpa [hw] using he)
noncomputable def chartDerivative (z w : E × E) : HomPair K E :=
  let c := B z.1 w.1 - B z.2 w.2
  ((-c,w.1),(c,w.2))
@[simp] theorem compactPair_chartDerivative (z w : E × E) :
    compactPair B (lift B z) (chartDerivative B z w) = 0 := by
  simp only [compactPair, lift, chartDerivative, dot]; ring
omit [CharZero K] in
@[simp] theorem angularMap_chartDerivative (z w : E × E) :
    angularMap z (chartDerivative B z w) = w := by
  simp [angularMap, chartDerivative, weight]
theorem angularMap_surjective (z : E × E) (hp : dot B (lift B z).1 (lift B z).1 ≠ 0) :
    Function.Surjective ((angularMap z).domRestrict (angularSpace B (lift B z))) := by
  intro w
  let p := lift B z
  let d := chartDerivative B z w
  let c := dot B p.1 d.1 / dot B p.1 p.1
  have hd : dot B p.1 d.1 = dot B p.2 d.2 := sub_eq_zero.mp (compactPair_chartDerivative B z w)
  have hpp : dot B p.1 p.1 = dot B p.2 p.2 := sub_eq_zero.mp (compactPair_self_lift B z)
  have hsub (a b v : K × E) (k : K) : dot B a (v - k • b) = dot B a v - k * dot B a b := by
    simp [dot, smul_eq_mul]; ring
  have hc : c * dot B p.1 p.1 = dot B p.1 d.1 := div_mul_cancel₀ _ hp
  refine ⟨⟨d - c • p, ?_⟩, ?_⟩
  · change dot B p.1 (d.1 - c • p.1) = 0 ∧ dot B p.2 (d.2 - c • p.2) = 0
    rw [hsub, hsub, ← hd, ← hpp, hc, sub_self]
    exact ⟨rfl, rfl⟩
  · change angularMap z (d - c • lift B z) = w
    rw [map_sub, map_smul, angularMap_lift, smul_zero, sub_zero]
    exact angularMap_chartDerivative B z w
noncomputable def angularEquiv (z : E × E) (hp : dot B (lift B z).1 (lift B z).1 ≠ 0) :
    angularSpace B (lift B z) ≃ₗ[K] E × E :=
  LinearEquiv.ofBijective ((angularMap z).domRestrict (angularSpace B (lift B z)))
    ⟨angularMap_injective B z hp, angularMap_surjective B z hp⟩
noncomputable def motionScale (O : E ≃ₗ[K] E) (t : E) (a : K × E) : K :=
  2 * (a.1 - B (O a.2) t) / (1 + B t t)
noncomputable def motionLinear (O : E ≃ₗ[K] E) (t : E) : K × E →ₗ[K] K × E where
  toFun p := (motionScale B O t p - p.1, O p.2 + motionScale B O t p • t)
  map_add' a b := by
    have hs : motionScale B O t (a+b) = motionScale B O t a + motionScale B O t b := by
      simp [motionScale]; ring
    apply Prod.ext <;> simp [hs, add_smul] <;> abel
  map_smul' c a := by
    have hs : motionScale B O t (c • a) = c * motionScale B O t a := by
      simp [motionScale]; ring
    apply Prod.ext <;> simp [hs, smul_add, mul_smul, smul_eq_mul, mul_sub]
omit [CharZero K] in
theorem motionLinear_qf (hB : B.IsSymm) (O : E ≃ₗ[K] E) (t : E)
    (ho : ∀ x, B (O x) (O x) = B x x) (hd : 1 + B t t ≠ 0) (p : K × E) :
    dot B (motionLinear B O t p) (motionLinear B O t p) = dot B p p := by
  let c := motionScale B O t p
  have hc : c * (1 + B t t) = 2 * (p.1 - B (O p.2) t) := div_mul_cancel₀ _ hd
  change (c - p.1) * (c - p.1) + B (O p.2 + c • t) (O p.2 + c • t) = p.1 * p.1 + B p.2 p.2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ← hB.eq (O p.2) t, ho]
  linear_combination c * hc
omit [CharZero K] in
private theorem motionLinear_bijective (O : E ≃ₗ[K] E) (t : E) (hd : 1 + B t t ≠ 0) :
    Function.Bijective (motionLinear B O t) := by
  let f := motionLinear B O t
  let g := fun q : K × E =>
    let c := 2 * (q.1 + B q.2 t) / (1 + B t t)
    (c - q.1, O.symm (q.2 - c • t))
  have hl : Function.LeftInverse g f := by
    intro p
    let c := motionScale B O t p
    have hc : c * (1+B t t) = 2 * (p.1 - B (O p.2) t) := div_mul_cancel₀ _ hd
    have hs : 2 * (c - p.1 + B (O p.2 + c • t) t) / (1+B t t) = c := by
      rw [div_eq_iff hd]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination hc
    change (let d := 2 * (c - p.1 + B (O p.2 + c • t) t) / (1 + B t t);
      (d - (c - p.1), O.symm ((O p.2 + c • t) - d • t))) = p
    dsimp only
    rw [hs]
    simp
  have hr : Function.RightInverse g f := by
    intro q
    let c := 2 * (q.1 + B q.2 t) / (1 + B t t)
    have hc : c * (1 + B t t) = 2 * (q.1 + B q.2 t) := div_mul_cancel₀ _ hd
    have hs : motionScale B O t (g q) = c := by
      change 2 * (c - q.1 - B (O (O.symm (q.2 - c • t))) t) / (1+B t t) = c
      rw [O.apply_symm_apply, div_eq_iff hd]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination hc
    change (motionScale B O t (g q) - (c - q.1), O (O.symm (q.2 - c • t)) + motionScale B O t (g q) • t) = q
    simp [hs]
  exact ⟨hl.injective, hr.surjective⟩
noncomputable def motionEquiv (O : E ≃ₗ[K] E) (t : E) (hd : 1 + B t t ≠ 0) :
    (K × E) ≃ₗ[K] K × E :=
  LinearEquiv.ofBijective (motionLinear B O t) (motionLinear_bijective B O t hd)
omit [CharZero K] in
theorem chart_of_compact_graph (O : E ≃ₗ[K] E) (t : E) {p : HomPair K E} (hw : weight p ≠ 0)
    (h : motionLinear B O t p.1 = p.2) : (chart p).2 = O (chart p).1 + t := by
  let c := motionScale B O t p.1
  have hc : c - p.1.1 = p.2.1 := congrArg Prod.fst h
  have hd : c = weight p := by unfold weight; linear_combination hc
  have hy : O p.1.2 + c • t = p.2.2 := congrArg Prod.snd h
  simp [chart, ← hy, hd, smul_add, smul_smul, hw]
theorem compact_graph_lift (hB : B.IsSymm) (O : E ≃ₗ[K] E) (t : E)
    (ho : ∀ x, B (O x) (O x) = B x x) (hd : 1 + B t t ≠ 0) (x : E) :
    motionLinear B O t (lift B (x, O x + t)).1 = (lift B (x, O x + t)).2 := by
  have hs : motionScale B O t (lift B (x,O x + t)).1 = 1 := by
    simp only [motionScale, lift, flatQuad, map_add, LinearMap.add_apply, ← hB.eq (O x) t, ho]
    rw [div_eq_iff hd]
    ring
  change (motionScale B O t _ - (1-flatQuad B (x,O x + t))/2, O x + motionScale B O t _ • t) = _
  rw [hs, one_smul]
  apply Prod.ext
  · change 1 - (1-flatQuad B (x,O x + t))/2 = (1+flatQuad B (x,O x + t))/2
    ring
  · rfl
theorem compact_graph_iff (hB : B.IsSymm) (O : E ≃ₗ[K] E) (t : E)
    (ho : ∀ x, B (O x) (O x) = B x x) (hd : 1 + B t t ≠ 0)
    {p : HomPair K E} (hp : compactPair B p p = 0) (hw : weight p ≠ 0) :
    motionLinear B O t p.1 = p.2 ↔ (chart p).2 = O (chart p).1 + t := by
  refine ⟨chart_of_compact_graph B O t hw, ?_⟩
  intro h
  have hz : ((chart p).1, O (chart p).1 + t) = chart p := Prod.ext rfl h.symm
  have hh := compact_graph_lift B hB O t ho hd (chart p).1
  rw [hz, lift_chart B hp hw] at hh
  change (motionLinear B O t) ((weight p)⁻¹ • p.1) = (weight p)⁻¹ • p.2 at hh
  rw [map_smul] at hh
  have hhh := congrArg (fun a : K × E => weight p • a) hh
  simpa only [smul_smul, mul_inv_cancel₀ hw, one_smul] using hhh
omit [CharZero K] in
theorem tangent_of_equal_dot {p q : HomPair K E}
    (ha : dot B p.1 p.1 = 1) (hb : dot B p.2 p.2 = 1) (hz : compactPair B p q = 0) :
    q - dot B p.1 q.1 • p ∈ angularSpace B p := by
  have h : dot B p.1 q.1 = dot B p.2 q.2 := sub_eq_zero.mp hz
  have hh (a v : K × E) (k : K) : dot B a (v - k • a) = dot B a v - k * dot B a a := by
    simp [dot, smul_eq_mul]; ring
  change dot B p.1 (q.1 - dot B p.1 q.1 • p.1) = 0 ∧ dot B p.2 (q.2 - dot B p.1 q.1 • p.2) = 0
  simp only [hh, ha, hb, mul_one, h, sub_self, and_self]
theorem angularSpace_lift_chart {p : HomPair K E} (hc : compactPair B p p = 0) (hw : weight p ≠ 0) :
    angularSpace B (lift B (chart p)) = angularSpace B p := by
  rw [lift_chart B hc hw]
  have hh (a v : K × E) (k : K) : dot B (k • a) v = k * dot B a v := by
    simp [dot, smul_eq_mul]; ring
  ext u
  change (dot B ((weight p)⁻¹ • p.1) u.1 = 0 ∧ dot B ((weight p)⁻¹ • p.2) u.2 = 0) ↔ _
  simp only [hh, mul_eq_zero, inv_eq_zero, hw, false_or]
  rfl
end Erdos1083.WittStereographic
end File_WittStereographic

section File_SphericalCoordinates
/-  # Simultaneous Witt coordinates for an actual finite spherical cloud -/
namespace Erdos1083.SphericalCoordinates
open scoped RealInnerProductSpace BigOperators
open WittStereographic
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Frame (d : ℕ) := E (d+1) ≃ₗᵢ[ℝ] E (d+1)
variable {d : ℕ}
noncomputable def B (d : ℕ) : LinearMap.BilinForm ℝ (V d) :=
  let L := (WithLp.linearEquiv 2 ℝ (V d)).symm.toLinearMap
  LinearMap.BilinForm.comp (innerₗ (E d)) L L
@[simp] theorem B_apply (x y : V d) : B d x y = ∑ j, x j * y j := by
  change ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = _
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
theorem B_symm (d : ℕ) : (B d).IsSymm := ⟨fun x y => by simp [mul_comm]⟩
noncomputable def split (d : ℕ) : E (d+1) ≃ₗ[ℝ] ℝ × V d where
  toFun x := (x 0, fun j => x j.succ)
  invFun p := WithLp.toLp 2 (Fin.cons p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext j; cases j using Fin.cases <;> rfl
  right_inv p := by exact Prod.ext rfl (funext fun _ => rfl)
noncomputable def frameSplit (R : Frame d) : E (d+1) ≃ₗ[ℝ] ℝ × V d :=
  R.toLinearEquiv.trans (split d)
theorem dot_frame (R : Frame d) (x y : E (d+1)) :
    dot (B d) (frameSplit R x) (frameSplit R y) = ⟪x,y⟫ := by
  rw [← R.inner_map_map x y]
  simp only [dot, B_apply]
  change (R x) 0 * (R y) 0 + (∑ j : Fin d, (R x) j.succ * (R y) j.succ) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp [mul_comm]
theorem exists_frame_avoiding (T : Finset (E (d+1))) (ht : ∀ x ∈ T, x ≠ 0) :
    ∃ R : Frame d, ∀ x ∈ T, (R x) 0 ≠ 0 := by
  classical
  let e : E (d+1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let U := insert e T
  have hu (u : U) : (u : E (d+1)) ≠ 0 := by
    obtain h | h := Finset.mem_insert.mp u.2
    · rw [h]; intro hh; simp [hh] at he
    · exact ht _ h
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun u : U => innerₗ (E (d+1)) (u : E (d+1)))
    (fun u => ⟨u, inner_self_ne_zero.mpr (hu u)⟩)
  have hn : v ≠ 0 := by
    have h := hv ⟨e, Finset.mem_insert_self _ _⟩
    rintro rfl
    simp at h
  let u := ‖v‖⁻¹ • v
  have huv : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  let R := (ℝ ∙ (u-e))ᗮ.reflection
  have hre : R u = e := Submodule.reflection_sub (huv.trans he.symm)
  use R
  intro x hx
  have hh := R.inner_map_map u x
  rw [hre, EuclideanSpace.inner_single_left] at hh
  have hc : ⟪x,v⟫ ≠ 0 := hv ⟨x, Finset.mem_insert_of_mem hx⟩
  have : ⟪u,x⟫ ≠ 0 := by change ⟪‖v‖⁻¹ • v,x⟫ ≠ 0; rw [real_inner_smul_left, real_inner_comm]; exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) hc
  simpa using hh.trans_ne this
def NoAntipodes (P : Finset (E (d+1))) : Prop := ∀ x ∈ P, -x ∉ P
def UnitCloud (P : Finset (E (d+1))) : Prop := ∀ x ∈ P, ‖x‖ = 1
theorem antipodal_slice {P : Finset (E (d+1))} (hp : UnitCloud P) :
    ∃ Q ⊆ P, P.card ≤ 2 * Q.card ∧ NoAntipodes Q := by
  classical
  obtain ⟨R,hR⟩ := exists_frame_avoiding P (by
    intro x hx hh; simpa [hh] using hp x hx)
  let f := fun x : E (d+1) => (R x) 0
  let A := P.filter (fun x => 0 < f x)
  let C := P.filter (fun x => ¬ 0 < f x)
  have hc : A.card + C.card = P.card := Finset.card_filter_add_card_filter_not _
  have hn (x : E (d+1)) : f (-x) = - f x := by simp [f]
  by_cases h : C.card ≤ A.card
  · refine ⟨A, Finset.filter_subset _ _, by omega, ?_⟩
    intro x hx hnx
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hnx).2
    dsimp only at h1 h2
    rw [hn] at h2
    linarith
  · refine ⟨C, Finset.filter_subset _ _, by omega, ?_⟩
    intro x hx hnx
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hnx).2
    dsimp only at h1 h2
    rw [hn] at h2
    exact hR x (Finset.mem_filter.mp hx).1 (by change f x = 0; linarith)
noncomputable def label (R : Frame d) (x : E (d+1) × E (d+1)) : HomPair ℝ (V d) :=
  (frameSplit R x.1, frameSplit R x.2)
structure Good (R : Frame d) (P : Finset (E (d+1))) : Prop where
  site : ∀ x ∈ P, (R x) 0 ≠ 0
  pair : ∀ x ∈ P, ∀ y ∈ P, weight (label R (x,y)) ≠ 0
theorem exists_good (P : Finset (E (d+1))) (hp : UnitCloud P) (hn : NoAntipodes P) :
    ∃ R : Frame d, Good R P := by
  classical
  let S := (P ×ˢ P).image fun (z : E (d+1) × E (d+1)) => z.1 + z.2
  obtain ⟨R, hr⟩ := exists_frame_avoiding (P ∪ S) (by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · intro hh; simpa [hh] using hp z h
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      intro he
      exact hn a ha ((neg_eq_iff_add_eq_zero.mpr he).symm ▸ hb))
  refine ⟨R, ⟨fun x hx => hr _ (Finset.mem_union_left _ hx), ?_⟩⟩
  intro x hx y hy
  have h := hr (x+y) (Finset.mem_union_right P (Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩))
  change (R x) 0 + (R y) 0 ≠ 0
  simpa using h
noncomputable def affine (R : Frame d) (z : E (d+1) × E (d+1)) : V d × V d :=
  chart (label R z)
theorem label_null {P : Finset (E (d+1))} (hp : UnitCloud P) (R : Frame d)
    {z : E (d+1) × E (d+1)} (hz : z ∈ P ×ˢ P) :
    compactPair (B d) (label R z) (label R z) = 0 := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  simp [compactPair, label, dot_frame, hp _ ha, hp _ hb]
theorem chord_iff_null {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p q : E (d+1) × E (d+1)}
    (hp' : p ∈ P ×ˢ P) (hq' : q ∈ P ×ˢ P) :
    dist p.1 q.1 = dist p.2 q.2 ↔ flatQuad (B d) (affine R p - affine R q) = 0 := by
  obtain ⟨hpa,hpb⟩ := Finset.mem_product.mp hp'
  obtain ⟨hqa,hqb⟩ := Finset.mem_product.mp hq'
  rw [affine, affine, ← compactPair_zero_iff_flatQuad_sub _ (B_symm d)
    (label_null hp R hp') (label_null hp R hq') (hg.pair _ hpa _ hpb) (hg.pair _ hqa _ hqb)]
  have h1 := norm_sub_sq_real p.1 q.1
  have h2 := norm_sub_sq_real p.2 q.2
  simp only [hp _ hpa, hp _ hpb, hp _ hqa, hp _ hqb, one_pow] at h1 h2
  simp only [compactPair, label, dot_frame, dist_eq_norm]
  constructor
  · intro he; rw [he] at h1; linarith
  · intro he; nlinarith [norm_nonneg (p.1-q.1), norm_nonneg (p.2-q.2)]
end Erdos1083.SphericalCoordinates
end File_SphericalCoordinates

section File_ProjectiveTransport
/-  # Degree-preserving evaluation and clearing projective denominators -/
namespace Erdos1083.ProjectiveTransport
open MvPolynomial
open scoped BigOperators
variable {σ τ K : Type*} [Field K]
noncomputable def clear (D : ℕ) (δ : MvPolynomial σ K) (g : τ → MvPolynomial σ K)
    (f : MvPolynomial τ K) : MvPolynomial σ K :=
  ∑ m ∈ f.support, C (coeff m f) * δ ^ (D - m.sum (fun _ e => e)) * ∏ j ∈ m.support, g j ^ m j
theorem totalDegree_clear (D e : ℕ) {δ : MvPolynomial σ K} {g : τ → MvPolynomial σ K}
    (hδ : δ.totalDegree ≤ e) (hg : ∀ i, (g i).totalDegree ≤ e)
    {f : MvPolynomial τ K} (hf : f.totalDegree ≤ D) : (clear D δ g f).totalDegree ≤ D * e := by
  apply totalDegree_finsetSum_le
  intro m hm
  let w := m.sum (fun _ a => a)
  have hw : w ≤ D := (le_totalDegree hm).trans hf
  have hprod : (∏ j ∈ m.support, g j ^ m j).totalDegree ≤ w * e := by
    refine (totalDegree_finsetProd _ _).trans ?_
    change _ ≤ (∑ j ∈ m.support, m j) * e
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg j)))
  have h1 : (C (coeff m f) * δ^(D-w)).totalDegree ≤ (D-w)*e := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hδ)
  refine (totalDegree_mul _ _).trans <| (Nat.add_le_add h1 hprod).trans ?_
  rw [← Nat.add_mul, Nat.sub_add_cancel hw]
theorem eval_clear {D : ℕ} {δ : MvPolynomial σ K} {g : τ → MvPolynomial σ K}
    {f : MvPolynomial τ K} (hf : f.totalDegree ≤ D)
    {x : σ → K} {y : τ → K} {a : K} (hd : eval x δ = a)
    (hg : ∀ j, eval x (g j) = a * y j) :
    eval x (clear D δ g f) = a^D * eval y f := by
  rw [eval_eq y f, Finset.mul_sum]
  simp only [clear, map_sum, map_mul, map_pow, map_prod, eval_C, hg, hd, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hw : m.sum (fun _ e => e) ≤ D := (le_totalDegree hm).trans hf
  have h : a^(D - m.sum (fun _ e => e)) * a^(∑ j ∈ m.support, m j) = a^D := by
    rw [← pow_add]; congr 1; exact Nat.sub_add_cancel hw
  linear_combination MvPolynomial.coeff m f * (∏ j ∈ m.support, y j ^ m j) * h
noncomputable def linearForm [Fintype σ] [DecidableEq σ] (L : (σ → K) →ₗ[K] K) : MvPolynomial σ K :=
  ∑ j, C (L (Pi.single j 1)) * X j
@[simp] theorem eval_linearForm [Fintype σ] [DecidableEq σ] (L : (σ → K) →ₗ[K] K) (x : σ → K) :
    eval x (linearForm L) = L x := by
  classical
  simp only [linearForm, map_sum, map_mul, eval_C, eval_X]
  have hs : ∑ j : σ, x j • Pi.single j (1:K) = x := by ext j; simp [Pi.single_apply]
  conv_rhs => rw [← hs, map_sum]
  simp [mul_comm]
theorem totalDegree_linearForm [Fintype σ] [DecidableEq σ] (L : (σ → K) →ₗ[K] K) :
    (linearForm L).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _; exact (totalDegree_mul _ _).trans (by simp)
noncomputable def subst (g : τ → MvPolynomial σ K) (f : MvPolynomial τ K) : MvPolynomial σ K :=
  clear f.totalDegree 1 g f
@[simp] theorem eval_subst (g : τ → MvPolynomial σ K) (f : MvPolynomial τ K) (x : σ → K) :
    eval x (subst g f) = eval (fun i => eval x (g i)) f := by
  simpa [subst] using eval_clear (le_refl f.totalDegree) (δ := (1 : MvPolynomial σ K))
    (g := g) (x := x) (a := 1) (map_one _) (fun j => (one_mul (eval x (g j))).symm)
theorem totalDegree_subst {g : τ → MvPolynomial σ K} (f : MvPolynomial τ K) {e : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ e) : (subst g f).totalDegree ≤ f.totalDegree * e :=
  totalDegree_clear _ _ (by simp) hg (le_refl _)
theorem totalDegree_map_le {L : Type*} [Field L] (h : K →+* L) (f : MvPolynomial σ K) :
    (map h f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [as_sum f, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [map_monomial]
  exact (totalDegree_monomial_le m _).trans (le_totalDegree hm)
end Erdos1083.ProjectiveTransport
end File_ProjectiveTransport

section File_RayRank
/-  # Hilbert dimension gain from entire data rays -/
namespace Erdos1083.RayRank
open MvPolynomial
open scoped BigOperators
noncomputable section
variable {K σ : Type*} [Field K]
def dilate (c : K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun j : σ => C c * X j)
@[simp] theorem eval_dilate (c : K) (x : σ → K) (f : MvPolynomial σ K) :
    eval x (dilate c f) = eval (c • x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [dilate]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    simp only [map_mul, eval_X, hf]
    rw [dilate, aeval_X, map_mul, eval_C, eval_X]
    rfl
theorem totalDegree_dilate (c : K) (f : MvPolynomial σ K) : (dilate c f).totalDegree ≤ f.totalDegree := by
  classical
  have mon (a : σ →₀ ℕ) (b : K) : (dilate c (monomial a b)).totalDegree ≤ a.sum (fun _ e => e) := by
    change ((bind₁ (fun j => C c * X j)) (monomial a b)).totalDegree ≤ _
    rw [bind₁_monomial]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro j _
    have h : (C c * X (R := K) j).totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by simp)
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ h).trans_eq (Nat.mul_one _))
  conv_lhs => rw [f.as_sum, map_sum]
  exact totalDegree_finsetSum_le (fun m hm => (mon _ _).trans (le_totalDegree hm))
def level {κ : Type*} [Fintype κ] [DecidableEq κ] (q : MvPolynomial σ K) (v : κ → K) (j : κ) :
    MvPolynomial σ K := ∏ l ∈ Finset.univ.erase j, C ((v j - v l)⁻¹) * (q - C (v l))
theorem totalDegree_level {κ : Type*} [Fintype κ] [DecidableEq κ] (q : MvPolynomial σ K)
    (v : κ → K) (j : κ) : (level q v j).totalDegree ≤ (Fintype.card κ - 1) * q.totalDegree := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _l ∈ Finset.univ.erase j, q.totalDegree := by
      apply Finset.sum_le_sum
      intro l _
      exact (totalDegree_mul _ _).trans (by simpa using totalDegree_sub_C_le q (v l))
    _ = _ := by simp
theorem eval_level {κ : Type*} [Fintype κ] [DecidableEq κ] (q : MvPolynomial σ K)
    {v : κ → K} (hv : Function.Injective v) (j l : κ) {x : σ → K} (hx : eval x q = v l) :
    eval x (level q v j) = if l = j then 1 else 0 := by
  classical
  rw [level, map_prod]
  split_ifs with he
  · subst l
    apply Finset.prod_eq_one
    intro i hi
    have hn : v j ≠ v i := hv.ne (Finset.ne_of_mem_erase hi).symm
    simp [hx, sub_ne_zero.mpr hn]
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩)
    simp [hx]
theorem scaled_selectors {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (x : ι → σ → K) {D : ℕ} (h : ∀ i, ∃ f : MvPolynomial σ K, f.totalDegree ≤ D ∧
      ∀ l, eval (x l) f = if l = i then 1 else 0)
    (q : MvPolynomial σ K) (r v : κ → K) (hr : ∀ j, r j ≠ 0) (hv : Function.Injective v)
    (hq : ∀ i j, eval (r j • x i) q = v j) (i : ι) (j : κ) :
    ∃ F : MvPolynomial σ K, F.totalDegree ≤ D + (Fintype.card κ - 1) * q.totalDegree ∧
      ∀ a b, eval (r b • x a) F = if (a,b) = (i,j) then 1 else 0 := by
  classical
  obtain ⟨f,hD,hf⟩ := h i
  refine ⟨dilate (r j)⁻¹ f * level q v j, ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_dilate _ _).trans hD) (totalDegree_level q v j))
  · intro a b
    rw [map_mul, eval_level _ hv j b (hq a b)]
    by_cases hbj : b = j
    · subst b
      simp [smul_smul, hr, hf, Prod.mk.injEq]
    · simp [hbj, Prod.mk.injEq]
variable {A : Type*} [CommRing A] [Algebra K A]
theorem card_le_filtered_finrank {ι : Type*} [Fintype ι] [DecidableEq ι] [Finite σ]
    (x : ι → σ → K) (φ : MvPolynomial σ K →ₐ[K] A)
    (hk : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i, eval (x i) f = 0)
    (D : ℕ) (h : ∀ i, ∃ f : MvPolynomial σ K, f.totalDegree ≤ D ∧
       ∀ a, eval (x a) f = if a = i then 1 else 0) :
    Fintype.card ι ≤ Module.finrank K ((restrictTotalDegree σ K D).map φ.toLinearMap) := by
  classical
  choose f hD hf using h
  let V := (restrictTotalDegree σ K D).map φ.toLinearMap
  let v : ι → V := fun i => ⟨φ (f i), f i, (mem_restrictTotalDegree σ D _).mpr (hD i), rfl⟩
  have hv : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have he : φ (∑ i, C (c i) * f i) = 0 := by
      have e := congrArg (fun v : V => (v : A)) hc
      simpa [v, Algebra.smul_def] using e
    have hz := hk _ he j
    simpa [hf] using hz
  exact hv.fintype_card_le_finrank
end
end Erdos1083.RayRank
end File_RayRank

section File_SphericalPhysical
/-  # Spherical physical tests in an affine Witt chart -/
namespace Erdos1083.SphericalCoordinates
open scoped RealInnerProductSpace BigOperators
open WittStereographic MvPolynomial ProjectiveTransport
variable {d : ℕ}
abbrev Coord (d : ℕ) := Fin d ⊕ Fin d
abbrev Pol (d : ℕ) := MvPolynomial (Coord d) ℝ
noncomputable def pack {K : Type*} [Field K] (d : ℕ) : ((Fin d → K) × (Fin d → K)) ≃ₗ[K] (Coord d → K) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ _ _).symm
@[simp] theorem pack_left {K : Type*} [Field K] (z : (Fin d → K) × (Fin d → K)) (i : Fin d) :
    pack d z (Sum.inl i) = z.1 i := rfl
@[simp] theorem pack_right {K : Type*} [Field K] (z : (Fin d → K) × (Fin d → K)) (i : Fin d) :
    pack d z (Sum.inr i) = z.2 i := rfl
noncomputable abbrev pairPoint (R : Frame d) (p : E (d+1) × E (d+1)) := pack d (affine R p)
noncomputable def site (R : Frame d) (x : E (d+1)) : V d := (R x 0)⁻¹ • fun j => R x j.succ
inductive Side | left | right
def Side.pick {α : Type*} : Side → α × α → α
  | .left => Prod.fst
  | .right => Prod.snd
noncomputable def splitPolynomial (d : ℕ) : Pol d :=
  (∑ j : Fin d, X (Sum.inl j)^2) - ∑ j : Fin d, X (Sum.inr j)^2
@[simp] theorem eval_splitPolynomial (z : V d × V d) :
    eval (pack d z) (splitPolynomial d) = flatQuad (B d) z := by
  simp [splitPolynomial, flatQuad, sq]
theorem totalDegree_splitPolynomial (d : ℕ) : (splitPolynomial d).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le <;> apply totalDegree_finsetSum_le <;> intro j _ <;> exact (totalDegree_pow _ _).trans (by simp)
noncomputable def coordPoly (d : ℕ) (s : Side) : Fin (d+1) → Pol d :=
  Fin.cons (C (1/2:ℝ) * (match s with
    | .left => 1 - splitPolynomial d
    | .right => 1 + splitPolynomial d))
    (fun j => match s with | .left => X (Sum.inl j) | .right => X (Sum.inr j))
theorem totalDegree_coordPoly (s : Side) (j : Fin (d+1)) : (coordPoly d s j).totalDegree ≤ 2 := by
  cases j using Fin.cases with
  | zero =>
    cases s <;> simp only [coordPoly, Fin.cons_zero] <;>
      apply (totalDegree_mul _ _).trans <;> rw [totalDegree_C, zero_add]
    · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_splitPolynomial d))
    · exact (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_splitPolynomial d))
  | succ i => cases s <;> simp only [coordPoly, Fin.cons_succ, totalDegree_X] <;> decide
theorem eval_coordPoly (z : V d × V d) (s : Side) (j : Fin (d+1)) :
    eval (pack d z) (coordPoly d s j) =
      Fin.cons (α := fun _ : Fin (d+1) => ℝ) (s.pick (lift (B d) z)).1 (s.pick (lift (B d) z)).2 j := by
  cases s <;> cases j using Fin.cases <;> simp [coordPoly, Side.pick, lift] <;> try ring
theorem eval_coordPoly_affine {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (h : p ∈ P ×ˢ P) (s : Side) :
    (fun j => eval (pairPoint R p) (coordPoly d s j)) = (weight (label R p))⁻¹ • (R (s.pick p)).ofLp := by
  ext j
  rw [eval_coordPoly]
  have h' := lift_chart (B d) (label_null hp R h) (hg.pair _ (Finset.mem_product.mp h).1 _ (Finset.mem_product.mp h).2)
  change lift _ (affine R p) = _ at h'
  rw [h']
  cases s <;> cases j using Fin.cases <;> rfl
noncomputable def transition (R S : Frame d) : V (d+1) ≃ₗ[ℝ] V (d+1) :=
  let e := WithLp.linearEquiv 2 ℝ (V (d+1))
  ((e.symm.trans R.symm.toLinearEquiv).trans S.toLinearEquiv).trans e
@[simp] theorem transition_frame (R S : Frame d) (x : E (d+1)) :
    transition R S (R x).ofLp = (S x).ofLp := by simp [transition]
noncomputable def recoord (R S : Frame d) (s : Side) (j : Fin (d+1)) : Pol d :=
  subst (coordPoly d s) (linearForm ((LinearMap.proj j).comp (transition R S).toLinearMap))
theorem totalDegree_recoord (R S : Frame d) (s : Side) (j : Fin (d+1)) :
    (recoord R S s j).totalDegree ≤ 2 := by
  apply (totalDegree_subst _ (totalDegree_coordPoly s)).trans
  exact (Nat.mul_le_mul_right _ (totalDegree_linearForm _)).trans_eq (one_mul _)
theorem eval_recoord {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) (S : Frame d) {p : E (d+1) × E (d+1)} (h : p ∈ P ×ˢ P)
    (s : Side) (j : Fin (d+1)) : eval (pairPoint R p) (recoord R S s j) =
       (weight (label R p))⁻¹ * S (s.pick p) j := by
  rw [recoord, eval_subst, eval_linearForm, eval_coordPoly_affine hp hg h]
  simp
noncomputable def pullSite (R S : Frame d) (s : Side) (D : ℕ) (f : MvPolynomial (Fin d) ℝ) : Pol d :=
  clear D (recoord R S s 0) (fun j => recoord R S s j.succ) f
theorem totalDegree_pullSite (R S : Frame d) (s : Side) {D : ℕ} {f : MvPolynomial (Fin d) ℝ}
    (hf : f.totalDegree ≤ D) : (pullSite R S s D f).totalDegree ≤ 2*D := by
  simpa [pullSite, Nat.mul_comm] using totalDegree_clear D 2 (totalDegree_recoord R S s 0)
    (fun j : Fin d => totalDegree_recoord R S s j.succ) hf
theorem eval_pullSite {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) (S : Frame d) {p : E (d+1) × E (d+1)} (h : p ∈ P ×ˢ P)
    (s : Side) (hS : S (s.pick p) 0 ≠ 0) {D : ℕ} {f : MvPolynomial (Fin d) ℝ} (hf : f.totalDegree ≤ D) :
    eval (pairPoint R p) (pullSite R S s D f) =
      ((weight (label R p))⁻¹ * S (s.pick p) 0)^D * eval (site S (s.pick p)) f := by
  apply eval_clear hf (eval_recoord hp hg S h s 0)
  intro j
  rw [eval_recoord hp hg S h]
  simp [site, mul_assoc, hS]
def Selects {α σ K : Type*} [Field K] (x : α → σ → K) (A : Finset α) (D : ℕ) : Prop :=
  ∀ a ∈ A, ∃ f : MvPolynomial σ K, f.totalDegree ≤ D ∧ eval (x a) f = 1 ∧ ∀ b ∈ A, b ≠ a → eval (x b) f = 0
theorem selects_pair {P A C' : Finset (E (d+1))} (hp : UnitCloud P) (hA : A ⊆ P) (hC : C' ⊆ P)
    {R : Frame d} (hg : Good R P) (S U : Frame d)
    (hS : ∀ a ∈ A, S a 0 ≠ 0) (hU : ∀ c ∈ C', U c 0 ≠ 0)
    {D₁ D₂ : ℕ} (ha : Selects (site S) A D₁) (hc : Selects (site U) C' D₂)
    (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ A ×ˢ C') :
    Selects (pairPoint R) Z (2*(D₁+D₂)) := by
  classical
  have hz' {p : E (d+1) × E (d+1)} (h : p ∈ Z) := Finset.mem_product.mp (hZ h)
  have hzP {p : E (d+1) × E (d+1)} (h : p ∈ Z) := Finset.mem_product.mpr ⟨hA (hz' h).1, hC (hz' h).2⟩
  intro z hz
  obtain ⟨f,hf,h1,h0⟩ := ha _ (hz' hz).1
  obtain ⟨g,hu,hu1,hu0⟩ := hc _ (hz' hz).2
  let G := pullSite R S .left D₁ f * pullSite R U .right D₂ g
  have hval : eval (pairPoint R z) G ≠ 0 := by
    have hw := hg.pair _ (hA (hz' hz).1) _ (hC (hz' hz).2)
    simp [G, eval_pullSite hp hg S (hzP hz) .left (hS _ (hz' hz).1) hf,
      eval_pullSite hp hg U (hzP hz) .right (hU _ (hz' hz).2) hu, Side.pick, h1, hu1, hw, hS _ (hz' hz).1, hU _ (hz' hz).2]
  refine ⟨C ((eval (pairPoint R z) G)⁻¹) * G, (totalDegree_mul _ _).trans ?_, by simp [hval], ?_⟩
  · rw [totalDegree_C, zero_add, Nat.mul_add]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_pullSite _ _ _ hf) (totalDegree_pullSite _ _ _ hu))
  · intro p he hne
    change eval (pairPoint R p) (MvPolynomial.C _ * (pullSite _ _ _ _ _ * pullSite _ _ _ _ _)) = 0
    simp only [map_mul, eval_C, eval_pullSite hp hg S (hzP he) .left (hS _ (hz' he).1) hf,
      eval_pullSite hp hg U (hzP he) .right (hU _ (hz' he).2) hu, Side.pick]
    by_cases hh : p.1=z.1
    · have hh' : p.2≠z.2 := fun h => hne (Prod.ext hh h)
      simp [hu0 _ (hz' he).2 hh']
    · simp [h0 _ (hz' he).1 hh]
theorem dot_sq_ne_one {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {a b : E (d+1)} (ha : a ∈ P) (hb : b ∈ P) (hne : a≠b) : ⟪a,b⟫^2 ≠ 1 := by
  intro he
  rcases (sq_eq_sq_iff_eq_or_eq_neg (a := ⟪a,b⟫) (b := (1:ℝ))).mp (by simpa using he) with h | h
  · have hh := norm_sub_sq_real a b
    rw [h, hp _ ha, hp _ hb] at hh
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (a-b)])))
  · have hh := norm_add_sq_real a b
    rw [h, hp _ ha, hp _ hb] at hh
    exact hn a ha (neg_eq_iff_add_eq_zero.mpr (norm_eq_zero.mp (by nlinarith [norm_nonneg (a+b)])) |>.symm ▸ hb)
noncomputable def nontrivialDotPalette (P : Finset (E (d+1))) : Finset ℝ :=
  ((distanceSet P).image (fun t : ℝ => 1-t^2/2)).filter (fun t => t^2 ≠ 1)
theorem card_dotPalette_le (P : Finset (E (d+1))) :
    (nontrivialDotPalette P).card ≤ distinctDistances P :=
  (Finset.card_filter_le _ _).trans Finset.card_image_le
theorem dot_mem_palette {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {a b : E (d+1)} (ha : a ∈ P) (hb : b ∈ P) (hne : a≠b) : ⟪a,b⟫ ∈ nontrivialDotPalette P := by
  have hd : dist a b ∈ distanceSet P := Finset.mem_image.mpr ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩,rfl⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨dist a b, hd, ?_⟩, dot_sq_ne_one hp hn ha hb hne⟩
  rw [dist_eq_norm]
  linarith [show ‖a - b‖ ^ 2 = 1 - 2 * ⟪a,b⟫ + 1 by simpa [hp _ ha, hp _ hb] using norm_sub_sq_real a b]
noncomputable def patchDot (R : Frame d) (a : E (d+1)) : MvPolynomial (Fin d) ℝ :=
  C (R a 0) + ∑ j : Fin d, C (R a j.succ) * X j
noncomputable def patchNorm (d : ℕ) : MvPolynomial (Fin d) ℝ := 1 + ∑ j : Fin d, X j^2
theorem eval_patchDot (R : Frame d) (a q : E (d+1)) (hq : R q 0 ≠ 0) :
    eval (site R q) (patchDot R a) = (R q 0)⁻¹ * ⟪a,q⟫ := by
  rw [← dot_frame R a q]
  simp only [dot, B_apply]
  simp only [patchDot, map_add, eval_C, map_sum, map_mul, eval_X]
  change R a 0 + (∑ j : Fin d, (R a j.succ) * ((R q 0)⁻¹ * R q j.succ)) =
    (R q 0)⁻¹*(R a 0*R q 0 + ∑ j : Fin d, R a j.succ * R q j.succ)
  rw [mul_add, Finset.mul_sum]
  congr 1
  · field_simp
  · apply Finset.sum_congr rfl; intro i _; ring
theorem eval_patchNorm (R : Frame d) (q : E (d+1)) (hq : R q 0 ≠ 0) :
    eval (site R q) (patchNorm d) = (R q 0)⁻¹^2 * ‖q‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← dot_frame R q q]
  simp only [dot, B_apply]
  simp only [patchNorm, site, map_add, map_one, map_sum, map_pow, eval_X, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, mul_add]
  congr 1
  · change 1 = (R q 0)⁻¹^2 * (R q 0 * R q 0); field_simp
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    change (R q j.succ)^2 = (R q j.succ) * (R q j.succ); ring
noncomputable def metricFactor (R : Frame d) (a : E (d+1)) (t : ℝ) : MvPolynomial (Fin d) ℝ :=
  (patchDot R a)^2 - C (t^2) * patchNorm d
theorem totalDegree_metricFactor (R : Frame d) (a : E (d+1)) (t : ℝ) :
    (metricFactor R a t).totalDegree ≤ 2 := by
  have hd : (patchDot R a).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans (max_le (by simp) ?_)
    apply totalDegree_finsetSum_le; intro i _; exact (totalDegree_mul _ _).trans (by simp)
  have hn : (patchNorm d).totalDegree ≤ 2 := by
    apply (totalDegree_add _ _).trans (max_le (by simp) ?_)
    apply totalDegree_finsetSum_le; intro i _; exact (totalDegree_pow _ _).trans (by simp)
  apply (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hn)
theorem eval_metricFactor (R : Frame d) (a q : E (d+1)) (t : ℝ) (hq : R q 0 ≠ 0) (hu : ‖q‖=1) :
    eval (site R q) (metricFactor R a t) = (R q 0)⁻¹^2 * (⟪a,q⟫^2 - t^2) := by
  simp only [metricFactor, map_sub, map_pow, map_mul, eval_C, eval_patchDot R a q hq,
    eval_patchNorm R q hq, hu]; ring
theorem selects_site_metric {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    (R : Frame d) (hR : ∀ a ∈ P, R a 0 ≠ 0) : Selects (site R) P (2*distinctDistances P) := by
  classical
  intro a ha
  let U := nontrivialDotPalette P
  let f := ∏ t ∈ U, metricFactor R a t
  have hdeg : f.totalDegree ≤ 2*distinctDistances P := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ t ∈ U, (metricFactor R a t).totalDegree ≤ ∑ _t ∈ U, 2 := Finset.sum_le_sum fun _ _ => totalDegree_metricFactor ..
         _ ≤ _ := by simpa [U,Nat.mul_comm] using Nat.mul_le_mul_left 2 (card_dotPalette_le P)
  have h1 : eval (site R a) f ≠ 0 := by
    rw [map_prod]; apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    simpa [eval_metricFactor _ _ _ _ (hR _ ha) (hp _ ha), real_inner_self_eq_norm_sq, hp _ ha, hR _ ha, sub_ne_zero]
      using (Finset.mem_filter.mp ht).2.symm
  refine ⟨C ((eval (site R a) f)⁻¹) * f, (totalDegree_mul _ _).trans (by simpa using hdeg), by simp [h1], ?_⟩
  intro b hb hne
  have h := dot_mem_palette hp hn ha hb hne.symm
  have h0 : eval (site R b) f = 0 := by
    rw [map_prod]; exact Finset.prod_eq_zero h (by simp [eval_metricFactor R a b _ (hR _ hb) (hp _ hb)])
  simp [h0]
theorem Selects.extend {α σ K L : Type*} [Field K] [Field L] {x : α → σ → K}
    {Z : Finset α} {D : ℕ} (hx : Selects x Z D) (h : K →+* L) :
    Selects (fun i => h ∘ x i) Z D := by
  intro i hi
  obtain ⟨f,hD,h1,h0⟩ := hx i hi
  refine ⟨map h f, (totalDegree_map_le h f).trans hD, ?_, ?_⟩
  · rw [← map_eval, h1, map_one]
  · intro j hj hn; rw [← map_eval, h0 j hj hn, map_zero]
theorem Selects.card_le_image {α σ K A : Type*} [Field K] [CommRing A] [Algebra K A] [Finite σ]
    {x : α → σ → K} {Z : Finset α} {D : ℕ} (hx : Selects x Z D) (φ : MvPolynomial σ K →ₐ[K] A)
    (hk : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i ∈ Z, eval (x i) f = 0) :
    Z.card ≤ Module.finrank K ((restrictTotalDegree σ K D).map φ.toLinearMap) := by
  classical
  rw [← Fintype.card_coe]
  apply RayRank.card_le_filtered_finrank (fun i : Z => x i.1) φ (fun f hf i => hk f hf _ i.2) D
  intro i
  obtain ⟨f,hD,h1,h0⟩ := hx i.1 i.2
  refine ⟨f,hD, fun j => ?_⟩
  by_cases he : j = i
  · simpa [he] using h1
  · simpa [he] using h0 j.1 j.2 (fun h => he (Subtype.ext h))
end Erdos1083.SphericalCoordinates
end File_SphericalPhysical

section File_AngularFieldRank
/-  # Angular rank after physical linear recovery and scalar extension -/
namespace Erdos1083.AngularFieldRank
open MvPolynomial ProjectiveTransport
variable {ι τ σ ν K : Type*} [Field K]
def Marginal (x : ι → σ → K) (D : ℕ) : Prop := ∀ i, ∃ f : MvPolynomial σ K,
  f.totalDegree ≤ D ∧ eval (x i) f = 1 ∧ ∀ j, x j ≠ x i → eval (x j) f = 0
noncomputable def patch (δ : (σ → K) →ₗ[K] K) (g : τ → (σ → K) →ₗ[K] K) (x : σ → K) : τ → K :=
  fun a => (δ x)⁻¹ * g a x
theorem marginal_of_patch [Fintype σ] [DecidableEq σ] [CharZero K]
    (x : ι → σ → K) (hu : ∀ i, ∑ j, (x i j)^2 = 1)
    (δ : (σ → K) →ₗ[K] K) (g : τ → (σ → K) →ₗ[K] K) (hδ : ∀ i, δ (x i) ≠ 0)
    (hsame : ∀ i l, patch δ g (x l) = patch δ g (x i) → x l = x i ∨ x l = -x i)
    {D : ℕ} (hp : Marginal (fun i => patch δ g (x i)) D) : Marginal x (D+1) := by
  classical
  intro i
  obtain ⟨f,hD,h1,h0⟩ := hp i
  let H := clear D (linearForm δ) (fun j => linearForm (g j)) f
  have hH (l : ι) : eval (x l) H = (δ (x l))^D * eval (patch δ g (x l)) f := by
    apply eval_clear hD (eval_linearForm δ (x l))
    intro j
    simp [patch, hδ]
  let w := 1 + ∑ j, C (x i j) * X j
  have he (y : σ → K) : eval y w = 1 + ∑ j, x i j * y j := by simp [w]
  have hself : eval (x i) w = 2 := by simpa [he, ← sq, hu] using (one_add_one_eq_two (R := K))
  have hopp : eval (-x i) w = 0 := by simp [he, ← sq, hu, Finset.sum_neg_distrib]
  let v := H * w
  have hv : eval (x i) v ≠ 0 := by simp [v, hH, h1, hself, hδ]
  refine ⟨C ((eval (x i) v)⁻¹) * v, (totalDegree_mul _ _).trans ?_, by simp [hv], ?_⟩
  · simp only [totalDegree_C, zero_add]
    apply (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · simpa only [mul_one, H] using totalDegree_clear D 1 (totalDegree_linearForm δ) (fun j => totalDegree_linearForm (g j)) hD
    · apply (totalDegree_add _ _).trans (max_le (by simp) ?_)
      apply totalDegree_finsetSum_le; intro j _; exact (totalDegree_mul _ _).trans (by simp)
  · intro l hn
    by_cases hy : patch δ g (x l) = patch δ g (x i)
    · have hj := (hsame i l hy).resolve_left hn
      change eval (x l) (C _ * (H*w)) = 0
      simp only [map_mul, hj, hopp, mul_zero]
    · simp [v, hH, h0 l hy]
theorem same_of_full_coordinates [Fintype σ] {x y : σ → K} {a b : K}
    (hx : ∑ j, (x j)^2 = 1) (hy : ∑ j, (y j)^2 = 1) (ha : a≠0)
    (he : a⁻¹ • x = b⁻¹ • y) : x = y ∨ x = -y := by
  have hvec := congrArg (fun z : σ → K => a • z) he
  simp only [smul_smul, mul_inv_cancel₀ ha, one_smul] at hvec
  let c := a*b⁻¹
  change x = c • y at hvec
  have hc : c^2 = 1 := by simpa [hvec, mul_pow, ← Finset.mul_sum, hy] using hx
  rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1:K))).mp (by simpa using hc) with h | h
  · left; simpa [h] using hvec
  · right; simpa [h] using hvec
variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]
theorem recovered_rank [Fintype σ] [DecidableEq σ] [Fintype τ] [Fintype ι] [CharZero K]
    (ζ : ι → σ → K) (r : ι → K) (u : ι → τ → K) (v : ι → ν → K)
    (lu : (σ → K) →ₗ[K] (τ → K)) (lv : (σ → K) →ₗ[K] (ν → K))
    (hui : ∀ i, lu (r i • ζ i) = u i) (hvi : ∀ i, lv (r i • ζ i) = v i)
    (hu : ∀ i, ∑ j, (u i j)^2 = 1) (hinj : Function.Injective (fun i => (u i, v i)))
    {Du Dv : ℕ} (ha : Marginal u Du) (hb : Marginal v Dv)
    (ρ : K →+* L) (φ : MvPolynomial σ L →ₐ[L] A)
    (hk : ∀ f : MvPolynomial σ L, φ f = 0 → ∀ i (c : K), eval (ρ ∘ (c • ζ i)) f = 0)
    (k : ℕ) : Fintype.card ι * (k+1) ≤
      Module.finrank L ((restrictTotalDegree σ L (Du+Dv+2*k)).map φ.toLinearMap) := by
  classical
  let x i := r i • ζ i
  let g (j : τ) := linearForm ((LinearMap.proj j).comp lu)
  let h (j : ν) := linearForm ((LinearMap.proj j).comp lv)
  have hg i : (fun j => eval (x i) (g j)) = u i := by ext j; simpa [g, x] using congrFun (hui i) j
  have hh i : (fun j => eval (x i) (h j)) = v i := by ext j; simpa [h, x] using congrFun (hvi i) j
  have hs i : ∃ f : MvPolynomial σ K, f.totalDegree ≤ Du+Dv ∧ ∀ l, eval (x l) f = if l=i then 1 else 0 := by
    obtain ⟨f,hD,hf,hf0⟩ := ha i
    obtain ⟨p,hE,hp,hp0⟩ := hb i
    refine ⟨subst g f * subst h p, (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_), ?_⟩
    · exact (totalDegree_subst _ (fun j => totalDegree_linearForm ((LinearMap.proj j).comp lu))).trans ((mul_one _).le.trans hD)
    · exact (totalDegree_subst _ (fun j => totalDegree_linearForm ((LinearMap.proj j).comp lv))).trans ((mul_one _).le.trans hE)
    · intro l; rw [map_mul, eval_subst, eval_subst, hg, hh]
      by_cases hl : l=i
      · simpa [hl, hf] using hp
      · rw [if_neg hl]
        by_cases hU : u l = u i
        · rw [hp0 l (fun hV => hl (hinj (Prod.ext hU hV))), mul_zero]
        · rw [hf0 l hU, zero_mul]
  let q := ∑ j : τ, (g j)^2
  have hq i (c : K) : eval (c • x i) q = c^2 := by
    have hp j : eval (c • x i) (g j) = c * u i j := by
      dsimp only [g]; rw [eval_linearForm]
      change lu (c • x i) j = _
      rw [map_smul, show lu (x i) = u i from hui i]; rfl
    simp [q, hp, mul_pow, ← Finset.mul_sum, hu]
  let sc : Fin (k+1) → K := fun j => ((j.val+1 : ℕ) : K)
  have hsc j : sc j ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hin : Function.Injective (fun j => sc j ^ 2) := by
    intro a b h'
    simp only [sc, ← Nat.cast_pow, Nat.cast_inj, Nat.pow_left_inj (by decide : 2≠0)] at h'
    exact Fin.ext (by omega)
  have hdq : q.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le; intro j _
    apply (totalDegree_pow _ _).trans
    exact (Nat.mul_le_mul_left 2 (totalDegree_linearForm _)).trans_eq (mul_one 2)
  rw [show Fintype.card ι*(k+1) = Fintype.card (ι × Fin (k+1)) by simp]
  apply RayRank.card_le_filtered_finrank (fun e : ι × Fin (k+1) => ρ ∘ (sc e.2 • x e.1)) φ
    (fun f hf e => by simpa [x,smul_smul] using hk f hf e.1 (sc e.2 * r e.1))
  rintro ⟨i,j⟩
  obtain ⟨f,hD,hf⟩ := RayRank.scaled_selectors x hs q sc (fun j => sc j^2) hsc hin (fun i j => hq i (sc j)) i j
  refine ⟨map ρ f, (totalDegree_map_le _ _).trans (hD.trans ?_), ?_⟩
  · simp only [Fintype.card_fin, Nat.add_sub_cancel]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left k hdq).trans_eq (Nat.mul_comm _ _)) _
  · rintro ⟨a,b⟩
    rw [← map_eval, hf]
    split <;> simp_all
end Erdos1083.AngularFieldRank
end File_AngularFieldRank

section File_SphericalAngular
/-  # Actual spherical angular rays in the affine split chart -/
namespace Erdos1083.SphericalCoordinates
open scoped RealInnerProductSpace BigOperators
open WittStereographic MvPolynomial AngularFieldRank
variable {d : ℕ}
noncomputable def residual (p q : E (d+1)) : E (d+1) := q - ⟪p,q⟫ • p
noncomputable def radial (p q : E (d+1)) : E (d+1) := ‖residual p q‖⁻¹ • residual p q
theorem norm_sq_residual {p q : E (d+1)} (hp : ‖p‖=1) (hq : ‖q‖=1) :
    ‖residual p q‖^2 = 1-⟪p,q⟫^2 := by
  rw [residual, norm_sub_sq_real, real_inner_smul_right, real_inner_comm p q]
  simp [norm_smul, hp, hq]; ring
theorem residual_ne_zero {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {p q : E (d+1)} (ha : p∈P) (hb : q∈P) (hne : p≠q) : residual p q ≠ 0 := by
  intro he
  have hs := norm_sq_residual (hp _ ha) (hp _ hb)
  rw [he, norm_zero, zero_pow (by decide)] at hs
  exact dot_sq_ne_one hp hn ha hb hne (by linarith)
theorem norm_radial {p q : E (d+1)} (h : residual p q ≠ 0) : ‖radial p q‖ = 1 := by
  simp [radial, norm_smul, h]
theorem radial_sum_sq {p q : E (d+1)} (h : residual p q ≠ 0) : ∑ j, (radial p q j)^2 = 1 := by
  have hs := real_inner_self_eq_norm_sq (radial p q)
  rw [EuclideanSpace.inner_eq_star_dotProduct, norm_radial h] at hs
  simpa [dotProduct,sq] using hs
theorem eq_dot_of_chord {P : Finset (E (d+1))} (hp : UnitCloud P)
    {p q : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (hb : q∈P×ˢP) (he : dist p.1 q.1 = dist p.2 q.2) :
    ⟪p.1,q.1⟫ = ⟪p.2,q.2⟫ := by
  have hx := norm_sub_sq_real p.1 q.1
  have hy := norm_sub_sq_real p.2 q.2
  obtain ⟨h1,h2⟩ := Finset.mem_product.mp ha
  obtain ⟨h3,h4⟩ := Finset.mem_product.mp hb
  rw [dist_eq_norm,dist_eq_norm] at he
  simp only [hp _ h1, hp _ h2, hp _ h3, hp _ h4] at hx hy
  rw [he] at hx
  linarith
theorem norm_residual_eq {P : Finset (E (d+1))} (hp : UnitCloud P)
    {p q : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (hb : q∈P×ˢP) (he : dist p.1 q.1 = dist p.2 q.2) :
    ‖residual p.1 q.1‖ = ‖residual p.2 q.2‖ := by
  have h := eq_dot_of_chord hp ha hb he
  have hx := norm_sq_residual (hp _ (Finset.mem_product.mp ha).1) (hp _ (Finset.mem_product.mp hb).1)
  have hy := norm_sq_residual (hp _ (Finset.mem_product.mp ha).2) (hp _ (Finset.mem_product.mp hb).2)
  rw [h] at hx
  nlinarith [norm_nonneg (residual p.1 q.1), norm_nonneg (residual p.2 q.2)]
noncomputable def radialPair (p q : E (d+1) × E (d+1)) : E (d+1) × E (d+1) :=
  (radial p.1 q.1, radial p.2 q.2)
theorem label_radialPair {P : Finset (E (d+1))} (hp : UnitCloud P) (R : Frame d)
    {p q : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (hb : q∈P×ˢP) (he : dist p.1 q.1 = dist p.2 q.2) :
    label R (radialPair p q) = ‖residual p.1 q.1‖⁻¹ • (label R q - ⟪p.1,q.1⟫ • label R p) := by
  apply Prod.ext
  · change frameSplit R _ = _
    simp [label, radialPair, radial, residual]
  · change frameSplit R _ = _
    simp [label, radialPair, radial, residual, eq_dot_of_chord hp ha hb he]
    exact congrArg (fun c : ℝ => c⁻¹ • ((frameSplit R) q.2 - ⟪p.2,q.2⟫ • (frameSplit R) p.2))
      (by simpa [residual, eq_dot_of_chord hp ha hb he] using (norm_residual_eq hp ha hb he).symm)
theorem lift_norm_left_ne_zero {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p∈P×ˢP) :
    dot (B d) (lift (B d) (affine R p)).1 (lift (B d) (affine R p)).1 ≠ 0 := by
  have hw := hg.pair _ (Finset.mem_product.mp ha).1 _ (Finset.mem_product.mp ha).2
  rw [affine, lift_chart _ (label_null hp R ha) hw]
  change dot (B d) ((weight (label R p))⁻¹ • (frameSplit R p.1)) ((weight (label R p))⁻¹ • (frameSplit R p.1)) ≠ 0
  have hf (c : ℝ) (z : ℝ × V d) : dot (B d) (c•z) (c•z) = c^2 * dot (B d) z z := by simp [dot]; ring
  rw [hf, dot_frame, real_inner_self_eq_norm_sq, hp _ (Finset.mem_product.mp ha).1]
  simp [hw]
noncomputable def recover {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p : E (d+1) × E (d+1)} (ha : p∈P×ˢP) :
    (Coord d → ℝ) →ₗ[ℝ] (V (d+1) × V (d+1)) :=
  let e := angularEquiv (B d) (affine R p) (lift_norm_left_ne_zero hp hg ha)
  let l := (frameSplit R).symm.trans (WithLp.linearEquiv 2 ℝ (V (d+1)))
  ((l.prodCongr l).toLinearMap.comp (angularSpace (B d) (lift (B d) (affine R p))).subtype).comp <|
    e.symm.toLinearMap.comp (pack d).symm.toLinearMap
noncomputable def unitScale (R : Frame d) (p q : E (d+1) × E (d+1)) : ℝ :=
  ‖residual p.1 q.1‖⁻¹ * weight (label R q)
theorem recover_secant {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p q : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (hb : q∈P×ˢP)
    (he : dist p.1 q.1 = dist p.2 q.2) :
    recover hp hg ha (unitScale R p q • (pairPoint R q - pairPoint R p)) =
      ((radial p.1 q.1).ofLp, (radial p.2 q.2).ofLp) := by
  let z := affine R p
  let u := label R (radialPair p q)
  have wp := hg.pair _ (Finset.mem_product.mp ha).1 _ (Finset.mem_product.mp ha).2
  have wq := hg.pair _ (Finset.mem_product.mp hb).1 _ (Finset.mem_product.mp hb).2
  have hdot : compactPair (B d) (label R p) (label R q) = 0 := by
    simp [compactPair, label, dot_frame, eq_dot_of_chord hp ha hb he]
  have hu : u ∈ angularSpace (B d) (lift (B d) z) := by
    dsimp only [z, affine]; rw [angularSpace_lift_chart _ (label_null hp R ha) wp]
    rw [show u = ‖residual p.1 q.1‖⁻¹ • (label R q - ⟪p.1,q.1⟫ • label R p) from label_radialPair hp R ha hb he]
    apply Submodule.smul_mem
    have ht := tangent_of_equal_dot (B d) (p := label R p) (q := label R q)
      (by simp [label, dot_frame, hp _ (Finset.mem_product.mp ha).1])
      (by simp [label, dot_frame, hp _ (Finset.mem_product.mp ha).2]) hdot
    simpa [label, dot_frame] using ht
  let e := angularEquiv (B d) z (lift_norm_left_ne_zero hp hg ha)
  have hmm : e ⟨u,hu⟩ = unitScale R p q • (affine R q - z) := by
    change angularMap z u = _
    rw [show u = ‖residual p.1 q.1‖⁻¹ • (label R q - ⟪p.1,q.1⟫ • label R p) from label_radialPair hp R ha hb he, map_smul]
    dsimp only [z,affine]
    rw [angularMap_secant wp wq, smul_smul, unitScale]
  have hback : e.symm (unitScale R p q • (affine R q - z)) = ⟨u,hu⟩ := e.symm_apply_eq.mpr hmm.symm
  have hpack : (pack d).symm (unitScale R p q • (pairPoint R q - pairPoint R p)) = unitScale R p q • (affine R q-z) := by
    rw [map_smul,map_sub]; rfl
  change (((frameSplit R).symm.trans (WithLp.linearEquiv 2 ℝ (V (d+1)))).prodCongr
    ((frameSplit R).symm.trans (WithLp.linearEquiv 2 ℝ (V (d+1)))))
      ((e.symm ((pack d).symm _)).val) = _
  rw [hpack,hback]
  simp [u,label,radialPair]
noncomputable def siteSlope (R : Frame d) (p : E (d+1)) : E (d+1) →ₗ[ℝ] V d :=
  (LinearMap.snd ℝ ℝ (V d)).comp (frameSplit R).toLinearMap -
  ((LinearMap.fst ℝ ℝ (V d)).comp (frameSplit R).toLinearMap).smulRight (site R p)
@[simp] theorem siteSlope_self (R : Frame d) (p : E (d+1)) (h : R p 0 ≠ 0) : siteSlope R p p = 0 := by
  change (fun j : Fin d => R p j.succ) - R p 0 • ((R p 0)⁻¹ • (fun j => R p j.succ)) = 0
  simp [smul_smul, h]
theorem siteSlope_radial (R : Frame d) (p q : E (d+1)) (hp : R p 0 ≠ 0) (hq : R q 0 ≠ 0) :
    siteSlope R p (radial p q) = (‖residual p q‖⁻¹ * R q 0) • (site R q - site R p) := by
  rw [radial, map_smul, show siteSlope R p (residual p q) = siteSlope R p q by
    simp [residual, siteSlope_self R p hp], ← smul_smul]
  congr 1
  change (fun j : Fin d => R q j.succ) - R q 0 • site R p = R q 0 • _
  rw [smul_sub]; congr 1
  simp [site,smul_smul,hq]
theorem reconstruct_radial (p q : E (d+1)) : ‖residual p q‖ • radial p q + ⟪p,q⟫ • p = q := by
  by_cases h : residual p q = 0
  · simpa [radial,h] using (sub_eq_zero.mp h).symm
  · simp [radial, smul_smul, residual, show q - ⟪p,q⟫ • p ≠ 0 from h]
theorem inj_source_of_same_radial {P : Finset (E (d+1))} (hp : UnitCloud P)
    {p q z : E (d+1) × E (d+1)} (hpa : p∈P×ˢP) (hq : q∈P×ˢP) (hz : z∈P×ˢP)
    (he : dist p.1 q.1=dist p.2 q.2) (hf : dist p.1 z.1=dist p.2 z.2)
    (hd : radialPair p q = radialPair p z) (hs : q.1=z.1) : q=z := by
  have hν := congrArg Prod.snd hd
  change radial p.2 q.2 = radial p.2 z.2 at hν
  have hθ := (eq_dot_of_chord hp hpa hq he).symm.trans
    ((congrArg (fun t : E (d+1) => ⟪p.1,t⟫) hs).trans (eq_dot_of_chord hp hpa hz hf))
  have hr := (norm_residual_eq hp hpa hq he).symm.trans
    ((congrArg (fun t : E (d+1) => ‖residual p.1 t‖) hs).trans (norm_residual_eq hp hpa hz hf))
  have hi := reconstruct_radial p.2 q.2
  rw [hν,hθ,hr,reconstruct_radial] at hi
  exact Prod.ext hs hi.symm
theorem card_le_radial_image {P : Finset (E (d+1))} (hp : UnitCloud P)
    {p : E (d+1) × E (d+1)} (ha : p∈P×ˢP) {Z : Finset (E (d+1) × E (d+1))}
    (hZ : Z ⊆ P×ˢP) (he : ∀ q∈Z, dist p.1 q.1=dist p.2 q.2)
    (A : Finset (E (d+1))) (hA : ∀ q∈Z, q.1∈A) {M : ℕ}
    (hcap : ∀ u, (A.filter (fun x => radial p.1 x = u)).card ≤ M) :
    Z.card ≤ M*(Z.image (radialPair p)).card := by
  classical
  apply Finset.card_le_mul_card_image
  intro u _
  apply le_trans (Finset.card_le_card_of_injOn Prod.fst _ _) (hcap u.1)
  · intro q hq
    have h := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hA _ h.1, congrArg Prod.fst h.2⟩
  · intro q hq z hz hh
    have h1 := Finset.mem_filter.mp hq
    have h2 := Finset.mem_filter.mp hz
    exact inj_source_of_same_radial hp ha (hZ h1.1) (hZ h2.1) (he _ h1.1) (he _ h2.1) (h1.2.trans h2.2.symm) hh
set_option maxHeartbeats 800000 in
open Classical in
theorem angular_mark_rank {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P) {R : Frame d} (hg : Good R P)
    {p : E (d+1) × E (d+1)} (ha : p∈P×ˢP) (Z : Finset (E (d+1) × E (d+1))) (hZ : Z ⊆ P×ˢP)
    (he : ∀ q∈Z, dist p.1 q.1=dist p.2 q.2) (hne : ∀ q∈Z, p.1≠q.1)
    (B' : Finset (E (d+1))) (hB : ∀ q∈Z, q.1∈B') {M : ℕ}
    (hcap : ∀ u, (B'.filter (fun x => radial p.1 x = u)).card ≤ M)
    {Du Dv : ℕ} (hs : Marginal (fun q : Z => (radial p.1 q.1.1).ofLp) Du)
    (ht : Marginal (fun q : Z => (radial p.2 q.1.2).ofLp) Dv)
    (ρ : ℝ →+* K) (φ : MvPolynomial (Coord d) K →ₐ[K] A)
    (hk : ∀ f : MvPolynomial (Coord d) K, φ f=0 → ∀ q∈Z, ∀ t : ℝ,
      eval (ρ ∘ (t • (pairPoint R q - pairPoint R p))) f=0) (k : ℕ) :
    Z.card*(k+1) ≤ M * Module.finrank K ((restrictTotalDegree (Coord d) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  classical
  let W := Z.image (radialPair p)
  have hchoice (i : W) : ∃ a : Z, radialPair p a = i.1 := by
    obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp i.2; exact ⟨⟨z,hz⟩,heq⟩
  choose a H using hchoice
  let u (i : W) := (radial p.1 (a i).1.1).ofLp
  let v (i : W) := (radial p.2 (a i).1.2).ofLp
  have h1 (i : W) : ((recover hp hg ha) (unitScale R p (a i) • (pairPoint R (a i) - pairPoint R p))).1 = u i :=
    congrArg Prod.fst (recover_secant hp hg ha (hZ (a i).2) (he _ (a i).2))
  have h2 (i : W) : ((recover hp hg ha) (unitScale R p (a i) • (pairPoint R (a i) - pairPoint R p))).2 = v i :=
    congrArg Prod.snd (recover_secant hp hg ha (hZ (a i).2) (he _ (a i).2))
  have hi : Function.Injective (fun i => (u i,v i)) := by
    intro i j heq; apply Subtype.ext; rw [← H i, ← H j]
    exact Prod.ext (WithLp.ofLp_injective _ (congrArg Prod.fst heq)) (WithLp.ofLp_injective _ (congrArg Prod.snd heq))
  have hmarg {y : Z → (Fin (d+1) → ℝ)} {D : ℕ} (h : Marginal y D) : Marginal (fun i : W => y (a i)) D := by
    intro i; obtain ⟨f,hD,hv,h0⟩ := h (a i); exact ⟨f,hD,hv,fun l => h0 (a l)⟩
  let zz (i : W) := pairPoint R (a i) - pairPoint R p
  let c (i : W) := unitScale R p (a i)
  let lu := (LinearMap.fst ℝ (V (d+1)) (V (d+1))).comp (recover hp hg ha)
  let lv := (LinearMap.snd ℝ (V (d+1)) (V (d+1))).comp (recover hp hg ha)
  have hU (i : W) : lu (c i • zz i) = u i := h1 i
  have hV (i : W) : lv (c i • zz i) = v i := h2 i
  have hx (i : W) : ∑ j, (u i j)^2 = 1 := by
    apply radial_sum_sq
    exact residual_ne_zero hp hn (Finset.mem_product.mp ha).1 (Finset.mem_product.mp (hZ (a i).2)).1 (hne _ (a i).2)
  have hsu : Marginal u Du := hmarg (y := fun q : Z => (radial p.1 q.1.1).ofLp) hs
  have hsv : Marginal v Dv := hmarg (y := fun q : Z => (radial p.2 q.1.2).ofLp) ht
  have hr := recovered_rank (ι := W) (σ := Coord d) (τ := Fin (d+1)) (ν := Fin (d+1))
    (K := ℝ) (L := K) (A := A) zz c u v lu lv hU hV hx hi hsu hsv ρ φ
    (fun f hf i t => hk f hf _ (a i).2 t) k
  refine (Nat.mul_le_mul_right _ (card_le_radial_image hp ha hZ he B' hB hcap)).trans ?_
  rw [Nat.mul_assoc]
  simpa [W] using Nat.mul_le_mul_left M hr
end Erdos1083.SphericalCoordinates
end File_SphericalAngular

section File_Sphere3CountInput
/-  # Labelled pin counts in the spherical three-space chart -/
namespace Erdos1083.Sphere3RowSupply
open SphericalCoordinates MvPolynomial Filter
attribute [local instance low] Classical.propDecidable
def GoodPinSupply : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∀ᶠ n : ℕ in atTop,
    ∀ (Q : Finset (E 4)) (R : Frame 3), UnitCloud Q → (∀ x ∈ Q, R x 0 ≠ 0) →
      Set.InjOn (site R) (Q : Set (E 4)) → Q.card ≤ n → n ≤ 4 * Q.card →
      (distinctDistances Q : ℝ) ≤ (n : ℝ) ^ (2/3 : ℝ) →
      ∃ (G : Finset (E 4)) (B : ℕ), G ⊆ Q ∧ Q.card ≤ 2 * G.card ∧
        (∀ p ∈ G, 8 * (Q.filter fun x => (site R x - site R p) 0 = 0).card ≤ Q.card) ∧
        (∀ p ∈ G, ∀ f : MvPolynomial (Fin 2) ℝ, f ≠ 0 →
          (Q.filter fun x => (site R x - site R p) 0 ≠ 0 ∧
            eval (fun j : Fin 2 => ((site R x - site R p) 0)⁻¹ * (site R x - site R p) j.succ) f = 0).card ≤
                B * f.totalDegree) ∧
        16 * (B+1) + 1 ≤ ⌈(n : ℝ) ^ (2/3 + ξ)⌉₊
end Erdos1083.Sphere3RowSupply
end File_Sphere3CountInput

