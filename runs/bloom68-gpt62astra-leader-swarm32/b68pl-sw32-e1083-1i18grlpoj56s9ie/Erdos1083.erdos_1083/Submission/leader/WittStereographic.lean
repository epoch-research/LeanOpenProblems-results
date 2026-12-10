import FormalConjecturesUtil

/-! # The spherical-to-affine split quadric chart

On pairs of homogeneous sphere vectors `(u₀,u; v₀,v)` in the open `u₀ + v₀ ≠ 0`,
normalizing this linear coordinate gives the standard Witt chart of the projective
null quadric. All the identities involving the chart are polynomial or rational and work
over any characteristic-zero field with a symmetric bilinear form.
-/

namespace Erdos1083.WittStereographic

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]

/-- Two homogeneous sphere coordinates with the first coordinate distinguished on each side. -/
abbrev HomPair (K E : Type*) := (K × E) × (K × E)

/-- Compactification chart's homogenizing form. -/
def weight (p : HomPair K E) : K := p.1.1 + p.2.1

/-- The normalized affine coordinates on the open `weight ≠ 0`. -/
noncomputable def chart (p : HomPair K E) : E × E :=
  ((weight p)⁻¹ • p.1.2, (weight p)⁻¹ • p.2.2)

variable (B : LinearMap.BilinForm K E)

/-- Ordinary bilinear dot product after adding one square coordinate. -/
def dot (p q : K × E) : K := p.1 * q.1 + B p.2 q.2

/-- Compact split pairing. -/
def compactPair (p q : HomPair K E) : K := dot B p.1 q.1 - dot B p.2 q.2

/-- Affine split quadratic form. -/
def flatQuad (z : E × E) : K := B z.1 z.1 - B z.2 z.2

/-- A quadratic lift from the Witt chart to homogeneous sphere-pair coordinates. -/
noncomputable def lift (z : E × E) : HomPair K E :=
  (((1 - flatQuad B z) / 2, z.1), ((1 + flatQuad B z) / 2, z.2))

@[simp] theorem weight_lift (z : E × E) : weight (lift B z) = 1 := by
  simp only [weight, lift]; ring

@[simp] theorem chart_lift (z : E × E) : chart (lift B z) = z := by
  simp only [chart, weight_lift, inv_one, one_smul]
  rfl

@[simp] theorem compactPair_self_lift (z : E × E) : compactPair B (lift B z) (lift B z) = 0 := by
  simp only [compactPair, lift, dot, flatQuad]; ring

/-- Both inverses are exact after homogenizing by the chart weight. -/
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

/-- Bilinear product of two lifted points detects their affine null-secant relation. -/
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

/-- On the chart, equality of physical sphere inner products is exactly a null difference.
For unit data this is equivalent to equality of spherical chord lengths. -/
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

/-- At an affine red label `z`, the coordinate map on ambient direction vectors is linear.
On the quadric tangent hyperplane it factors through the projective tangent quotient. -/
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
/-- For finite chart labels this map takes a spherical (homogeneous) representative to the
corresponding affine secant vector, up to the nonzero weight. -/
theorem angularMap_eq_smul_sub_chart (z : E × E) {p : HomPair K E} (hp : weight p ≠ 0) :
    angularMap z p = weight p • (chart p - z) := by
  apply Prod.ext <;> simp [angularMap, chart, smul_sub, smul_smul, hp]

omit [CharZero K] in
/-- Subtracting any multiple of the distinguished red homogeneous point leaves its image
unchanged. This includes the unit-sphere tangent representatives of blue neighbors. -/
theorem angularMap_secant {p q : HomPair K E} (hp : weight p ≠ 0) (hq : weight q ≠ 0) (c : K) :
    angularMap (chart p) (q - c • p) = weight q • (chart q - chart p) := by
  rw [map_sub, map_smul, angularMap_eq_smul_sub_chart _ hp, sub_self, smul_zero, smul_zero,
    sub_zero, angularMap_eq_smul_sub_chart _ hq]

/-- Ambient extension of the tangent-quadratic identity; on the tangent hyperplane the
correction term vanishes. Thus the conversion of angular null cones is projectively linear. -/
theorem flatQuad_angularMap (hB : B.IsSymm) (z : E × E) (u : HomPair K E) :
    flatQuad B (angularMap z u) = compactPair B u u - 2 * weight u * compactPair B (lift B z) u := by
  obtain ⟨x, y⟩ := z
  obtain ⟨⟨a, v⟩, b, w⟩ := u
  simp only [angularMap, flatQuad, compactPair, lift, weight, dot, LinearMap.coe_mk,
    AddHom.coe_mk, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← hB.eq x v, ← hB.eq y w]
  ring

/-- Product of the two fixed-pin sphere tangents, in homogeneous coordinates. -/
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

/-- The map on genuine sphere-pair tangent directions preserves the split quadratic form. -/
theorem flatQuad_angularMap_of_mem (hB : B.IsSymm) (z : E × E)
    {u : HomPair K E} (hu : u ∈ angularSpace B (lift B z)) :
    flatQuad B (angularMap z u) = compactPair B u u := by
  rw [flatQuad_angularMap B hB, compactPair_of_mem B hu, mul_zero, sub_zero]

/-- On the compact quadric's homogeneous tangent, the unique kernel is the red radial line. -/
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

/-- After restricting to sphere tangent pairs (so the red norm is nonzero), the angular map
is injective. No spanning hypothesis on a finite set of directions is required. -/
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

/-- A direction along an affine lift, before removing its radial component. -/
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

/-- Every affine tangent vector admits a sphere-tangent representative. -/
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

/-- All-dimensional linear isomorphism from a pair of spherical tangent spaces to the
affine split space. It preserves their quadratic forms by `flatQuad_angularMap_of_mem`. -/
noncomputable def angularEquiv (z : E × E) (hp : dot B (lift B z).1 (lift B z).1 ≠ 0) :
    angularSpace B (lift B z) ≃ₗ[K] E × E :=
  LinearEquiv.ofBijective ((angularMap z).domRestrict (angularSpace B (lift B z)))
    ⟨angularMap_injective B z hp, angularMap_surjective B z hp⟩

/-- Scalar weight in the linear lift of the affine motion `x ↦ O x + t`. -/
noncomputable def motionScale (O : E ≃ₗ[K] E) (t : E) (a : K × E) : K :=
  2 * (a.1 - B (O a.2) t) / (1 + B t t)

/-- The affine isometry graph in the Witt chart extends to a compact linear graph. -/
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
/-- Preservation of the compact quadratic form. Over `ℝ` with positive `B`, the denominator
assumption `hd` is automatic. -/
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

/-- The full linear motion on compact coordinates. -/
noncomputable def motionEquiv (O : E ≃ₗ[K] E) (t : E) (hd : 1 + B t t ≠ 0) :
    (K × E) ≃ₗ[K] K × E :=
  LinearEquiv.ofBijective (motionLinear B O t) (motionLinear_bijective B O t hd)

omit [CharZero K] in
/-- A point on the compact graph belongs to the corresponding affine motion after charting. -/
theorem chart_of_compact_graph (O : E ≃ₗ[K] E) (t : E) {p : HomPair K E} (hw : weight p ≠ 0)
    (h : motionLinear B O t p.1 = p.2) : (chart p).2 = O (chart p).1 + t := by
  let c := motionScale B O t p.1
  have hc : c - p.1.1 = p.2.1 := congrArg Prod.fst h
  have hd : c = weight p := by unfold weight; linear_combination hc
  have hy : O p.1.2 + c • t = p.2.2 := congrArg Prod.snd h
  simp [chart, ← hy, hd, smul_add, smul_smul, hw]

/-- Conversely, chart points on the affine graph lift to the compact linear graph. -/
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

/-- Equivalence on actual normalized homogeneous pairs, avoiding all projective choices. -/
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

/-- Distinct Euclidean affine maps give distinct compact motions; this is the injectivity
required when transferring a moment upper bound for a list of motions. -/
theorem affine_eq_of_motionLinear_eq (hB : B.IsSymm) {O Q : E ≃ₗ[K] E} {t s : E}
    (ho : ∀ x, B (O x) (O x) = B x x) (hd : 1 + B t t ≠ 0)
    (hh : motionLinear B O t = motionLinear B Q s) (x : E) : O x + t = Q x + s := by
  let z : E × E := (x, O x + t)
  have h := compact_graph_lift B hB O t ho hd x
  rw [hh] at h
  have hw : weight (lift B z) ≠ 0 := by simp
  have hm := chart_of_compact_graph B Q s hw h
  simpa only [chart_lift, z] using hm

omit [CharZero K] in
/-- On a pair of spheres, subtracting the common inner product times the red point gives
the pair of ordinary spherical tangent representatives. -/
theorem tangent_of_equal_dot {p q : HomPair K E}
    (ha : dot B p.1 p.1 = 1) (hb : dot B p.2 p.2 = 1) (hz : compactPair B p q = 0) :
    q - dot B p.1 q.1 • p ∈ angularSpace B p := by
  have h : dot B p.1 q.1 = dot B p.2 q.2 := sub_eq_zero.mp hz
  have hh (a v : K × E) (k : K) : dot B a (v - k • a) = dot B a v - k * dot B a a := by
    simp [dot, smul_eq_mul]; ring
  change dot B p.1 (q.1 - dot B p.1 q.1 • p.1) = 0 ∧ dot B p.2 (q.2 - dot B p.1 q.1 • p.2) = 0
  simp only [hh, ha, hb, mul_one, h, sub_self, and_self]

/-- The unnormalized sphere-pair tangent space agrees with the one at its normalized lift.
In particular the previous tangent representative is in the domain of `angularEquiv`. -/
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
