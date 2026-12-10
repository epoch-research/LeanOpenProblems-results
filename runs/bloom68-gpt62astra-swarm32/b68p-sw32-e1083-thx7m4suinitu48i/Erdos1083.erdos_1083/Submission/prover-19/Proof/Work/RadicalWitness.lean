import Submission.Proof.Work.ConePreprocess

/-! # An exact separated witness for a split cone with a radical

The equation is `φ a + s u - t v = 0`, where `u` and `v` have equal norm.
A normalized reflection `H` carries `u` to `v`. The two other parameters
specify a rank-one operator `F = β ⊗ w`: `F u = a`, `φ ∘ F = t ∘ H - s`.
The red witness is a graph over the two normalized parameters. For a blue
label the latter two parameters are fixed, and the choice of the covector
`w` is a single affine hyperplane. All genuine flags have a unique witness.
-/
noncomputable section
namespace Erdos1083.RadicalWitness
open Submodule

variable {K U : Type*} [AddCommGroup K] [Module ℝ K] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

structure Red (K U : Type*) [AddCommGroup K] [Module ℝ K] [AddCommGroup U] [Module ℝ U] where
  φ : Module.Dual ℝ K
  s : Module.Dual ℝ U
  t : Module.Dual ℝ U

structure Blue (K U : Type*) where
  a : K
  u : U
  v : U

def Incident (x : Red K U) (y : Blue K U) : Prop := x.φ y.a + x.s y.u - x.t y.v = 0

/-- Normalize the line representative by a fixed linear functional. -/
def normRep {V : Type*} [AddCommGroup V] [Module ℝ V] (lam : Module.Dual ℝ V) (v : V) : V :=
  (lam v)⁻¹ • v

@[simp] theorem apply_normRep {V : Type*} [AddCommGroup V] [Module ℝ V] (lam : Module.Dual ℝ V) (v : V)
    (hv : lam v ≠ 0) : lam (normRep lam v) = 1 := by simp [normRep, hv]

private def H (n : U) : U ≃ₗᵢ[ℝ] U := (ℝ ∙ n)ᗮ.reflection

private theorem ref_congr (L M : Submodule ℝ U) [L.HasOrthogonalProjection] [M.HasOrthogonalProjection] (he : L = M) : L.reflection = M.reflection := by
  cases he; rfl

private theorem H_normRep (ν : Module.Dual ℝ U) (u v : U) (hu : ‖u‖ = ‖v‖)
    (hn : ν (u-v) ≠ 0) : H (normRep ν (u-v)) u = v := by
  have hs : ℝ ∙ normRep ν (u-v) = ℝ ∙ (u-v) := span_singleton_smul_eq (inv_ne_zero hn).isUnit _
  have he := ref_congr (ℝ ∙ normRep ν (u-v))ᗮ (ℝ ∙ (u-v))ᗮ (congrArg orthogonal hs)
  rw [H, he]
  exact reflection_sub hu

/-- The ambient arrays. The first two entries are restricted by one independent normalization each. -/
@[ext] structure Witness (K U : Type*) [AddCommGroup U] [Module ℝ U] where
  n : U
  β : K
  w : Module.Dual ℝ U

def Base (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) : Set (U × K) :=
  {p | ν p.1 = 1 ∧ lam p.2 = 1}

def redValue (x : Red K U) (n : U) (β : K) : Module.Dual ℝ U :=
  (x.φ β)⁻¹ • (x.t.comp (H n).toLinearEquiv.toLinearMap - x.s)

def redSet (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (x : Red K U) : Set (Witness K U) :=
  {z | (z.n,z.β) ∈ Base ν lam ∧ x.φ z.β ≠ 0 ∧ z.w = redValue x z.n z.β}

def blueSet (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (y : Blue K U) : Set (Witness K U) :=
  {z | z.n = normRep ν (y.u-y.v) ∧ z.β = normRep lam y.a ∧ z.w y.u = lam y.a}

/-- Every blue witness's reflection sends the source component to the target component. -/
theorem reflection_on_blue (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (y : Blue K U)
    (hu : ‖y.u‖ = ‖y.v‖) (hn : ν (y.u - y.v) ≠ 0) {z : Witness K U}
    (hz : z ∈ blueSet ν lam y) : (ℝ ∙ z.n)ᗮ.reflection y.u = y.v := by
  change H z.n y.u = y.v
  rw [hz.1]
  exact H_normRep _ _ _ hu hn

def canonical (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (x : Red K U) (y : Blue K U) : Witness K U :=
  let n := normRep ν (y.u-y.v)
  let β := normRep lam y.a
  ⟨n, β, redValue x n β⟩

private theorem redValue_eval (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (x : Red K U) (y : Blue K U)
    (hu : ‖y.u‖ = ‖y.v‖) (hn : ν (y.u-y.v) ≠ 0) (ha : lam y.a ≠ 0) (hp : x.φ y.a ≠ 0) :
    redValue x (normRep ν (y.u-y.v)) (normRep lam y.a) y.u = lam y.a ↔ Incident x y := by
  simp only [redValue, LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, H_normRep ν y.u y.v hu hn]
  simp only [normRep, map_smul, smul_eq_mul, Incident]
  field_simp [hp,ha]
  constructor <;> intro h <;> linarith

/-- Membership is precisely incidence and equality to the canonical witness. -/
theorem mem_inter_iff (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (x : Red K U) (y : Blue K U)
    (hu : ‖y.u‖ = ‖y.v‖) (hn : ν (y.u-y.v) ≠ 0) (ha : lam y.a ≠ 0) (hp : x.φ y.a ≠ 0)
    (z : Witness K U) : z ∈ redSet ν lam x ∩ blueSet ν lam y ↔ z = canonical ν lam x y ∧ Incident x y := by
  have hev := redValue_eval ν lam x y hu hn ha hp
  change (_ ∧ _ ∧ _) ∧ _ ∧ _ ∧ _ ↔ _
  constructor
  · rintro ⟨⟨_, _, hw⟩, hn', hb', hz⟩
    have hw' := hw.trans (congrArg₂ (redValue x) hn' hb')
    exact ⟨Witness.ext hn' hb' hw', hev.mp (by rwa [← hw'])⟩
  · rintro ⟨rfl, h⟩
    refine ⟨⟨⟨apply_normRep _ _ hn, apply_normRep _ _ ha⟩, ?_, rfl⟩, rfl, rfl, hev.mpr h⟩
    simpa [canonical,normRep,ha] using hp

/-- The actual rank-one map of a witness. -/
def operator (z : Witness K U) : U →ₗ[ℝ] K := z.w.smulRight z.β

theorem rank_one_on_blue (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (y : Blue K U)
    (ha : lam y.a ≠ 0) {z : Witness K U} (hz : z ∈ blueSet ν lam y) :
    (operator z) y.u = y.a ∧ Module.finrank ℝ (LinearMap.range (operator z)) = 1 := by
  obtain ⟨_, hb, hw⟩ := hz
  have hw₀ : z.w ≠ 0 := by intro he; exact ha (by rw [← hw, he]; rfl)
  have hb₀ : z.β ≠ 0 := by
    intro he
    have hh := apply_normRep lam y.a ha
    rw [← hb,he, map_zero] at hh
    exact zero_ne_one hh
  refine ⟨?_, ?_⟩
  · change (z.w y.u) • z.β = y.a
    simp [hw,hb,normRep,smul_smul,ha]
  · rw [operator, LinearMap.range_smulRight_apply hw₀, finrank_span_singleton hb₀]

theorem comp_operator_on_red (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (x : Red K U)
    {z : Witness K U} (hz : z ∈ redSet ν lam x) :
    x.φ.comp (operator z) = x.t.comp (ℝ ∙ z.n)ᗮ.reflection.toLinearEquiv.toLinearMap - x.s := by
  obtain ⟨_, hβ, hw⟩ := hz
  ext u
  change x.φ (z.w u • z.β) = x.t (H z.n u) - x.s u
  rw [hw,redValue,map_smul]
  change ((x.φ z.β)⁻¹ * (x.t (H z.n u) - x.s u)) * x.φ z.β = _
  field_simp [hβ]

/-- Simultaneous linear shearing on the two sides, with contragredient isometry. -/
def transportRed (T : U ≃ₗᵢ[ℝ] U) (L : U →ₗ[ℝ] K) (x : Red K U) : Red K U :=
  ⟨x.φ, (x.s - x.φ.comp L).comp T.symm.toLinearEquiv.toLinearMap, x.t⟩

def transportBlue (T : U ≃ₗᵢ[ℝ] U) (L : U →ₗ[ℝ] K) (y : Blue K U) : Blue K U :=
  ⟨y.a + L y.u, T y.u, y.v⟩

@[simp] theorem incident_transport_iff (T : U ≃ₗᵢ[ℝ] U) (L : U →ₗ[ℝ] K) (x : Red K U) (y : Blue K U) :
    Incident (transportRed T L x) (transportBlue T L y) ↔ Incident x y := by
  simp [Incident,transportRed,transportBlue]

/-- The finite chart, with all coordinate changes exposed. -/
theorem exists_finite_chart {I J : Type*} [Finite I] [Finite J] [Nonempty I]
    (hd : 2 ≤ Module.finrank ℝ U) (X : I → Red K U) (Y : J → Blue K U)
    (hφ : ∀ i, (X i).φ ≠ 0) (hu : ∀ j, (Y j).u ≠ 0) (hUV : ∀ j, ‖(Y j).u‖ = ‖(Y j).v‖) :
    ∃ (T : U ≃ₗᵢ[ℝ] U) (L : U →ₗ[ℝ] K) (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K),
      ∀ i j z, z ∈ redSet ν lam (transportRed T L (X i)) ∩ blueSet ν lam (transportBlue T L (Y j)) ↔
        z = canonical ν lam (transportRed T L (X i)) (transportBlue T L (Y j)) ∧ Incident (X i) (Y j) := by
  obtain ⟨T,hT⟩ := ConePreprocess.exists_isometry_forall_ne hd (fun j ↦ (Y j).u) (fun j ↦ (Y j).v) hu
  obtain ⟨L,hL,ha⟩ := ConePreprocess.exists_shear_and_shift_ne_zero (fun i ↦ (X i).φ)
    (fun j ↦ (Y j).a) (fun j ↦ (Y j).u) hφ hu
  obtain ⟨ν,hν⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun j ↦ T (Y j).u - (Y j).v)
    (fun j ↦ sub_ne_zero.mpr (hT j))
  obtain ⟨lam,hlam⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun j ↦ (Y j).a + L (Y j).u) ha
  refine ⟨T,L,ν,lam,fun i j z ↦ ?_⟩
  rw [mem_inter_iff ν lam _ _ (by simpa [transportBlue] using hUV j) (hν j) (hlam j) (hL i j),
    incident_transport_iff]

section Layout

variable (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) (n₀ : U) (b₀ : K)

abbrev Layout (ν : Module.Dual ℝ U) (lam : Module.Dual ℝ K) :=
  (LinearMap.ker ν) × (LinearMap.ker lam) × Module.Dual ℝ U

/-- Translate the two normalized points to get product-vector-space coordinates. -/
def layoutEquiv (hn₀ : ν n₀ = 1) (hb₀ : lam b₀ = 1) :
    Layout ν lam ≃ {z : Witness K U // (z.n, z.β) ∈ Base ν lam} where
  toFun p := ⟨⟨n₀+p.1.val, b₀+p.2.1.val, p.2.2⟩, by
    have h1 := LinearMap.mem_ker.mp p.1.2; have h2 := LinearMap.mem_ker.mp p.2.1.2
    exact ⟨by simp [hn₀,h1], by simp [hb₀,h2]⟩⟩
  invFun z := (⟨z.1.n-n₀, by rw [LinearMap.mem_ker, map_sub,z.2.1,hn₀,sub_self]⟩,
    ⟨z.1.β-b₀, by rw [LinearMap.mem_ker, map_sub,z.2.2,hb₀,sub_self]⟩, z.1.w)
  left_inv p := by ext <;> simp
  right_inv z := by ext <;> simp

private theorem ker_dim {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : Module.Dual ℝ V) (hf : f ≠ 0) : 1 + Module.finrank ℝ (LinearMap.ker f) = Module.finrank ℝ V := by
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by simpa [Ne,LinearMap.ext_iff] using hf
  have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun t ↦
    ⟨(t / f v) • v, by simp [hv]⟩
  have hh := f.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self] at hh
  exact hh

/-- The parameter space has the nominal dimension `2 dim U + dim K - 2` with no natural
subtraction ambiguity. The red graph has the same base except for the `U*` factor. -/
theorem layout_finrank [FiniteDimensional ℝ U] [FiniteDimensional ℝ K] (hn : ν ≠ 0) (hl : lam ≠ 0) :
    Module.finrank ℝ (Layout ν lam) + 2 = 2 * Module.finrank ℝ U + Module.finrank ℝ K := by
  simp only [Layout, Module.finrank_prod, Subspace.dual_finrank_eq]
  have h1 := ker_dim ν hn; have h2 := ker_dim lam hl
  omega

/-- The direction space of `w u = c` has dimension `dim U - 1` for nonzero `u`. -/
theorem blue_direction_finrank [FiniteDimensional ℝ U] (u : U) (hu : u ≠ 0) :
    1 + Module.finrank ℝ (LinearMap.ker (Module.Dual.eval ℝ U u)) = Module.finrank ℝ U := by
  have he : Module.Dual.eval ℝ U u ≠ 0 := by
    intro h
    obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) (fun _ : Unit ↦ u) (fun _ ↦ hu)
    exact hf () (by change Module.Dual.eval ℝ U u f = 0; rw [h]; rfl)
  simpa [Subspace.dual_finrank_eq] using ker_dim (Module.Dual.eval ℝ U u) he

end Layout

end Erdos1083.RadicalWitness
