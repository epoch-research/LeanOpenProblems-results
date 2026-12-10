import Submission.Proof.Work.SingularCompressed

/-! # Four Euclidean parameter charts for the singular cone witness

The two sphere variables are covered by the usual rational stereographic inverse (plus a
constant chart for the missing pole). The other three parameters are affine coordinates.
This gives a finite collection of formulas on spaces of exactly the required dimension.
-/
noncomputable section
namespace Erdos1083.SingularCompressed
open Submodule ConeAxes

section Sphere
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Use a pole as a separate constant map so all parameter domains have the SAME dimension. -/
def axisFormula (v : UnitAxis V) (pole : Bool) (z : (ℝ ∙ v.val)ᗮ) : UnitAxis V :=
  if pole then v else ⟨stereoInvFun v.property z, norm_eq_of_mem_sphere _⟩

theorem axisFormula_eq (v : UnitAxis V) (b : Bool) (z : (ℝ ∙ v.val)ᗮ) :
    (axisFormula v b z : V) = if b then v.val else
      (‖z‖^2+4)⁻¹ • ((4:ℝ) • z.val + (‖z‖^2-4) • v.val) := by
  cases b <;> simp [axisFormula, stereoInvFun_apply]

theorem axisFormula_surj (v x : UnitAxis V) : ∃ b z, axisFormula v b z = x := by
  by_cases h : x.val = v.val
  · exact ⟨true,0,Subtype.ext h.symm⟩
  · let y : Metric.sphere (0:V) 1 := ⟨x.val, mem_sphere_zero_iff_norm.mpr x.property⟩
    refine ⟨false,stereoToFun v.val x.val,Subtype.ext ?_⟩
    change (stereoInvFun v.property (stereoToFun v.val y.val) : V) = y.val
    exact congrArg (fun z : Metric.sphere (0:V) 1 ↦ z.val) (stereo_left_inv v.property (x := y) h)

end Sphere

variable {K C P N : Type*} [AddCommGroup K] [Module ℝ K]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [NormedAddCommGroup N] [InnerProductSpace ℝ N]

abbrev Dom (uP : UnitAxis P) (uN : UnitAxis N) (ν : Module.Dual ℝ (SmallSpace C)) (lam : Module.Dual ℝ K) :=
  (ℝ ∙ uP.val)ᗮ × (ℝ ∙ uN.val)ᗮ × RadicalWitness.Layout ν lam

variable (uP : UnitAxis P) (uN : UnitAxis N) (ν : Module.Dual ℝ (SmallSpace C)) (lam : Module.Dual ℝ K)
  (n₀ : SmallSpace C) (β₀ : K) (hn₀ : ν n₀ = 1) (hβ₀ : lam β₀ = 1)

/-- The explicit parameter substitution: two inverse stereographics or pole constants,
two translations on linear kernels, and the unconstrained row of the rank-one operator. -/
def atlas (bits : Bool × Bool) (p : Dom uP uN ν lam) : Chart K C P N :=
  ⟨axisFormula uP bits.1 p.1, axisFormula uN bits.2 p.2.1,
    ⟨n₀+p.2.2.1.val, β₀+p.2.2.2.1.val, p.2.2.2.2⟩⟩

include hn₀ hβ₀ in
theorem mem_base_iff_atlas (w : Chart K C P N) : (w.z.n,w.z.β) ∈ RadicalWitness.Base ν lam ↔
    ∃ bits p, atlas uP uN ν lam n₀ β₀ bits p = w := by
  constructor
  · intro h
    obtain ⟨b,u,hu⟩ := axisFormula_surj uP w.pos
    obtain ⟨c,v,hv⟩ := axisFormula_surj uN w.neg
    let e := RadicalWitness.layoutEquiv ν lam n₀ β₀ hn₀ hβ₀
    obtain ⟨z,hz⟩ := e.surjective ⟨w.z,h⟩
    have hz' := congrArg Subtype.val hz
    cases w
    exact ⟨(b,c),(u,v,z),by simp only [atlas,hu,hv,Chart.mk.injEq,true_and]; exact hz'⟩
  · rintro ⟨bits,p,rfl⟩
    exact ⟨by change ν (n₀+p.2.2.1.val) = 1; simp [hn₀,LinearMap.mem_ker.mp p.2.2.1.2],
      by change lam (β₀+p.2.2.2.1.val) = 1; simp [hβ₀,LinearMap.mem_ker.mp p.2.2.2.1.2]⟩

/-- The vector parameter domain has dimension equal to the ambient rank minus two. -/
theorem finrank_dom [FiniteDimensional ℝ C] [FiniteDimensional ℝ K]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ N] (hn : ν ≠ 0) (hl : lam ≠ 0) :
    Module.finrank ℝ (Dom uP uN ν lam) + 2 = Module.finrank ℝ (K × BigSpace C P × BigSpace C N) := by
  have hp : uP.val ≠ 0 := fun h ↦ one_ne_zero (by rw [← uP.property,h,norm_zero])
  have hN : uN.val ≠ 0 := fun h ↦ one_ne_zero (by rw [← uN.property,h,norm_zero])
  have : Nontrivial P := nontrivial_of_ne uP.val 0 hp
  have : Nontrivial N := nontrivial_of_ne uN.val 0 hN
  have h₁ := (ℝ ∙ uP.val).finrank_add_finrank_orthogonal
  have h₂ := (ℝ ∙ uN.val).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hp] at h₁
  rw [finrank_span_singleton hN] at h₂
  rw [← layout_dimension (P := P) (N := N) ν lam hn hl]
  change Module.finrank ℝ (_ × (_ × RadicalWitness.Layout ν lam)) + 2 = _
  rw [Module.finrank_prod,Module.finrank_prod]
  omega

private theorem surj_one {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Module.Dual ℝ V) (hf : f ≠ 0) :
    ∃ v, f v = 1 := by
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by simpa [Ne,LinearMap.ext_iff] using hf
  exact ⟨(f v)⁻¹ • v,by simp [hv]⟩

/-- Main atlas theorem: true flags are exactly the ones witnessed by orthogonality to and
membership in the same true null subspace, for one of FOUR explicitly parameterized families. -/
theorem exists_finite_atlas [Nontrivial P] [Nontrivial N] {I J : Type*}
    [Finite I] [Finite J] [Nonempty I] [Nonempty J] (hd : 2 ≤ Module.finrank ℝ (SmallSpace C))
    (X : I → Red K (BigSpace C P) (BigSpace C N)) (Y : J → Blue K (BigSpace C P) (BigSpace C N))
    (hφ : ∀ i, (X i).φ ≠ 0) (hU : ∀ j, (Y j).u ≠ 0) (hUV : ∀ j, ‖(Y j).u‖ = ‖(Y j).v‖) :
    ∃ (T : SmallSpace C ≃ₗᵢ[ℝ] SmallSpace C) (L : SmallSpace C →ₗ[ℝ] K)
      (ν : Module.Dual ℝ (SmallSpace C)) (lam : Module.Dual ℝ K) (n₀ : SmallSpace C) (β₀ : K),
      ν ≠ 0 ∧ lam ≠ 0 ∧ ν n₀ = 1 ∧ lam β₀ = 1 ∧ ∀ i j, Incident (X i) (Y j) ↔
        ∃ (bits : Bool × Bool) (p : Dom uP uN ν lam),
          let w := atlas uP uN ν lam n₀ β₀ bits p
          (X i).toDual ∈ (space T L w).dualAnnihilator ∧ ((Y j).a,(Y j).u,(Y j).v) ∈ space T L w := by
  obtain ⟨T,L,ν,lam,hn,hl,hs⟩ := exists_finite_subspaces hd X Y hφ hU hUV
  obtain ⟨n₀,hn₀⟩ := surj_one ν hn
  obtain ⟨β₀,hβ₀⟩ := surj_one lam hl
  refine ⟨T,L,ν,lam,n₀,β₀,hn,hl,hn₀,hβ₀,fun i j ↦ ?_⟩
  rw [hs i j]
  constructor
  · rintro ⟨w,hw,hr,hb⟩
    obtain ⟨b,p,rfl⟩ := (mem_base_iff_atlas uP uN ν lam n₀ β₀ hn₀ hβ₀ w).mp hw
    exact ⟨b,p,hr,hb⟩
  · rintro ⟨b,p,hr,hb⟩
    exact ⟨_,(mem_base_iff_atlas uP uN ν lam n₀ β₀ hn₀ hβ₀ _).mpr ⟨b,p,rfl⟩,hr,hb⟩

end Erdos1083.SingularCompressed
