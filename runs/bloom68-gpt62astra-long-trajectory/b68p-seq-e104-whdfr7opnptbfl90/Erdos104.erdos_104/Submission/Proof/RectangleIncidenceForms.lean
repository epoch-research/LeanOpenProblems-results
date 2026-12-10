import Submission.Proof.RectangleIncidenceClocks
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Closing a separated slope

A relation on *all* derivations is an equality in the module of Kähler
differentials. Commutators give the integrability condition algebraically. -/
namespace Audit104.RectangleIncidence
noncomputable section
open IntermediateField Set KaehlerDifferential
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- The three coefficients are nonzero in the original three pure algebraic
closures, and the displayed equality lives in the ambient differential module. -/
def Separated (k : Type*) [Field k] [Algebra k L] (x y z : L) : Prop :=
  ∃ A B C : L, A ∈ acl k {x} ∧ B ∈ acl k {y} ∧ C ∈ acl k {z} ∧
    A ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ A • D k L x + B • D k L y = C • D k L z

/-- A one-clock differential is closed, expressed on two arbitrary derivations. -/
theorem closed_clock [CharZero L] {x A : L} (h : A ∈ acl k {x}) (d e : Derivation k L L) :
    d A * e x = e A * d x := by
  let v := e x • d - d x • e
  have h₀ : v x = 0 := by simp [v,mul_comm]
  have hh := stationary v (s := {x}) (by simpa using h₀) h
  change e x * d A - d x * e A = 0 at hh
  linear_combination hh

/-- If the `x` and `y` coefficients have separated, closedness forces the
integrating factor on `dz` to be algebraic over `z` alone. No dimension or
algebraicity restriction is needed on the ambient extension. -/
theorem integrating_factor [CharZero L] {x y z A B C : L} (ha : A ∈ acl k {x}) (hb : B ∈ acl k {y})
    (hz : Transcendental k z)
    (h : ∀ d : Derivation k L L, A*d x + B*d y = C*d z) : C ∈ acl k {z} := by
  by_contra hbad
  obtain ⟨p,hp⟩ := Nonstationary.exists_derivation_one (show Transcendental k⟮z⟯ C from fun ha ↦ hbad (mem_acl.mpr ha))
  let d := p.restrictScalars k
  have dc : d C = 1 := hp
  have dz : d z = 0 := p.map_algebraMap (AdjoinSimple.gen k z)
  obtain ⟨e,ez⟩ := Nonstationary.exists_derivation_one hz
  have hd := congrArg d (h e)
  have he := congrArg e (h d)
  have hc := h ⁅d,e⁆
  simp only [map_add, Derivation.leibniz, smul_eq_mul] at hd he
  simp only [Derivation.commutator_apply] at hc
  have wedge : d C * e z = e C * d z := by
    linear_combination -hd + he + hc + closed_clock ha d e + closed_clock hb d e
  simp [dc,dz,ez] at wedge

/-- Assemble the actual three one-variable coefficients from the separated
ratio `a/b = u*v`. The sign convention permits writing the third summand on
the right. -/
theorem separated_of_ratio [CharZero L] {x y z a b u v : L} (hz : Transcendental k z)
    (hb : b ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hx : u ∈ acl k {x}) (hy : v ∈ acl k {y})
    (hr : a/b = u*v) (hc : ∀ d : Derivation k L L, d z = a*d x+b*d y) : Separated k x y z := by
  let C := v⁻¹ / b
  have c : C ≠ 0 := div_ne_zero (inv_ne_zero hv) hb
  have read (d : Derivation k L L) : u*d x + v⁻¹*d y = C*d z := by
    rw [hc, (div_eq_iff hb).mp hr]; dsimp only [C]; field_simp
  refine ⟨u,v⁻¹,C,hx,(acl k {y}).inv_mem hy,integrating_factor hx ((acl k {y}).inv_mem hy) hz read,
    hu,inv_ne_zero hv,c,sub_eq_zero.mp ?_⟩
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro f
  rw [map_sub,map_add,map_smul,map_smul,map_smul,sub_eq_zero]
  exact read (f.compDer (D k L))

end
end Audit104.RectangleIncidence
