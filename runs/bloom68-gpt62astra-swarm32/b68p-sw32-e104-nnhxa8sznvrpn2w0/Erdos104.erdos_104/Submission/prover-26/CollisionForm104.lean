import Submission.CommonThird104
import Submission.GenericCurvature104
import Submission.AbelCoordsSeparation104

/-! # A differential relation on the actual collision field

Only the algebraic closure of the field of the two input coordinates has rank two.
We restrict the ambient partial derivations to this stable subfield, separate there,
and lift the resulting unary-algebraic differential coefficients back to the original
collision, without imposing finite transcendence degree on its field of definition. -/

noncomputable section
namespace Erdos104.CollisionForm
open IntermediateField CollisionCurvature AbelCoords104

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Restrict a derivation to a stable intermediate field (the original derivation
only needs to be linear over `k`, not over all of `K`). -/
private def restrict {K : Type*} [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]
    (F : IntermediateField K L) (d : Derivation k L L) (hs : ∀ a ∈ F, d a ∈ F) :
    Derivation k F F where
  toFun := fun a ↦ ⟨d a, hs a a.2⟩
  map_add' := fun a b ↦ Subtype.ext (d.map_add (a : L) b)
  map_smul' := fun c a ↦ Subtype.ext (d.map_smul c (a : L))
  map_one_eq_zero' := Subtype.ext d.map_one_eq_zero
  leibniz' := fun a b ↦ Subtype.ext (d.leibniz (a : L) b)

variable {x y z : L}

private theorem basis_on_adjoin (h : AlgebraicIndependent k ![x,y])
    {u v : adjoin k {x,y}} (hu : (u : L) = x) (hv : (v : L) = y) :
    IsTranscendenceBasis k ![u,v] := by
  let K := adjoin k {x,y}
  have hvec : K.val ∘ ![u,v] = ![x,y] := by funext i; fin_cases i <;> assumption
  refine pair_basis (AlgebraicIndependent.of_comp K.val (hvec ▸ h)) ?_
  have he : adjoin k {u,v} = ⊤ := by
    apply lift_injective K
    rw [lift_adjoin, lift_top, Set.image_insert_eq, Set.image_singleton, hu,hv]
  rw [he]
  exact ⟨fun a ↦ isAlgebraic_algebraMap (⟨a,mem_top⟩ : (⊤ : IntermediateField k K))⟩

/-- Both input partial velocities are nonzero for a genuine three-element circuit. -/
private theorem nonzero_velocity [CharZero L] (d : Frame k x y)
    (hxz : AlgebraicIndependent k ![x,z]) (hyz : AlgebraicIndependent k ![y,z])
    (hz : Depends k {x,y} z) : d.X z ≠ 0 ∧ d.Y z ≠ 0 := by
  obtain ⟨P⟩ := frame_nonempty hxz
  obtain ⟨Q⟩ := frame_nonempty hyz
  exact ⟨fun h0 ↦ by simpa [Q.yy,Q.yx,h0] using d.velocity Q.Y hz,
         fun h0 ↦ by simpa [P.yy,P.yx,h0] using d.velocity P.Y hz⟩

private theorem stable [CharZero L] (T : Derivation k L L)
    (hs : ∀ t ∈ ({x,y}:Set L), T t = 0 ∨ T t = 1) :
    ∀ a ∈ algebraicClosure (adjoin k {x,y}) L, T a ∈ algebraicClosure (adjoin k {x,y}) L := by
  intro a ha
  apply mem_algebraicClosure_iff.mpr ∘ depends_iff.mp
  apply (depends_iff.mpr (mem_algebraicClosure_iff.mp ha)).apply T
  intro t ht D _
  rcases hs t ht with he | he
  · rw [he, map_zero]
  · rw [he, D.map_one_eq_zero]

set_option maxHeartbeats 400000 in
/-- From intrinsic unary curvature in a possibly large ambient algebraically closed field,
produce actual weights in that *same* field. The identity is tested against all its
`k`-derivations, even those not preserving the rank-two subfield. -/
theorem separated [CharZero k] [CharZero L] [IsAlgClosed L] (d : Frame k x y)
    (hxy : AlgebraicIndependent k ![x,y]) (hxz : AlgebraicIndependent k ![x,z])
    (hyz : AlgebraicIndependent k ![y,z]) (hz : IsAlgebraic (adjoin k {x,y}) z)
    (hJ : IsAlgebraic k⟮z⟯ (d.J z)) :
    ∃ a b g : L, a ≠ 0 ∧ b ≠ 0 ∧ g ≠ 0 ∧
      IsAlgebraic k⟮x⟯ a ∧ IsAlgebraic k⟮y⟯ b ∧ IsAlgebraic k⟮z⟯ g ∧
        ∀ D : Derivation k L L, a * D x + b * D y = g * D z := by
  let K := adjoin k {x,y}
  let F := algebraicClosure K L
  let : IsAlgClosed F := (algebraicClosure.isAlgClosure K L).1
  have : IsScalarTower k F L := .of_algebraMap_eq fun _ ↦ rfl
  let u₀ : K := ⟨x,subset_adjoin _ _ (Set.mem_insert _ _)⟩
  let v₀ : K := ⟨y,subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  let u := algebraMap K F u₀
  let v := algebraMap K F v₀
  let Z : F := ⟨z, mem_algebraicClosure_iff.mpr hz⟩
  have hF : IsTranscendenceBasis k ![u,v] := pair_basis_algebraMap F (basis_on_adjoin hxy rfl rfl)
  let X := restrict F d.X (stable d.X (by simp [d.xx,d.xy]))
  let Y := restrict F d.Y (stable d.Y (by simp [d.yx,d.yy]))
  let c : Coords k u v := ⟨X,Y,Subtype.ext d.xx,Subtype.ext d.yx,Subtype.ext d.xy,Subtype.ext d.yy⟩
  have hdep := depends_iff.mpr hz
  obtain ⟨h₁,h₂⟩ := nonzero_velocity d hxz hyz hdep
  have hX : c.M Z ≠ 0 := fun h ↦ h₁ (congrArg Subtype.val h)
  have hY : c.B Z ≠ 0 := fun h ↦ h₂ (congrArg Subtype.val h)
  have hf := CurveSeparation.curvature_identity c.M c.B (fun t ↦ (c.comm hF t).symm) Z hX hY
  have hflat : let r := c.M Z / c.B Z; c.B (c.M r / r) = 0 := hf.trans (sub_eq_zero.mpr
    (Subtype.ext (d.curvature_identity hJ)))
  obtain ⟨a,b,ha,hb,hua,hvb,hab⟩ := c.separate_ratio hF (div_ne_zero hX hY) hflat
  obtain ⟨g,hg,hzg,hform⟩ := c.form_of_ratio hF hX hY ha hb hua hvb hab
  have hM : a = g * c.M Z := by simpa only [c.M_m,c.M_b,mul_one,mul_zero,add_zero] using hform c.M
  have hB : b = g * c.B Z := by simpa only [c.B_m,c.B_b,mul_one,mul_zero,zero_add] using hform c.B
  have ham : (a : L) = g.val * d.X z := congrArg Subtype.val hM
  have hbm : (b : L) = g.val * d.Y z := congrArg Subtype.val hB
  have h₁' := unary_algebraMap (k := k) L (x := u) (y := a) hua
  have h₂' := unary_algebraMap (k := k) L (x := v) (y := b) hvb
  have h₃' := unary_algebraMap (k := k) L (x := Z) (y := g) hzg
  refine ⟨(a:L),(b:L),(g:L), (map_ne_zero (algebraMap F L)).2 ha,
    (map_ne_zero (algebraMap F L)).2 hb,(map_ne_zero (algebraMap F L)).2 hg,h₁',h₂',h₃',?_⟩
  intro D
  calc
    a.val * D x + b.val * D y = (g.val * d.X z) * D x + (g.val * d.Y z) * D y := congrArg₂ (·+·) (congrArg (·*D x) ham) (congrArg (·*D y) hbm)
    _ = g.val * (D x * d.X z + D y * d.Y z) := by ring
    _ = g.val * D z := congrArg (g.val * ·) (d.velocity D hdep).symm

end Erdos104.CollisionForm

namespace Erdos104.ESCapture.Generic
open IntermediateField Erdos104.CollisionCurvature

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [CharZero k] [CharZero L] [IsAlgClosed L]
  {u : Slot → L} {q : Fin 2 → MvPolynomial (Fin 2) E} {D : ℕ} {z : L}

/-- Actual collision sample and actual common-third circuits give a separated form
on the original three scalar wires, inside the same full ambient field. -/
theorem separated_form (h : Generic k E L u q D) (hc : CommonThird k u z) :
    ∃ w : Fin 3 → L,
      (∀ i, IsAlgebraic k⟮![u (0,0),u (1,0),z] i⟯ (w i)) ∧ (∀ i, w i ≠ 0) ∧
      ∀ T : Derivation k L L, ∑ i, w i * T (![u (0,0),u (1,0),z] i) = 0 := by
  obtain ⟨d⟩ := frame_nonempty (hc.inputPair 0)
  have hJ := h.curvature_alg z d (hc.third 0) (hc.third 1)
  obtain ⟨a,b,g,ha,hb,hg,hua,hvb,hzg,hform⟩ := CollisionForm.separated d (hc.inputPair 0)
    (hc.pair (0,0)) (hc.pair (1,0)) (hc.third 0) hJ
  refine ⟨![a,b,-g],fun i ↦ ?_,fun i ↦ ?_,fun T ↦ ?_⟩
  · fin_cases i
    · exact hua
    · exact hvb
    · exact hzg.neg
  · fin_cases i
    · exact ha
    · exact hb
    · exact neg_ne_zero.mpr hg
  · simpa [Fin.sum_univ_three,← sub_eq_add_neg] using sub_eq_zero.mpr (hform T)

end Erdos104.ESCapture.Generic
