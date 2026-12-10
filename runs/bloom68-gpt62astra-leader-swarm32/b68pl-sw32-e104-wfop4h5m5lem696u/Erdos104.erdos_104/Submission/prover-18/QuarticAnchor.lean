import Submission.TwoSnapshot
import Submission.ClosedTensor

/-! # Recovering finite quartic records from anchored secants

Each mutable record has two snapshots on a fixed plane quartic.  One true neighboring
record, frozen as a parameter at both snapshots, and its stationary third point
ensure that all coordinates of the mutable record are algebraic over its first
abscissa. This allows the independent-secant obstruction to be applied directly in
the ambient joint field, without giving either record field or any degree estimates.
-/

namespace Erdos104.QuarticAnchor
open Polynomial GenericSecant SecantProduct QuarticTangent
open scoped IntermediateField TensorProduct

variable {k S M : Type*} [Field k] [IsAlgClosed k] [Field S] [Algebra k S]
   [Field M] [Algebra k M]

/-- No scalar extension of this curve contains a whole line through a ground point:
its slope would annihilate the nonzero top form and hence already be in `k`. -/
lemma section_ne {p : k[X][X]} (hp : Irreducible p) (hY : 2 ≤ p.natDegree) {d : ℕ}
    (hB : Bounded p d) (hS : slopePoly p d ≠ 0) (a b : k) (m : S) :
    lineSection (baseExtend S p) m (algebraMap k S b - m * algebraMap k S a) ≠ 0 := by
  intro hz
  let j := algebraMap k S b - m * algebraMap k S a
  have eq : lineSection (baseExtend S p) m j = p.eval₂ (mapRingHom (algebraMap k S)) (C m*X+C j) := by
    rw [lineSection, baseExtend, Polynomial.eval_map]
  have es := (line_degree p hB (algebraMap k S) m j).2
  rw [←eq, hz] at es
  obtain ⟨u, rfl⟩ := alg_is_ground (show IsAlgebraic k m from ⟨_, hS, by simpa [aeval_def] using es.symm⟩)
  rw [←map_mul, ←map_sub, ←ground_line, Polynomial.map_eq_zero_iff (algebraMap k S).injective] at hz
  exact not_a_line p hp hY _ _ hz

/-- A primitive curve has nonzero vertical fiber even at an extension-field abscissa. -/
lemma fiber_ne {p : k[X][X]} (hp : Irreducible p) (hy : 2 ≤ p.natDegree) (x : S) :
    p.map (aeval x).toRingHom ≠ 0 := by
  by_cases h : IsAlgebraic k x
  · obtain ⟨a, rfl⟩ := alg_is_ground h
    rw [fiber_at_ground]
    exact ((Polynomial.map_eq_zero_iff (algebraMap k S).injective).not).2 (ground_fiber_ne p (hp.isPrimitive (by omega)) _)
  · exact ((Polynomial.map_eq_zero_iff (transcendental_iff_injective.mp h)).not).2 hp.ne_zero

variable [Algebra S M] [IsScalarTower k S M]

omit [IsAlgClosed k] in
lemma coeff_comp (x : S) : (algebraMap S M).comp (aeval x : k[X] →ₐ[k] S).toRingHom =
    (aeval (algebraMap S M x) : k[X] →ₐ[k] M).toRingHom := by
  apply Polynomial.ringHom_ext <;> simp [← IsScalarTower.algebraMap_apply k S M]

lemma ordinate {p : k[X][X]} (hp : Irreducible p) (hy : 2 ≤ p.natDegree)
    (x : S) {v : M} (hv : On p (algebraMap S M x) v) : IsAlgebraic S v := by
  refine ⟨_, fiber_ne hp hy x, ?_⟩
  rwa [aeval_def, eval₂_map, coeff_comp]

omit [IsAlgClosed k] in
lemma eval_section (p : k[X][X]) (u : M) (m j : S) :
    aeval u (lineSection (baseExtend S p) m j) =
      p.eval₂ (aeval u).toRingHom (algebraMap S M m * u + algebraMap S M j) := by
  have eq : (aeval u : S[X] →ₐ[S] M).toRingHom.comp (mapRingHom (algebraMap k S)) =
      (aeval u : k[X] →ₐ[k] M).toRingHom := by
    apply Polynomial.ringHom_ext <;> simp [← IsScalarTower.algebraMap_apply k S M]
  change (aeval u : S[X] →ₐ[S] M).toRingHom _ = _
  rw [lineSection, baseExtend, Polynomial.eval_map, hom_eval₂, eq]
  simp

/-- If a point in an overfield is on the quartic and on a line from an `S`-point
through a `k`-anchor, both its coordinates are algebraic over `S`. Includes
vertical joins with the same abscissa, so distinctness only concerns points. -/
lemma on_join {p : k[X][X]} (hp : Irreducible p) (hY : 2 ≤ p.natDegree) {d : ℕ}
    (hB : Bounded p d) (hS : slopePoly p d ≠ 0) (a b : k) (x y : S) {u v : M}
    (hd : x ≠ algebraMap k S a ∨ y ≠ algebraMap k S b)
    (h : On p u v) (hc : Col (algebraMap k M a) (algebraMap k M b)
       (algebraMap S M x) (algebraMap S M y) u v) :
    IsAlgebraic S u ∧ IsAlgebraic S v := by
  let A := algebraMap k S a
  let B := algebraMap k S b
  rw [IsScalarTower.algebraMap_apply k S M a, IsScalarTower.algebraMap_apply k S M b] at hc
  change (v - algebraMap S M B)*(algebraMap S M x-algebraMap S M A) =
    (algebraMap S M y-algebraMap S M B)*(u-algebraMap S M A) at hc
  by_cases e : x=A
  · have ne : y≠B := hd.resolve_left (not_not.mpr e)
    rw [e,sub_self,mul_zero] at hc
    have r := sub_eq_zero.mp <| (mul_eq_zero.mp hc.symm).resolve_left
      (sub_ne_zero.mpr <| (algebraMap S M).injective.ne ne)
    subst u
    exact ⟨isAlgebraic_algebraMap A,ordinate hp hY A h⟩
  · let m := (y-B)/(x-A)
    let j := B-m*A
    have huv : v=algebraMap S M m*u+algebraMap S M j := by
      dsimp only [m,j]
      rw [map_sub,map_mul,map_div₀,map_sub,map_sub]
      field_simp [sub_ne_zero.mpr ((algebraMap S M).injective.ne e)]
      linear_combination hc
    have hu : IsAlgebraic S u := ⟨_,section_ne hp hY hB hS a b m, by
      rw [eval_section, ←huv]; exact h⟩
    refine ⟨hu, ?_⟩
    rw [huv,←mem_algebraicClosure_iff]
    exact (algebraicClosure S M).add_mem ((algebraicClosure S M).mul_mem
      ((algebraicClosure S M).algebraMap_mem _) (mem_algebraicClosure_iff.mpr hu))
      ((algebraicClosure S M).algebraMap_mem _)

/-- The two witnessed true triples of a mutable site. The anchors are fixed
row parameters read at the two corresponding times; their common neighbor
is stationary and is on the curve. The anchors themselves need not be on the
curve. No nonverticality or genericity of these two marks is required. -/
structure Anchored (p : k[X][X]) (x y z w : M) : Prop where
  old : On p x y
  next : On p z w
  witness : ∃ (a b c d : k) (u v : M), On p u v ∧
    (x ≠ algebraMap k M a ∨ y ≠ algebraMap k M b) ∧
    (u ≠ algebraMap k M c ∨ v ≠ algebraMap k M d) ∧
    Col (algebraMap k M a) (algebraMap k M b) x y u v ∧
    Col (algebraMap k M c) (algebraMap k M d) z w u v

/-- The first abscissa alone generates a field over which all the other
coordinates in a mutable record are algebraic. -/
lemma Anchored.algebraic {p : k[X][X]} (hp : Irreducible p) (hY : 2 ≤ p.natDegree)
    {d : ℕ} (hB : Bounded p d) (hS : slopePoly p d ≠ 0) {x y z w : M}
    (s : Anchored p x y z w) : IsAlgebraic k⟮x⟯ y ∧ IsAlgebraic k⟮x⟯ z ∧ IsAlgebraic k⟮x⟯ w := by
  let K := k⟮x⟯
  let T := algebraicClosure K M
  have : IsScalarTower k T M := .of_algebraMap_eq (fun _ ↦ rfl)
  let X' : T := ⟨x,T.algebraMap_mem (IntermediateField.AdjoinSimple.gen k x)⟩
  have hy := ordinate hp hY (IntermediateField.AdjoinSimple.gen k x) s.old
  let Y' : T := ⟨y,mem_algebraicClosure_iff.mpr hy⟩
  have lower (a : M) (h : IsAlgebraic T a) : IsAlgebraic K a := (isIntegral_trans a h.isIntegral).isAlgebraic
  obtain ⟨a,b,c,e,u,v,h,hd,hn,hold,hnew⟩ := s.witness
  have ne : X' ≠ algebraMap k T a ∨ Y' ≠ algebraMap k T b := hd.imp
    (fun h e ↦ h (congrArg Subtype.val e)) (fun h e ↦ h (congrArg Subtype.val e))
  obtain ⟨hu,hv⟩ := on_join hp hY hB hS a b X' Y' ne h hold
  let U : T := ⟨u,mem_algebraicClosure_iff.mpr (lower _ hu)⟩
  let V : T := ⟨v,mem_algebraicClosure_iff.mpr (lower _ hv)⟩
  have ne' : U ≠ algebraMap k T c ∨ V ≠ algebraMap k T e := hn.imp
    (fun h r ↦ h (congrArg Subtype.val r)) (fun h r ↦ h (congrArg Subtype.val r))
  obtain ⟨hz,hw⟩ := on_join hp hY hB hS c e U V ne' s.next (by
    change Col (algebraMap k M c) (algebraMap k M e) u v z w
    unfold Col at hnew ⊢
    linear_combination -hnew)
  exact ⟨hy, lower _ hz, lower _ hw⟩

omit [IsAlgClosed k] in
private lemma internal_fd {x : M} (A : IntermediateField (↥k⟮x⟯) M) [FiniteDimensional k⟮x⟯ A]
    (X' : A) (hx : (X':M)=x) : FiniteDimensional k⟮X'⟯ A := by
  let K := k⟮x⟯
  let L := k⟮X'⟯
  have : IsScalarTower k A M := .of_algebraMap_eq (fun _ ↦ rfl)
  let i := IsScalarTower.toAlgHom k A M
  have hr : L.map i=K := by
    rw [IntermediateField.adjoin_map,Set.image_singleton]
    change k⟮(X':M)⟯=K
    rw [hx]
  let e : L ≃ₐ[k] K := (L.equivMap i).trans (IntermediateField.equivOfEq hr)
  let _ : Algebra (↥L) (↥K) := e.toRingHom.toAlgebra
  let _ : Module (↥L) (↥K) := Algebra.toModule
  have : IsScalarTower L K A := .of_algebraMap_eq (fun _ ↦ Subtype.ext rfl)
  have : Module.Finite L K := Module.Finite.of_surjective (Algebra.linearMap L K) e.surjective
  change Module.Finite L A
  exact Module.Finite.trans K A

omit [IsAlgClosed k] in
/-- Build the actual finite-dimensional record field of four specified coordinates,
with its scalar field expressed using the *internal* copy of the abscissa. -/
lemma records {x y z w : M} (hy : IsAlgebraic k⟮x⟯ y) (hz : IsAlgebraic k⟮x⟯ z)
    (hw : IsAlgebraic k⟮x⟯ w) :
    ∃ A : IntermediateField k M, ∃ X Y Z W : A, ↑X=x ∧ ↑Y=y ∧ ↑Z=z ∧ ↑W=w ∧
      FiniteDimensional k⟮X⟯ A := by
  let K := k⟮x⟯
  let tags : Fin 3 → M := ![y,z,w]
  let T := IntermediateField.adjoin K (Set.range tags)
  let A := T.restrictScalars k
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hy.isIntegral
    · exact hz.isIntegral
    · exact hw.isIntegral)
  let X' : A := ⟨x, T.algebraMap_mem (IntermediateField.AdjoinSimple.gen k x)⟩
  have mem (i : Fin 3) : tags i ∈ A := IntermediateField.subset_adjoin K (Set.range tags) ⟨i,rfl⟩
  refine ⟨A,X',⟨y,mem 0⟩,⟨z,mem 1⟩,⟨w,mem 2⟩,rfl,rfl,rfl,rfl,?_⟩
  exact internal_fd T X' rfl

omit [IsAlgClosed k] in
lemma on_subfield (A : IntermediateField k M) (p : k[X][X]) {x y : A}
    (h : On p (x:M) (y:M)) : On p x y := by
  apply A.val.injective
  change A.val.toRingHom (p.eval₂ _ y) = A.val.toRingHom 0
  rw [hom_eval₂,map_zero]
  have eq : A.val.toRingHom.comp (aeval x : k[X] →ₐ[k] A).toRingHom =
      (aeval (x:M)).toRingHom := coeff_comp x
  rwa [eq]

/-- **Two-frame obstruction, directly for anchored coordinates in an ambient field.**
No finite-dimensionality, irreducibility of a record cover, transversality of either
anchor mark, choice of a tensor domain, or algebraicity of the ambient field over a
named subfield is required. A single true old/new neighbor with a common observer
supplies each `Anchored` hypothesis. -/
theorem snapshot [CharZero k] {p : k[X][X]} (hp : Irreducible p) (hY : 2 ≤ p.natDegree)
    (hB : Bounded p 4) (hS : slopePoly p 4 ≠ 0) {ax ay cx cy bx by' dx dy u v : M}
    (A : Anchored p ax ay cx cy) (B : Anchored p bx by' dx dy)
    (hid : AlgebraicIndependent k ![ax,bx]) (hm : ax ≠ cx ∨ ay ≠ cy)
    (hproper : cx≠dx ∨ cy≠dy) (hP : On p u v)
    (h₁ : Col ax ay bx by' u v) (h₂ : Col cx cy dx dy u v) :
    (u=ax ∧ v=ay) ∨ (u=bx ∧ v=by') := by
  obtain ⟨a,b,c⟩ := A.algebraic hp hY hB hS
  obtain ⟨f,g,j⟩ := B.algebraic hp hY hB hS
  obtain ⟨S,x,y,z,w,rfl,rfl,rfl,rfl,fd⟩ := records a b c
  obtain ⟨T,x',y',z',w',rfl,rfl,rfl,rfl,gd⟩ := records f g j
  have : IsDomain (S ⊗[k] T) := ClosedTensor.domain
  apply TwoSnapshot.snapshot S.val T.val hp hY hB hS (ax:=x) (ay:=y) (cx:=z) (cy:=w)
    (bx:=x') (by':=y') (dx:=z') (dy:=w') hid (on_subfield S p A.old) (on_subfield T p B.old) _ hproper hP h₁ h₂
  rintro ⟨rfl,rfl⟩
  exact hm.elim (· rfl) (· rfl)

end Erdos104.QuarticAnchor
