import Submission.Proof.CarrierLiftAbsolute

/-! # The collinear-corner contradiction in the original relative closures

The tangent point is the third marked point in its own unary closure. In
particular, no auxiliary generic tangent point, sheet identification, vertical
irreducibility after base change, or rank hypothesis on the secant is an input.
-/
namespace Audit104.CarrierLift
noncomputable section
open IntermediateField RectangleIncidence Polynomial
variable {k L : Type*} [Field k] [Field L] [Algebra k L]

variable (k) in
def pureClock (x : L) : Pure k x := ⟨x,subset_acl {x} (Set.mem_singleton _)⟩

private theorem pure_parameter {x : L} (hx : Transcendental k x) : Parameter k (pureClock k x) := by
  let I := k⟮x⟯; let u := AdjoinSimple.gen k x
  have hu : Transcendental k u := fun ha ↦ hx (ha.algHom I.val)
  have gen : k⟮u⟯ = ⊤ := by apply lift_injective; rw [lift_adjoin_simple,lift_top]; rfl
  have basis : Parameter k u := (algebraicIndependent_unique_type_iff.mpr hu).isTranscendenceBasis_iff_isAlgebraic.mpr (by
    rw [Set.range_const]; apply IntermediateField.isAlgebraic_adjoin_iff_top.mp; rw [gen]; exact ⟨fun z ↦ isAlgebraic_algebraMap (⟨z,trivial⟩ : (⊤ : IntermediateField k I))⟩)
  exact basis.algebraMap_comp (A := algebraicClosure I L)

private theorem parameter_alg {x : L} (h : Parameter k x) : Algebra.IsAlgebraic k⟮x⟯ L := by
  have hi := h.1.isTranscendenceBasis_iff_isAlgebraic.mp h
  rw [Set.range_const] at hi; exact IntermediateField.isAlgebraic_adjoin_iff_top.mpr hi

private theorem vertical_degree (F : Bivar k) : (vertical F (X : L[X])).natDegree = (vertical F (X : k[X])).natDegree := by
  let j := Polynomial.mapAlgHom (Algebra.ofId k L)
  have h := vertical_map j F X
  have hX : j X = X := Polynomial.map_X _
  rw [hX] at h; rw [← h,natDegree_map_eq_of_injective]; exact Polynomial.map_injective _ (algebraMap k L).injective

theorem Model.finite_cut [IsAlgClosed k] {G : Bivar k} (M : Model G) (m n : L) : cut G m n ≠ 0 := by
  intro h
  have root : (vertical G (X : L[X])).IsRoot (C m*X+C n) := by rw [IsRoot,vertical_eval]; exact h
  have eq := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root M.extend root)
  have d := M.nonlinear; rw [← vertical_degree (L := L)] at d; change _ = 1 at eq; omega

/-- Two marked inputs are on `G`; the output is on `H`. The product in the
second case is reduced; coprimality is on a single rational-function fiber. -/
inductive Branches (G H : Bivar k) : Prop
  | quartic (same : H = G) (degree : G.totalDegree = 4)
  | conics (first : G.totalDegree = 2) (second : H.totalDegree = 2)
      (apart : IsCoprime (vertical G (RatFunc.X : RatFunc k)) (vertical H (RatFunc.X : RatFunc k)))

/-- The chosen affine abscissae have pairwise independent clocks. The cyclic
orientation of the transcendence tests avoids an exchange premise. -/
structure IndependentMarks (k : Type*) [Field k] [Algebra k L] (x y z : L) : Prop where
  yx : Transcendental k⟮x⟯ y
  xz : Transcendental k⟮z⟯ x
  zy : Transcendental k⟮y⟯ z

variable [IsAlgClosed k] [CharZero k] [IsAlgClosed L]

set_option maxHeartbeats 1200000 in
/-- Neither remaining abscissa can belong to the compositum of the full
separate closures of the two marked abscissae. -/
theorem residual_outside (G H : Bivar k) (MG : Model G) (MH : Model H) (shape : Branches G H)
    {x y z m n : L} [Algebra.IsAlgebraic (adjoin k {x,y}) L] (hi : IndependentMarks k x y z)
    (gx : val₂ G x (m*x+n) = 0) (gy : val₂ G y (m*y+n) = 0) (hz : val₂ H z (m*z+n) = 0) :
    z ∉ Pure k x ⊔ Pure k y := by
  let A := Pure k x; let K := Pure k z; let X₀ := pureClock k x; let R := pureClock k z
  have hx := hi.xz.of_tower_top k; have ht := hi.zy.of_tower_top k
  have px := pure_parameter hx; have pr := pure_parameter ht
  have hx' : Transcendental k X₀ := px.1.transcendental (); have hr : Transcendental k R := pr.1.transcendental ()
  have : Algebra.IsAlgebraic k⟮X₀⟯ A := parameter_alg px
  have : Algebra.IsAlgebraic k⟮R⟯ K := parameter_alg pr
  have : IsAlgClosed K := (algebraicClosure.isAlgClosure k⟮z⟯ L).isAlgClosed
  have : CharZero K := charZero_of_injective_ringHom ((algebraMap k K).injective)
  have hy : Transcendental A y := hi.yx.algebraicClosure
  have le : adjoin k {x,y} ≤ (A⟮y⟯).restrictScalars k := adjoin_le_iff.mpr (Set.insert_subset
    ((A⟮y⟯).algebraMap_mem X₀) (Set.singleton_subset_iff.mpr (subset_adjoin A _ (Set.mem_singleton _))))
  have : Algebra.IsAlgebraic A⟮y⟯ L := ⟨fun w ↦ IsAlgebraic.tower_top_of_subalgebra_le
    (show (adjoin k {x,y}).toSubalgebra ≤ ((A⟮y⟯).restrictScalars k).toSubalgebra from le)
    (Algebra.IsAlgebraic.isAlgebraic (R := adjoin k {x,y}) w)⟩
  let a : A := ⟨_,ordinate_pure G MG.rational.ne_zero hx gx⟩
  let s : K := ⟨_,ordinate_pure H MH.rational.ne_zero ht hz⟩
  have fa : val₂ G X₀ a = 0 := A.val.injective (by change A.val (val₂ G X₀ a) = A.val 0; rw [val₂_map,map_zero]; exact gx)
  have fs : val₂ H R s = 0 := K.val.injective (by change K.val (val₂ H R s) = K.val 0; rw [val₂_map,map_zero]; exact hz)
  have fx := irreducible_vertical G hx' MG.irreducible (by have := MG.nonlinear; omega)
  have fy := irreducible_vertical G hy MG.extend (by rw [vertical_degree]; have := MG.nonlinear; omega)
  have wx : z ≠ algebraMap A L X₀ := fun e ↦ hi.xz (e ▸ isAlgebraic_algebraMap (AdjoinSimple.gen k z))
  have wy : z ≠ y := fun e ↦ hi.zy (e ▸ isAlgebraic_algebraMap (AdjoinSimple.gen k y))
  cases shape with
  | quartic same dg =>
    subst H
    have ng : G ≠ 0 := fun h ↦ by simp [h] at dg
    exact quartic_nonsplit (K := K) (A := A) (L := L) (x := X₀) (a := a) (y := y) (b := m*y+n) (w := z) (m := m) (n := n) G MG.projection MG.rational.ne_zero hr fs (MG.not_line hr fs) (fun m n hm ↦ by
      simpa only [dg] using (full_degree ng hm n).2) hx' hy fx fy fa gy rfl rfl wx wy hz
  | conics dg dh cop => exact conics_nonsplit (K := K) (A := A) (L := L) (x := X₀) (a := a) (y := y) (b := m*y+n) (w := z) (m := m) (n := n) G H MG MH dg dh cop hr fs hx' hy fx fy fa gy rfl rfl wx wy hz

/-- Setwise preservation, not pointwise fixing. -/
def Stable (k : Type*) [Field k] [Algebra k L] (x y z : L) : Prop :=
  ∀ e : L ≃ₐ[↥(Pure k x ⊔ Pure k y)] L, (Pure k z).map (e.restrictScalars k).toAlgHom = Pure k z

/-- A generic secant through three marks in either presentation contradicts
preservation of the third pure field. All geometric/local tests are internal. -/
theorem not_stable (G H : Bivar k) (MG : Model G) (MH : Model H) (shape : Branches G H)
    {x y z m n : L} [Algebra.IsAlgebraic (adjoin k {x,y}) L] (hi : IndependentMarks k x y z)
    (gx : val₂ G x (m*x+n) = 0) (gy : val₂ G y (m*y+n) = 0) (hz : val₂ H z (m*z+n) = 0) : ¬ Stable k x y z := by
  intro stable
  let P := Pure k x ⊔ Pure k y
  have px : x ∈ P := le_sup_left (α := IntermediateField k L) (pureClock k x).2
  have py : y ∈ P := le_sup_right (α := IntermediateField k L) (pureClock k y).2
  have le : adjoin k {x,y} ≤ P := adjoin_le_iff.mpr (Set.insert_subset px (Set.singleton_subset_iff.mpr py))
  have : Algebra.IsAlgebraic P L := ⟨fun t ↦ IsAlgebraic.tower_top_of_subalgebra_le
    (show (adjoin k {x,y}).toSubalgebra ≤ P.toSubalgebra from le) (Algebra.IsAlgebraic.isAlgebraic (R := adjoin k {x,y}) t)⟩
  have : IsAlgClosure P L := ⟨inferInstance,inferInstance⟩
  have : IsGalois P L := ⟨⟩
  have ax : m*x+n ∈ P := le_sup_left (α := IntermediateField k L) (ordinate_pure G MG.rational.ne_zero (hi.xz.of_tower_top k) gx)
  have ay : m*y+n ∈ P := le_sup_right (α := IntermediateField k L) (ordinate_pure G MG.rational.ne_zero (hi.yx.of_tower_top k) gy)
  have ne : y ≠ x := fun e ↦ hi.yx (e ▸ isAlgebraic_algebraMap (AdjoinSimple.gen k x))
  have eq : m = ((m*y+n)-(m*x+n))/(y-x) := (eq_div_iff (sub_ne_zero.mpr ne)).mpr (by ring)
  let M : P := ⟨m,eq ▸ P.div_mem (P.sub_mem ay ax) (P.sub_mem py px)⟩
  let N : P := ⟨n,(show n = (m*x+n)-m*x by ring) ▸ P.sub_mem ax (P.mul_mem M.2 px)⟩
  apply residual_outside G H MG MH shape hi gx gy hz
  exact stable_secant_descent P (Pure k z) (m := M) (n := N) (pureClock k z).2
    (ordinate_pure H MH.rational.ne_zero (hi.zy.of_tower_top k) hz) rfl (rank_secant G hi.xz gx (MG.finite_cut m n))
    (fun e a ha ↦ stable e ▸ ⟨a,ha,rfl⟩)

end
end Audit104.CarrierLift
