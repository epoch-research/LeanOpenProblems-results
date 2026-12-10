import Submission.Proof.ThreeCarriersReadings
import Submission.Proof.ThreeCarriersMidpoint

/-! # Relative constants and the two numerical corner fields
There is no algebraicity assumption on the whole of ℝ or ℂ over the clock
pair. We restrict the ambient fields **before** asking for a two-clock basis. -/
namespace Audit104.ThreeCarriers
noncomputable section
open IntermediateField RectangleIncidence CarrierLift MesoPack Set
open scoped ComplexConjugate
section Pair
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Reflect membership along a numerical subfield inclusion. -/
theorem reflect_pair (D : IntermediateField F E) {v a b : D} (H : (v:E) ∈ acl F {(a:E),(b:E)}) : v ∈ acl F {a,b} :=
  (map_mem_acl_iff D.val {a,b} v).mp (by rw [image_insert_eq,image_singleton]; exact H)

theorem reflect_one (D : IntermediateField F E) {v a : D} (H : (v:E) ∈ Pure F (a:E)) : v ∈ Pure F a :=
  (map_mem_acl_iff D.val {a} v).mp (by rw [image_singleton]; exact H)

theorem pair_span {x y : E} (a b : acl F {x,y}) (ha : (a:E)=x) (hb : (b:E)=y) :
    Algebra.IsAlgebraic (adjoin F {a,b}) (acl F {x,y}) := ⟨fun v ↦ mem_acl.mp <| reflect_pair _ (by rw [ha,hb]; exact v.2)⟩

theorem clock_mem {u : Fin 3 → E} (corn : Corner F (u 0) (u 1) (u 2)) (i : Fin 3) : u i ∈ acl F {u 0,u 1} := by
  fin_cases i; exact subset_acl _ (by simp); exact subset_acl _ (by simp); exact corn.out

theorem down_corner (D : IntermediateField F E) {u : Fin 3 → E} (corn : Corner F (u 0) (u 1) (u 2))
    {v : Fin 3 → D} (ev : ∀ i, (v i:E)=u i) : Corner F (v 0) (v 1) (v 2) :=
  ⟨reflect_pair D (ev 2 ▸ ev 0 ▸ ev 1 ▸ corn.out), reflect_pair D (ev 0 ▸ ev 1 ▸ ev 2 ▸ corn.left),
   reflect_pair D (ev 1 ▸ ev 0 ▸ ev 2 ▸ corn.right)⟩

theorem down_independent (D : IntermediateField F E) {v w : D} (hi : AlgebraicIndependent F ![(v:E),(w:E)]) :
    AlgebraicIndependent F ![v,w] := AlgebraicIndependent.of_comp D.val (by
  convert hi using 1; funext q; fin_cases q <;> rfl)
end Pair

abbrev Const (k : Type) [Field k] [Algebra k ℂ] := algebraicClosure k ℂ
abbrev RealPair (k : Type) [Field k] [Algebra k ℝ] (u : Fin 3 → ℝ) := acl k {u 0,u 1}
abbrev PairC (k : Type) [Field k] [Algebra k ℂ] (u : Fin 3 → ℝ) := acl (Const k) {(u 0:ℂ),(u 1:ℂ)}
variable {k : Type} [Field k] [Algebra k ℝ] [Algebra k ℂ] [IsScalarTower k ℝ ℂ]

abbrev realIncl (k : Type) [Field k] [Algebra k ℝ] [Algebra k ℂ] [IsScalarTower k ℝ ℂ] := IsScalarTower.toAlgHom k ℝ ℂ

theorem const_conj {z : ℂ} (hz : z ∈ Const k) : conj z ∈ Const k :=
  mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp hz).algHom ((Complex.conjAe.restrictScalars k).toAlgHom))

omit [Algebra k ℝ] [IsScalarTower k ℝ ℂ] in
theorem const_I : Complex.I ∈ Const k := mem_algebraicClosure_iff.mpr (.of_pow (n := 2) (by decide)
  (by rw [Complex.I_sq]; simpa using (isAlgebraic_algebraMap (A := ℂ) (-1:k))))

omit [Algebra k ℝ] [IsScalarTower k ℝ ℂ] in
theorem cart_of_iso {z : ℂ} (D : IntermediateField (Const k) ℂ) (a : z∈D) (b : conj z∈D) :
    (z.re:ℂ)∈D ∧ (z.im:ℂ)∈D := by
  rw [Complex.re_eq_add_conj,Complex.im_eq_sub_conj]; exact ⟨D.div_mem (D.add_mem a b) (D.natCast_mem 2),
    D.div_mem (D.sub_mem a b) (D.mul_mem (D.natCast_mem 2) (D.algebraMap_mem ⟨_,const_I⟩))⟩

omit [Algebra k ℝ] [IsScalarTower k ℝ ℂ] in
theorem iso_of_cart {z : ℂ} (D : IntermediateField (Const k) ℂ) (a : (z.re:ℂ)∈D) (b : (z.im:ℂ)∈D) :
    z∈D ∧ conj z∈D := by
  have c := D.mul_mem b (D.algebraMap_mem (⟨_,const_I⟩ : Const k))
  have e : (z.re:ℂ)-(z.im:ℂ)*Complex.I=conj z := by apply Complex.ext <;> simp
  exact ⟨Complex.re_add_im z ▸ D.add_mem a c,e ▸ D.sub_mem a c⟩

theorem const_cart {z : ℂ} (hz : z ∈ Const k) : IsAlgebraic k z.re ∧ IsAlgebraic k z.im := by
  let K := Const k
  have a : conj z∈K := const_conj hz
  have down {v : ℝ} (hv : (v:ℂ)∈K) : IsAlgebraic k v := (isAlgebraic_algHom_iff (realIncl k) (realIncl k).injective).mp (mem_algebraicClosure_iff.mp hv)
  apply And.intro <;> apply down
  · rw [Complex.re_eq_add_conj]; exact K.div_mem (K.add_mem hz a) (K.natCast_mem 2)
  · rw [Complex.im_eq_sub_conj]; exact K.div_mem (K.sub_mem hz a) (K.mul_mem (K.natCast_mem 2) const_I)

theorem complex_pair {a b v : ℝ} (h : v ∈ acl k {a,b}) : (v:ℂ) ∈ acl (Const k) {(a:ℂ),(b:ℂ)} := by
  have H := map_acl (k := Const k) (realIncl k) h
  rw [image_insert_eq,image_singleton] at H; exact H

theorem complex_one {a v : ℝ} (h : v ∈ Pure k a) : (v:ℂ) ∈ Pure (Const k) (a:ℂ) := by
  have H := map_acl (k := Const k) (realIncl k) h
  rw [image_singleton] at H; exact H

def pairIncl (u : Fin 3 → ℝ) : RealPair k u →ₐ[k] PairC k u :=
  ((realIncl k).comp (RealPair k u).val).codRestrict ((PairC k u).restrictScalars k).toSubalgebra (fun v ↦ complex_pair v.2)

@[simp] theorem pairIncl_val (u : Fin 3 → ℝ) (v : RealPair k u) : (pairIncl u v : ℂ)=(v:ℝ) := rfl

variable {u : Fin 3 → ℝ}

theorem complex_ind {x y : ℝ} (hi : AlgebraicIndependent k ![x,y]) : AlgebraicIndependent (Const k) ![(x:ℂ),(y:ℂ)] := by
  have e : ![(x:ℂ),(y:ℂ)] = realIncl k ∘ ![x,y] := funext fun i ↦ by fin_cases i <;> rfl
  rw [e]; exact (hi.map' (f := realIncl k) (realIncl k).injective).extendScalars (Const k)

theorem pair_trio (hi : AlgebraicIndependent k ![u 0,u 1]) (c : Corner k (u 0) (u 1) (u 2)) {v : Fin 3 → PairC k u}
    (hv : ∀ i, (v i:ℂ)=(u i:ℂ)) : Trio (Const k) v := by
  have hi' := down_independent (PairC k u) (v := v 0) (w := v 1) (hv 0 ▸ hv 1 ▸ complex_ind hi)
  apply trio_of_corner _ (hi'.isTranscendenceBasis_iff_isAlgebraic.mpr ?_)
  · exact down_corner _ (u := fun i ↦ (u i:ℂ)) ⟨complex_pair c.out,complex_pair c.left,complex_pair c.right⟩ hv
  · rw [Matrix.range_cons_cons_empty]; exact IntermediateField.isAlgebraic_adjoin_iff_top.mp (pair_span _ _ (hv 0) (hv 1))

end
end Audit104.ThreeCarriers
