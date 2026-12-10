import Mathlib
namespace Erdos104.SupportMonodromy
open scoped IntermediateField
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
theorem independent_pair_of_spans {U V a b : L} (hi : AlgebraicIndependent k ![U,V])
    (hab : a ≠ b) (hU : IsAlgebraic (Algebra.adjoin k ({a,b} : Set L)) U)
    (hV : IsAlgebraic (Algebra.adjoin k ({a,b} : Set L)) V) : AlgebraicIndependent k ![a,b] := by
  let M := AlgebraicIndependent.matroid k L
  have hinj : Function.Injective (![a,b] : Fin 2 → L) := by
    intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have hn : U ≠ V := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (hi.injective (show ![U,V] 0 = ![U,V] 1 from h))
  have hI : M.Indep {U,V} := hi.to_subtype_range' (Matrix.range_cons_cons_empty U V ![])
  have hS : ({U,V} : Set L) ⊆ M.closure {a,b} := by
    rw [show M.closure {a,b} = _ from AlgebraicIndependent.matroid_closure_eq]
    exact Set.insert_subset hU (Set.singleton_subset_iff.mpr hV)
  have hr := (M.eRk_mono hS).trans_eq (M.eRk_closure_eq _)
  rw [hI.eRk_eq_encard, Set.encard_pair hn] at hr
  have hB : M.Indep {a,b} := (Matroid.indep_iff_eRk_eq_encard_of_finite (by simp)).2
    ((M.eRk_le_encard _).antisymm (by rwa [Set.encard_pair hab]))
  apply (algebraicIndependent_subtype_range hinj).mp
  rw [Matrix.range_cons_cons_empty]
  exact hB
def orient (x y : L) := (x + y) * (x⁻¹ - y⁻¹)
theorem orient_sq {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    (orient x y)^2 = ((x-y)*(x⁻¹-y⁻¹)) * ((x-y)*(x⁻¹-y⁻¹)-4) := by
  unfold orient; field_simp; ring
theorem recover_first [CharZero L] {x y : L} (h : x ≠ y) :
    (orient x y + (x-y)*(x⁻¹-y⁻¹))/(2*(x⁻¹-y⁻¹)) = x := by
  have hn : x⁻¹ - y⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne h)
  apply (div_eq_iff (mul_ne_zero (by norm_num) hn)).2
  unfold orient; ring
theorem recover_second [CharZero L] {x y : L} (h : x ≠ y) :
    (orient x y - (x-y)*(x⁻¹-y⁻¹))/(2*(x⁻¹-y⁻¹)) = y := by
  have hn : x⁻¹ - y⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne h)
  apply (div_eq_iff (mul_ne_zero (by norm_num) hn)).2
  unfold orient; ring
theorem contact_abscissas_independent [CharZero L] {U V x y : L}
    (hi : AlgebraicIndependent k ![U,V]) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hxw : IsAlgebraic k⟮U+x⟯ (V+x⁻¹)) (hyw : IsAlgebraic k⟮U+y⟯ (V+y⁻¹)) :
    AlgebraicIndependent k ![U+x,U+y] := by
  let R := Algebra.adjoin k ({U+x,U+y} : Set L)
  have hz : IsAlgebraic R (U+x) := isAlgebraic_algebraMap (A := L) (⟨U+x,Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : R)
  have hZ : IsAlgebraic R (U+y) := isAlgebraic_algebraMap (A := L) (⟨U+y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩ : R)
  have hw : IsAlgebraic R (V+x⁻¹) := (IntermediateField.isAlgebraic_adjoin_iff.mp hxw).tower_top_of_subalgebra_le
    (Algebra.adjoin_mono (by simp))
  have hW : IsAlgebraic R (V+y⁻¹) := (IntermediateField.isAlgebraic_adjoin_iff.mp hyw).tower_top_of_subalgebra_le
    (Algebra.adjoin_mono (by simp))
  have ha : IsAlgebraic R (x-y) := by simpa using hz.sub hZ
  have hb : IsAlgebraic R (x⁻¹-y⁻¹) := by simpa using hw.sub hW
  have hd := ha.mul hb
  have hnat (n : ℕ) : IsAlgebraic R (n : L) := by simpa using isAlgebraic_algebraMap (A := L) (n : R)
  have hs : IsAlgebraic R (orient x y) := IsAlgebraic.of_pow (n := 2) (by decide)
    (orient_sq hx hy ▸ hd.mul (hd.sub (hnat 4)))
  have hxa : IsAlgebraic R x := by
    rw [← recover_first hxy, div_eq_mul_inv]; exact (hs.add hd).mul ((hnat 2).mul hb).inv
  apply independent_pair_of_spans hi (by simpa using hxy)
  · simpa using hz.sub hxa
  · simpa using hw.sub hxa.inv
end Erdos104.SupportMonodromy
