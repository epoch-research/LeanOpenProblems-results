import FormalConjecturesUtil
/-! Finite point interpolation via products of linear forms. -/
open scoped Classical
open Finset
namespace Erdos571.Lower
abbrev Mon (E I : Type*) := E → Option I
def feature {E I K : Type*} [Fintype E] [CommMonoid K] (x : I → K) (u : Mon E I) : K :=
  ∏ j, (u j).elim 1 x
noncomputable def evalPoly {E I K : Type*} [Fintype E] [Fintype I] [CommSemiring K]
    (c : Mon E I → K) (x : I → K) : K := ∑ u, c u * feature x u
@[simp] theorem map_feature {E I K L : Type*} [Fintype E] [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (x : I → K) (u : Mon E I) : f (feature x u) = feature (f ∘ x) u := by
  unfold feature
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by cases u i <;> simp
@[simp] theorem map_evalPoly {E I K L : Type*} [Fintype E] [Fintype I]
    [CommSemiring K] [CommSemiring L] (f : K →+* L) (c : Mon E I → K) (x : I → K) :
    f (evalPoly c x) = evalPoly (f ∘ c) (f ∘ x) := by simp [evalPoly]
variable {E I K : Type*} [Fintype E] [Fintype I] [Field K]
private theorem affine_separator {p q : I → K} (hpq : p ≠ q) :
    ∃ v : Option I → K, (∑ u, v u * u.elim 1 p) = 1 ∧ (∑ u, v u * u.elim 1 q) = 0 := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hpq
  let d := p k - q k
  have hd : d ≠ 0 := sub_ne_zero.mpr hk
  let v : Option I → K := fun u => u.elim (-q k / d) (fun i => if k = i then 1 / d else 0)
  have h (r : I → K) : (∑ u, v u * u.elim 1 r) = -q k / d + 1 / d * r k := by
    simp [v, Fintype.sum_option, ite_mul]
  exact ⟨v, by rw [h]; field_simp [hd]; dsimp [d]; ring,
    by rw [h]; field_simp [hd]; ring⟩
private theorem evalPoly_delta (x : E → I → K) (hx : Function.Injective x) (i : E) :
    ∃ c : Mon E I → K, ∀ j, evalPoly c (x j) = if i = j then 1 else 0 := by
  have one_factor (k : E) : ∃ v : Option I → K,
      (∑ u, v u * u.elim 1 (x i)) = 1 ∧
      (i ≠ k → (∑ u, v u * u.elim 1 (x k)) = 0) := by
    by_cases hik : i = k
    · refine ⟨fun u => u.elim 1 (fun _ => 0), ?_, by simp [hik]⟩
      simp [Fintype.sum_option]
    obtain ⟨v,h,he⟩ := affine_separator (hx.ne hik)
    exact ⟨v, h, fun _ => he⟩
  choose v h1 h0 using one_factor
  refine ⟨fun u => ∏ k, v k (u k), fun j => ?_⟩
  rw [show evalPoly (fun u : Mon E I => ∏ k, v k (u k)) (x j) =
        ∏ k, ∑ l : Option I, v k l * l.elim 1 (x j) by
    simp only [evalPoly, feature, Fintype.prod_sum, Finset.prod_mul_distrib]]
  split_ifs with hij
  · subst j
    simp [h1]
  · exact Finset.prod_eq_zero (Finset.mem_univ j) (h0 j hij)
theorem feature_row_independent (x : E → I → K) (hx : Function.Injective x) :
    LinearIndependent K (fun j : E => fun u : Mon E I => feature (x j) u) := by
  rw [Fintype.linearIndependent_iff]
  intro y hy i
  obtain ⟨c, hc⟩ := evalPoly_delta x hx i
  have h0 (u : Mon E I) : ∑ j, y j * feature (x j) u = 0 := by
    simpa using congrFun hy u
  calc y i = ∑ j, y j * evalPoly c (x j) := by simp [hc, mul_ite]
       _ = ∑ u, c u * ∑ j, y j * feature (x j) u := by
         simp only [evalPoly, Finset.mul_sum]
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl
         intro u _
         apply Finset.sum_congr rfl
         intro j _
         ring
       _ = 0 := by simp [h0]
end Erdos571.Lower
