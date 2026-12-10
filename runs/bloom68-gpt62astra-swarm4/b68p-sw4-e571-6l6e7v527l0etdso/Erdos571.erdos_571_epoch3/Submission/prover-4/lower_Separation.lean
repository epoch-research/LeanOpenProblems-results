import FormalConjecturesUtil

/-!
# Separating finitely many points using a base-field parameter

The coefficients of `lin η` are `1, η, η², …`. For two distinct points of `K^d`,
collision is a root condition on a nonzero polynomial over `K` of degree less
than `d`. The embedding `k → K` preserves distinct parameters, so this bounds
collisions even when parameters must be chosen in the smaller field `k`.

Once the projected scalars are distinct, their Vandermonde matrix gives a
linear equivalence from one channel of coefficients to the evaluation vector.
-/

namespace Erdos571.LowerSeparation

open Finset (univ)
open scoped BigOperators

/-- The linear form with coefficient of coordinate `i` equal to `η ^ i.val`. -/
def lin {K : Type*} [Semiring K] {d : ℕ} (η : K) : (Fin d → K) →ₗ[K] K where
  toFun z := ∑ i, z i * η ^ i.val
  map_add' z w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r z := by simp [smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem lin_apply {K : Type*} [Semiring K] {d : ℕ} (η : K) (z : Fin d → K) :
    lin η z = ∑ i, z i * η ^ i.val := rfl

/-- Reading `z` as a coefficient vector makes `lin η z` polynomial evaluation. -/
theorem eval_ofFn_eq_lin {K : Type*} [Semiring K] [DecidableEq K] {d : ℕ}
    (η : K) (z : Fin d → K) : (Polynomial.ofFn d z).eval η = lin η z := by
  rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial, lin_apply]

section Separation

variable (k : Type*) [Field k] [Fintype k] {K : Type*} [Field K] [Algebra k K] {d m : ℕ}

/-- The base-field parameters at which two given points collide. -/
noncomputable def collisions (x y : Fin d → K) : Finset k := by
  classical exact univ.filter fun η : k ↦ lin (algebraMap k K η) x = lin (algebraMap k K η) y

@[simp] theorem mem_collisions {x y : Fin d → K} {η : k} :
    η ∈ collisions k x y ↔ lin (algebraMap k K η) x = lin (algebraMap k K η) y := by
  classical simp [collisions]

/-- A pair of distinct points collides for strictly fewer than `d` parameters in `k`. -/
theorem card_collisions_lt {x y : Fin d → K} (hxy : x ≠ y) :
    (collisions k x y).card < d := by
  classical
  let p := Polynomial.ofFn d (x - y)
  have hp : p ≠ 0 := by
    dsimp only [p]
    rw [map_sub, sub_ne_zero]
    exact (Polynomial.injective_ofFn d).ne hxy
  calc
    _ = ((collisions k x y).image (algebraMap k K)).card :=
      (Finset.card_image_of_injective _ (algebraMap k K).injective).symm
    _ ≤ p.natDegree := Polynomial.card_le_degree_of_subset_roots (by
      intro t ht
      obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp ht
      apply (Polynomial.mem_roots hp).2
      simpa only [Polynomial.IsRoot, p, map_sub, Polynomial.eval_sub, eval_ofFn_eq_lin,
        sub_eq_zero] using (mem_collisions k).mp hη)
    _ < d := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.ofFn_degree_lt _)

/-- Parameters that fail to separate the indexed family `z`. -/
noncomputable def badParameters (z : Fin m → Fin d → K) : Finset k := by
  classical
  exact univ.filter fun η : k ↦ ¬ Function.Injective (fun i ↦ lin (algebraMap k K η) (z i))

@[simp] theorem mem_badParameters {z : Fin m → Fin d → K} {η : k} :
    η ∈ badParameters k z ↔ ¬ Function.Injective (fun i ↦ lin (algebraMap k K η) (z i)) := by
  classical simp [badParameters]

/-- Union bound, counting each unordered pair just once. -/
theorem card_badParameters_le (z : Fin m → Fin d → K) (hz : Function.Injective z) :
    (badParameters k z).card ≤ m.choose 2 * (d - 1) := by
  classical
  let I := ((univ : Finset (Fin m)) ×ˢ univ).filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
  let C (p : Fin m × Fin m) := collisions k (z p.1) (z p.2)
  have hI (i j : Fin m) : (i, j) ∈ I ↔ i < j := by simp [I]
  have hsub : badParameters k z ⊆ I.biUnion C := by
    intro η hη
    obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.mp ((mem_badParameters k).mp hη)
    apply Finset.mem_biUnion.mpr
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨(i, j), (hI i j).mpr h, (mem_collisions k).mpr e⟩
    · exact ⟨(j, i), (hI j i).mpr h, (mem_collisions k).mpr e.symm⟩
  calc
    _ ≤ (I.biUnion C).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ I, (C p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ I, (d - 1) := by
      apply Finset.sum_le_sum
      rintro ⟨i, j⟩ hp
      exact Nat.le_sub_one_of_lt (card_collisions_lt k (hz.ne ((hI i j).mp hp).ne))
    _ = m.choose 2 * (d - 1) := by
      simp only [I, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_product_filter_lt,
        Finset.card_univ, Fintype.card_fin]

/-- Separation under the unordered-pair count, valid also when `m` or `d` is zero. -/
theorem exists_separating_parameter_of_choose (z : Fin m → Fin d → K) (hz : Function.Injective z)
    (hsize : m.choose 2 * (d - 1) < Fintype.card k) :
    ∃ η : k, Function.Injective (fun i ↦ lin (algebraMap k K η) (z i)) := by
  classical
  have hlt : (badParameters k z).card < (univ : Finset k).card :=
    (card_badParameters_le k z hz).trans_lt (by simpa using hsize)
  obtain ⟨η, _, hη⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨η, by simpa only [mem_badParameters, not_not] using hη⟩

/-- In particular, `#k > m² d` guarantees one base-field parameter separating all `m` points. -/
theorem exists_separating_parameter (z : Fin m → Fin d → K) (hz : Function.Injective z)
    (hsize : m ^ 2 * d < Fintype.card k) :
    ∃ η : k, Function.Injective (fun i ↦ lin (algebraMap k K η) (z i)) :=
  exists_separating_parameter_of_choose k z hz
    ((Nat.mul_le_mul (Nat.choose_le_pow m 2) (Nat.sub_le d 1)).trans_lt hsize)

end Separation

section Interpolation

variable {K : Type*} [Field K] {m : ℕ}

/-- Evaluation of a degree-`< m` coefficient vector at `m` distinct nodes,
viewed as a linear equivalence via its invertible Vandermonde matrix. -/
noncomputable def evalEquiv (t : Fin m → K) (ht : Function.Injective t) :
    (Fin m → K) ≃ₗ[K] (Fin m → K) :=
  Matrix.toLinearEquiv (Pi.basisFun K (Fin m)) (Matrix.vandermonde t)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht))

@[simp] theorem evalEquiv_apply (t : Fin m → K) (ht : Function.Injective t) (a : Fin m → K)
    (i : Fin m) : evalEquiv t ht a i = lin (t i) a := by
  rw [evalEquiv, Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.toLin'_apply]
  simp [Matrix.mulVec, dotProduct, lin_apply, mul_comm]

/-- Each evaluation vector has a unique preimage in the chosen coefficient channel. -/
theorem existsUnique_coefficients (t : Fin m → K) (ht : Function.Injective t) (b : Fin m → K) :
    ∃! a : Fin m → K, ∀ i, lin (t i) a = b i := by
  simpa only [funext_iff, evalEquiv_apply] using (evalEquiv t ht).bijective.existsUnique b

theorem card_eval_fiber (t : Fin m → K) (ht : Function.Injective t) (b : Fin m → K) :
    Nat.card {a : Fin m → K // ∀ i, lin (t i) a = b i} = 1 := by
  obtain ⟨a, ha, hu⟩ := existsUnique_coefficients t ht b
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨a, ha⟩, fun y ↦ Subtype.ext (hu y.val y.property)⟩

/-- If the remaining coefficients `ω` contribute an arbitrary offset, then each choice
of `ω` has a unique completion in the distinguished channel to give the target `b`. -/
noncomputable def shiftedEvalFiberEquiv {Ω : Type*} (t : Fin m → K) (ht : Function.Injective t)
    (offset : Ω → Fin m → K) (b : Fin m → K) :
    {p : Ω × (Fin m → K) // ∀ i, lin (t i) p.2 + offset p.1 i = b i} ≃ Ω where
  toFun p := p.val.1
  invFun ω := ⟨(ω, (evalEquiv t ht).symm (b - offset ω)), fun i ↦ by
    rw [← evalEquiv_apply t ht, LinearEquiv.apply_symm_apply, Pi.sub_apply, sub_add_cancel]⟩
  left_inv := by
    rintro ⟨⟨ω, a⟩, ha⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply (evalEquiv t ht).injective
    change evalEquiv t ht ((evalEquiv t ht).symm (b - offset ω)) = evalEquiv t ht a
    rw [LinearEquiv.apply_symm_apply]
    funext i
    rw [Pi.sub_apply, evalEquiv_apply]
    exact (eq_sub_iff_add_eq.mpr (ha i)).symm
  right_inv _ := rfl

/-- For finite sample spaces, this is the exact preimage count with the other data left free. -/
theorem card_shiftedEval_fiber {Ω : Type*} (t : Fin m → K) (ht : Function.Injective t)
    (offset : Ω → Fin m → K) (b : Fin m → K) :
    Nat.card {p : Ω × (Fin m → K) // ∀ i, lin (t i) p.2 + offset p.1 i = b i} = Nat.card Ω :=
  Nat.card_congr (shiftedEvalFiberEquiv t ht offset b)

end Interpolation

end Erdos571.LowerSeparation
