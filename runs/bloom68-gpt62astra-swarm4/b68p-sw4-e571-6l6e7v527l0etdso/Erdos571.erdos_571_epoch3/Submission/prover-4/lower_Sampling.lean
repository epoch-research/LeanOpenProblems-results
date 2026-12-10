import Submission.lower_Channels
import Submission.lower_Density
import Submission.lower_Separation

/-!
# Sampling finite-field channel coefficients

The values at one point are uniform on `K^a`. At two distinct points a
base-field parameter separates their projections, so the constant and linear
coefficients of this channel can realize any prescribed pair of value vectors.
The two zero events are therefore pairwise independent. This supplies the
exact moments for choosing a dense assignment that avoids a polynomial guard.
-/

namespace Erdos571.LowerSampling

open LowerChannels LowerSeparation LowerDensity
open Finset (univ)

/-- All fibers of a surjective additive map have uniform mass. -/
theorem fraction_fiber {V W : Type*} [AddGroup V] [AddGroup W] [Fintype V] [Fintype W]
    (f : V →+ W) (hf : Function.Surjective f) (y : W) :
    fraction (fun x ↦ f x = y) = 1 / (Fintype.card W : ℚ) := by
  classical
  have hc : Fintype.card V = count (fun x ↦ f x = y) * Fintype.card W := calc
    _ = ∑ w : W, (univ.filter (fun x : V ↦ f x = w)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    _ = ∑ _w : W, count (fun x ↦ f x = y) := Finset.sum_congr rfl fun w _ ↦ by
      rw [count_eq_filter]
      exact AddMonoidHom.card_fiber_eq_of_mem_range f (hf w) (hf y)
    _ = _ := by simp [mul_comm]
  rw [fraction, div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  exact_mod_cast hc.symm

variable {k K : Type*} [Field k] [Fintype k] [Field K] [Algebra k K] {a m d : ℕ}

/-- All `a` channel values vanish at `z`. -/
def E (c : Coeff k a m → K) (z : Fin d → K) : Prop :=
  ∀ i, value (algebraMap k K) c z i = 0

/-- Evaluation at a fixed point is linear in the full coefficient assignment. -/
noncomputable def evalLinear (z : Fin d → K) : (Coeff k a m → K) →ₗ[K] (Fin a → K) where
  toFun c := value (algebraMap k K) c z
  map_add' c b := by
    funext i
    simp [value, lin_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext i
    simp [value, lin_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Use degree `j` of a single channel `η` and set every other coefficient to zero. -/
private noncomputable def spike (η : k) (j : Fin m) (u : Fin a → K) : Coeff k a m → K := by
  classical exact fun p ↦ if p.2 = j then if p.1.2 = η then u p.1.1 else 0 else 0

private theorem eval_spike (z : Fin d → K) (η : k) (j : Fin m) (u : Fin a → K) (i : Fin a) :
    evalLinear z (spike η j u) i = u i * (lin (algebraMap k K η) z) ^ j.val := by
  classical simp [evalLinear, value, spike, lin_apply]

/-- A single constant coefficient for each output is enough at one point. -/
theorem evalLinear_surjective (z : Fin d → K) (hm : 0 < m) :
    Function.Surjective (evalLinear (k := k) (a := a) (m := m) z) := by
  intro u
  refine ⟨spike (0 : k) ⟨0, hm⟩ u, funext fun i ↦ ?_⟩
  simp [eval_spike]

/-- Separate the two points by a channel parameter, then interpolate each output
by an affine polynomial on that channel. -/
theorem evalPair_surjective {z w : Fin d → K} (hzw : z ≠ w) (hm : 2 ≤ m)
    (hk : 4 * d < Fintype.card k) :
    Function.Surjective ((evalLinear (k := k) (a := a) (m := m) z).prod (evalLinear w)) := by
  classical
  have hlt : (collisions k z w).card < (univ : Finset k).card := by
    rw [Finset.card_univ]
    have := card_collisions_lt k hzw
    omega
  obtain ⟨η, _, hη⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  let x := lin (algebraMap k K η) z
  let y := lin (algebraMap k K η) w
  have hxy : x ≠ y := fun h ↦ hη ((mem_collisions k).mpr h)
  rintro ⟨u, v⟩
  let s (i : Fin a) := (v i - u i) / (y - x)
  let b (i : Fin a) := u i - s i * x
  let j₀ : Fin m := ⟨0, by omega⟩
  let j₁ : Fin m := ⟨1, by omega⟩
  refine ⟨spike η j₀ b + spike η j₁ s, Prod.ext ?_ ?_⟩
  · funext i
    change evalLinear z (_ + _) i = u i
    rw [map_add, Pi.add_apply, eval_spike, eval_spike]
    simp [j₀, j₁, b, x]
  · funext i
    change evalLinear w (_ + _) i = v i
    rw [map_add, Pi.add_apply, eval_spike, eval_spike]
    change (u i - s i * x) * y ^ 0 + s i * y ^ 1 = v i
    have hs : s i * (y - x) = v i - u i := div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.symm)
    simp only [pow_zero, mul_one, pow_one]
    linear_combination hs

private theorem eval_eq_zero_iff (c : Coeff k a m → K) (z : Fin d → K) :
    evalLinear z c = 0 ↔ E c z := funext_iff

section Sampling

variable [Fintype K]

section Fractions

-- Use the caller's enumeration of the assignment space, including its choice
-- of decidable equality on coefficient indices when it comes from `Pi.instFintype`.
variable [Fintype (Coeff k a m → K)]

/-- Exact one-point marginal. No separation or field-size bound is needed. -/
theorem fraction_E (z : Fin d → K) (hm : 0 < m) :
    fraction (fun c : Coeff k a m → K ↦ E c z) = 1 / (Fintype.card K : ℚ) ^ a := by
  simpa only [LinearMap.toAddMonoidHom_coe, eval_eq_zero_iff, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow] using fraction_fiber (evalLinear (k := k) (a := a) (m := m) z).toAddMonoidHom
      (evalLinear_surjective z hm) 0

/-- Exact two-point marginal for distinct points, sampling all coefficients uniformly. -/
theorem fraction_E_and_E {z w : Fin d → K} (hzw : z ≠ w) (hm : 2 ≤ m)
    (hk : 4 * d < Fintype.card k) :
    fraction (fun c : Coeff k a m → K ↦ E c z ∧ E c w) = 1 / (Fintype.card K : ℚ) ^ (2 * a) := by
  have h := fraction_fiber
    ((evalLinear (k := k) (a := a) (m := m) z).prod (evalLinear w)).toAddMonoidHom
    (evalPair_surjective hzw hm hk) 0
  simpa only [LinearMap.toAddMonoidHom_coe, LinearMap.prod_apply, Function.prod, Prod.ext_iff,
    Prod.fst_zero, Prod.snd_zero, eval_eq_zero_iff, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, two_mul, pow_add] using h

end Fractions

/-- Choose coefficients avoiding the nonzero polynomial guard `Δ`, with at least half
of the expected number of simultaneous zeros among the distinct points indexed by `Z`. -/
theorem exists_dense_guarded {Z : Type*} [Fintype Z] (z : Z → Fin d → K)
    (hz : Function.Injective z) (hm : 2 ≤ m) (hk : 4 * d < Fintype.card k)
    (Δ : MvPolynomial (Coeff k a m) k) (hΔ : Δ ≠ 0)
    (hsize : 4 * Δ.totalDegree ≤ Fintype.card K)
    (hmean : 8 ≤ (Fintype.card Z : ℚ) / (Fintype.card K : ℚ) ^ a) :
    ∃ c : Coeff k a m → K, MvPolynomial.aeval c Δ ≠ 0 ∧
      (Fintype.card Z : ℚ) / (2 * (Fintype.card K : ℚ) ^ a) ≤
        (count (fun u ↦ E c (z u)) : ℚ) := by
  classical
  simpa only [MvPolynomial.aeval_def, div_div, mul_comm ((Fintype.card K : ℚ) ^ a) 2] using
    exists_dense_eval₂_ne_zero (algebraMap k K) hΔ (fun c u ↦ E c (z u)) a
      (fun u ↦ fraction_E (z u) (by omega))
      (fun _ _ huv ↦ fraction_E_and_E (hz.ne huv) hm hk) hsize hmean

end Sampling

end Erdos571.LowerSampling
