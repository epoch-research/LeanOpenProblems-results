/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesUtil

/-! # Finite degeneracy avoidance for cone charts

A single orthogonal change of coordinates avoids prescribed vector images, and a single
rank-one shear avoids prescribed affine hyperplane conditions. Neither choice requires distinct
vectors, functionals, or targets.
-/

namespace Erdos1083.ConePreprocess

section Orthogonal

open Submodule

variable {U J : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Finite J]

/-- In dimension at least two, one isometry avoids all the prescribed images. -/
theorem exists_isometry_forall_ne (hdim : 2 ≤ Module.finrank ℝ U) (u v : J → U)
    (hu : ∀ j, u j ≠ 0) : ∃ T : U ≃ₗᵢ[ℝ] U, ∀ j, T (u j) ≠ v j := by
  classical
  let bad (j : J) : Submodule ℝ U := if u j = v j then (ℝ ∙ u j)ᗮ else ℝ ∙ (u j - v j)
  have hbad (j : J) : bad j ≠ ⊤ := by
    by_cases hj : u j = v j
    · simpa only [bad, if_pos hj, ne_eq, orthogonal_eq_top_iff, span_singleton_eq_bot] using hu j
    · simp only [bad, if_neg hj, ne_eq, ← finrank_eq_one_iff_of_nonzero _ (sub_ne_zero.mpr hj)]
      omega
  obtain ⟨n, hn⟩ := exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨(ℝ ∙ n)ᗮ.reflection, ?_⟩
  intro j h
  apply hn j
  by_cases hj : u j = v j
  · simp only [bad, if_pos hj, mem_orthogonal_singleton_iff_inner_left]
    exact mem_orthogonal_singleton_iff_inner_right.mp
      ((reflection_eq_self_iff _).mp (h.trans hj.symm))
  · simp only [bad, if_neg hj]
    have hd : u j - v j = 2 • (ℝ ∙ n).starProjection (u j) := by
      rw [← h, reflection_orthogonal_apply, reflection_apply]
      abel
    have hm : u j - v j ∈ ℝ ∙ n := by
      rw [hd]
      exact (ℝ ∙ n).toAddSubmonoid.nsmul_mem ((ℝ ∙ n).starProjection_apply_mem _) 2
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
    have hc₀ : c ≠ 0 := fun hz ↦ sub_ne_zero.mpr hj (by simpa [hz] using hc.symm)
    rw [← hc, span_singleton_smul_eq hc₀.isUnit]
    exact mem_span_singleton_self _

end Orthogonal

section Shear

variable {K U I J : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup U] [Module ℝ U]
  [Finite I] [Finite J]
variable (φ : I → Module.Dual ℝ K) (a : J → K) (u : J → U)
  (hφ : ∀ i, φ i ≠ 0) (hu : ∀ j, u j ≠ 0)

include hφ hu

/-- Choose the two factors of the shear. After choosing directions, each pair of indices
forbids just one scalar; avoiding zero as well preserves both factors' nonvanishing. -/
private theorem exists_shear_factors :
    ∃ (f : Module.Dual ℝ U) (k : K), (∀ j, f (u j) ≠ 0) ∧ (∀ i, φ i k ≠ 0) ∧
      ∀ i j, φ i (a j + f (u j) • k) ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) u hu
  obtain ⟨k, hk⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists φ
    (fun i ↦ by simpa [Ne, LinearMap.ext_iff] using hφ i)
  let bad (p : I × J) : ℝ := -φ p.1 (a p.2) / (f (u p.2) * φ p.1 k)
  obtain ⟨c, hc⟩ := ((Set.finite_range bad).insert 0).exists_notMem
  rw [Set.mem_insert_iff, not_or] at hc
  refine ⟨f, c • k, hf, ?_, ?_⟩
  · intro i
    simpa only [map_smul, smul_eq_mul] using mul_ne_zero hc.1 (hk i)
  · intro i j hz
    apply hc.2
    refine ⟨(i, j), Eq.symm ?_⟩
    apply (eq_div_iff (mul_ne_zero (hf j) (hk i))).mpr
    simp only [map_add, map_smul, smul_eq_mul] at hz
    linear_combination hz

/-- A single linear map moves all the prescribed shifts off every kernel. -/
theorem exists_shear_forall_ne_zero :
    ∃ L : U →ₗ[ℝ] K, ∀ i j, φ i (a j + L (u j)) ≠ 0 := by
  obtain ⟨f, k, _, _, h⟩ := exists_shear_factors φ a u hφ hu
  exact ⟨f.smulRight k, h⟩

/-- With at least one functional, the shifted vectors themselves are all nonzero as well. -/
theorem exists_shear_and_shift_ne_zero [Nonempty I] :
    ∃ L : U →ₗ[ℝ] K, (∀ i j, φ i (a j + L (u j)) ≠ 0) ∧ (∀ j, a j + L (u j) ≠ 0) := by
  obtain ⟨L, hL⟩ := exists_shear_forall_ne_zero φ a u hφ hu
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨L, hL, fun j ↦ ne_zero_of_map (hL i j)⟩

/-- For two nonempty index types, the shear can be chosen of rank exactly one. -/
theorem exists_rankOne_shear [Nonempty I] [Nonempty J] :
    ∃ L : U →ₗ[ℝ] K, Module.finrank ℝ (LinearMap.range L) = 1 ∧
      (∀ i j, φ i (a j + L (u j)) ≠ 0) ∧ (∀ j, a j + L (u j) ≠ 0) := by
  obtain ⟨f, k, hf, hk, h⟩ := exists_shear_factors φ a u hφ hu
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j⟩ := ‹Nonempty J›
  have hf₀ : f ≠ 0 := fun hz ↦ hf j (by simp [hz])
  have hk₀ : k ≠ 0 := ne_zero_of_map (hk i)
  refine ⟨f.smulRight k, ?_, h, fun j ↦ ne_zero_of_map (h i j)⟩
  rw [LinearMap.range_smulRight_apply hf₀, finrank_span_singleton hk₀]

end Shear

end Erdos1083.ConePreprocess
