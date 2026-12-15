import Submission.ConflictRegularizationHigh

/-!
# Maximizing normalized density

For fixed positive `k`, a finite graph with an edge has a subgraph
maximizing `e^k / m^(k+1)` among all its nonempty subgraphs, where `m` is
the number of support vertices.  We express maximality as an integral
cross-product inequality, including the empty-subgraph case.  The second
lemma is the elementary power comparison needed for the high-degree patch
contradiction.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictRegularization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rational normalized support density. -/
noncomputable def normalizedDensity (k : ℕ) (G : SimpleGraph V) : ℚ :=
  (edgeCount G : ℚ)^k / (supportCount G : ℚ)^(k+1)

/-- An edge-containing subgraph of maximum normalized density exists, and
its maximality holds for every subgraph of the original host, including
ones with no edges. -/
theorem exists_max_normalized_density (G : SimpleGraph V) (k : ℕ) (hk : 0 < k)
    (he : 0 < edgeCount G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ 0 < edgeCount H ∧
      ∀ J : SimpleGraph V, J ≤ G →
        edgeCount J^k * supportCount H^(k+1) ≤ edgeCount H^k * supportCount J^(k+1) := by
  classical
  let S : Finset (SimpleGraph V) := univ.filter fun H => H ≤ G ∧ 0 < edgeCount H
  have hS : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl,he⟩⟩
  obtain ⟨H,hH,hmax⟩ := Finset.exists_max_image S (normalizedDensity k) hS
  obtain ⟨hHG,hHe⟩ := (Finset.mem_filter.mp hH).2
  refine ⟨H,hHG,hHe,?_⟩
  intro J hJG
  by_cases hzero : edgeCount J = 0
  · simp [hzero, show k ≠ 0 by omega]
  · have hJe : 0 < edgeCount J := Nat.pos_of_ne_zero hzero
    have hJmem : J ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJG,hJe⟩
    have hratio := hmax J hJmem
    have hJm : 0 < (supportCount J : ℚ) := by exact_mod_cast supportCount_pos J hJe
    have hHm : 0 < (supportCount H : ℚ) := by exact_mod_cast supportCount_pos H hHe
    have hprod : (edgeCount J : ℚ)^k * (supportCount H : ℚ)^(k+1) ≤
        (edgeCount H : ℚ)^k * (supportCount J : ℚ)^(k+1) := by
      exact (div_le_div_iff₀ (pow_pos hJm _) (pow_pos hHm _)).mp hratio
    exact_mod_cast hprod

/-- The large but fixed high-degree ratio in the regularization. -/
def regularizationFactor (k : ℕ) : ℕ := 4^k * 2^(k+1)

@[simp] theorem regularizationFactor_pos (k : ℕ) : 0 < regularizationFactor k := by
  simp [regularizationFactor]

/-- Pure numerical contradiction underlying the density-maximality
argument. -/
theorem no_small_dense_patch (k e m a f : ℕ) (hk : 0 < k) (ha : 0 < a)
    (hsmall : regularizationFactor k * a ≤ m)
    (hlarge : e*a < 4*m*f)
    (hmax : f^k*m^(k+1) ≤ e^k*(2*a)^(k+1)) : False := by
  have hm : 0 < m := lt_of_lt_of_le (Nat.mul_pos (regularizationFactor_pos k) ha) hsmall
  have hpow : (e*a)^k < (4*m*f)^k := Nat.pow_lt_pow_left hlarge (by omega)
  have hupper : (4*m*f)^k * m ≤ (regularizationFactor k*a) * (e*a)^k := by
    calc
      (4*m*f)^k*m = 4^k * (f^k*m^(k+1)) := by
        simp only [mul_pow, pow_succ]
        ring
      _ ≤ 4^k * (e^k*(2*a)^(k+1)) := Nat.mul_le_mul_left _ hmax
      _ = (regularizationFactor k*a) * (e*a)^k := by
        simp only [regularizationFactor, mul_pow, pow_succ]
        ring
  have hstrict : (e*a)^k*m < (regularizationFactor k*a)*(e*a)^k :=
    (Nat.mul_lt_mul_of_pos_right hpow hm).trans_le hupper
  have hrev : (regularizationFactor k*a)*(e*a)^k ≤ (e*a)^k*m := by
    calc
      _ ≤ m*(e*a)^k := Nat.mul_le_mul_right _ hsmall
      _ = _ := by ring
  exact (not_lt_of_ge hrev) hstrict

end E571ConflictRegularization
