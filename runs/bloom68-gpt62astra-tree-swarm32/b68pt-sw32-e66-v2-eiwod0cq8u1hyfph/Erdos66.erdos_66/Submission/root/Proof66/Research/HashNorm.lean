import FormalConjecturesUtil

/-!
# Norm-block line hashes for finite-dimensional vector spaces over finite fields

A direction that is nonzero on an extension block of degree `d` gives a
polynomial of degree exactly `d` when the norm of the block is evaluated on
an affine line.  Summing the norms on blocks of distinct odd degrees yields
a single hash with a polynomial-sized table for all the points of one line.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Research

open Polynomial

section LineNorm
variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The polynomial representing the norm on an affine line. -/
noncomputable def lineNormPoly (u v : L) : K[X] :=
  open Classical in
  if v = 0 then C (Algebra.norm K u)
  else C (Algebra.norm K v) * (Algebra.lmul K L (-(u / v))).charpoly

theorem lineNormPoly_eval (u v : L) (t : K) :
    (lineNormPoly K u v).eval t = Algebra.norm K (u + t • v) := by
  classical
  by_cases hv : v = 0
  · simp [lineNormPoly, hv]
  rw [lineNormPoly, if_neg hv, eval_mul, eval_C, LinearMap.eval_charpoly]
  have hmul : (algebraMap K (Module.End K L) t - Algebra.lmul K L (-(u/v))) =
      Algebra.lmul K L (algebraMap K L t + u / v) := by
    rw [map_add, map_neg, sub_neg_eq_add, AlgHom.commutes]
  rw [hmul, ← Algebra.norm_apply, ← map_mul]
  congr 1
  rw [mul_add, Algebra.smul_def, mul_comm v (algebraMap K L t), mul_div_cancel₀ _ hv]
  exact add_comm _ _

theorem lineNormPoly_natDegree (u v : L) (hv : v ≠ 0) :
    (lineNormPoly K u v).natDegree = Module.finrank K L := by
  classical
  rw [lineNormPoly, if_neg hv, natDegree_C_mul (Algebra.norm_ne_zero_iff.mpr hv),
    LinearMap.charpoly_natDegree]

theorem lineNormPoly_natDegree_zero (u : L) : (lineNormPoly K u (0 : L)).natDegree = 0 := by
  classical
  simp [lineNormPoly]

theorem lineNormPoly_leadingCoeff (u v : L) (hv : v ≠ 0) :
    (lineNormPoly K u v).leadingCoeff = Algebra.norm K v := by
  classical
  simp [lineNormPoly, hv, leadingCoeff_mul, LinearMap.charpoly_monic]

end LineNorm

private theorem sum_oddNat (s : ℕ) : (∑ j : Fin s, (2*j.val + 1)) = s^2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 2*j + 1)]
  induction s with
  | zero => simp
  | succ s hs => rw [Finset.sum_range_succ, hs]; ring

/-- A `K`-valued hash on `D` coordinates, polynomial on affine lines, whose
restriction to every nonconstant line has odd degree bounded by `2*s-1`.
It is harmless if `D < s^2`: the space is injected into the sum of norm blocks. -/
theorem exists_normLineHash (K : Type*) [Field K] [Finite K] (D s : ℕ) (hDs : D ≤ s^2) :
    ∃ Φ : (Fin D → K) → K, ∀ u v : Fin D → K, ∃ P : K[X],
      (∀ t : K, P.eval t = Φ (u + t • v)) ∧ P.natDegree ≤ 2*s - 1 ∧
      (v ≠ 0 → Odd P.natDegree) := by
  classical
  let p := ringChar K
  let : Fact p.Prime := ⟨CharP.prime_ringChar K⟩
  let pos (i : Fin s) : NeZero (2*i.val + 1) := ⟨by omega⟩
  let L (i : Fin s) := FiniteField.Extension K p (2*i.val + 1)
  have dim (i : Fin s) : Module.finrank K (L i) = 2*i.val + 1 :=
    FiniteField.finrank_extension K p _
  obtain ⟨f, hf⟩ : ∃ f : (Fin D → K) →ₗ[K] (∀ i, L i), Function.Injective f :=
    finrank_le_iff_exists_linearMap.mp (by
      simpa only [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype, dim, sum_oddNat]
        using hDs)
  refine ⟨fun x => ∑ i, Algebra.norm K (f x i), ?_⟩
  intro u v
  let P (i : Fin s) := lineNormPoly K (f u i) (f v i)
  have deg0 (i : Fin s) (hz : f v i = 0) : (P i).natDegree = 0 := by
    simp only [P, hz, lineNormPoly_natDegree_zero]
  have deg1 (i : Fin s) (hn : f v i ≠ 0) : (P i).natDegree = 2*i.val + 1 :=
    (lineNormPoly_natDegree K _ _ hn).trans (dim i)
  refine ⟨∑ i, P i, ?_, ?_, ?_⟩
  · intro t
    simp [P, eval_finsetSum, lineNormPoly_eval]
  · apply natDegree_sum_le_of_forall_le
    intro i _
    by_cases hz : f v i = 0
    · rw [deg0 i hz]; omega
    · rw [deg1 i hz]; omega
  · intro hv
    let T := Finset.univ.filter fun i : Fin s => f v i ≠ 0
    have hT : T.Nonempty := by
      by_contra! h
      apply hv
      apply (f.map_eq_zero_iff hf).mp
      ext i
      by_contra! hv'
      have hi : i ∈ T := by simpa [T] using hv'
      simp [h] at hi
    let j := T.max' hT
    have hj : f v j ≠ 0 := (Finset.mem_filter.mp <| T.max'_mem hT).2
    rw [← Finset.sum_erase_add Finset.univ P (Finset.mem_univ j),
      natDegree_add_eq_right_of_natDegree_lt, deg1 j hj]
    · exact odd_two_mul_add_one _
    · rw [deg1 j hj]
      suffices (∑ i ∈ Finset.univ.erase j, P i).natDegree ≤ 2*j.val by omega
      apply natDegree_sum_le_of_forall_le
      intro i hi
      by_cases hz : f v i = 0
      · rw [deg0 i hz]; omega
      · rw [deg1 i hz]
        have hiT : i ∈ T := by simpa [T] using hz
        have hlt : i < j := lt_of_le_of_ne (T.le_max' i hiT) (Finset.mem_erase.mp hi).1
        omega

section Reflection

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- In characteristic different from two, reflection subtracts the negative
of the leading coefficient when the degree is odd. -/
theorem natDegree_sub_comp_neg_X_of_odd (P : K[X]) (ho : Odd P.natDegree) :
    (P - P.comp (-X)).natDegree = P.natDegree := by
  have hd : (P.comp (-X)).natDegree = P.natDegree := by simp [natDegree_comp]
  have hcoeff : (P.comp (-X)).coeff P.natDegree = -P.leadingCoeff := by
    calc
      _ = (P.comp (-X)).coeff (P.comp (-X)).natDegree := by rw [hd]
      _ = _ := by simp only [coeff_natDegree, comp_neg_X_leadingCoeff_eq, ho.neg_one_pow, neg_one_mul]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · simpa [hd] using P.natDegree_sub_le (P.comp (-X))
  · rw [coeff_sub, coeff_natDegree, hcoeff, sub_neg_eq_add, ← two_mul]
    refine mul_ne_zero (NeZero.ne _) (leadingCoeff_ne_zero.mpr ?_)
    rintro rfl
    simp at ho

/-- At most `natDegree P` parameters in any finite sample give the same
value for `P(t)` and `P(-t)`. -/
theorem card_reflection_collisions [DecidableEq K] (P : K[X]) (ho : Odd P.natDegree)
    (T : Finset K) : (T.filter fun t => P.eval t = P.eval (-t)).card ≤ P.natDegree := by
  let Q := P - P.comp (-X)
  have hd : Q.natDegree = P.natDegree := natDegree_sub_comp_neg_X_of_odd P ho
  have hQ : Q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    exact ho.pos.ne' hd.symm
  rw [← hd]
  apply card_le_degree_of_subset_roots
  intro t ht
  have eqt := (Finset.mem_filter.mp ht).2
  exact (mem_roots hQ).mpr <| by simp [IsRoot, Q, eval_comp, eqt]

/-- The norm-block construction simultaneously provides a short polynomial
table for each line and few symmetric collisions in any sample on it. -/
theorem exists_normLineHash_with_collisions [Finite K] [DecidableEq K]
    (D s : ℕ) (hDs : D ≤ s^2) :
    ∃ Φ : (Fin D → K) → K,
      (∀ u v : Fin D → K, ∃ P : K[X], (∀ t : K, P.eval t = Φ (u + t • v)) ∧
        P.natDegree ≤ 2*s - 1 ∧ (v ≠ 0 → Odd P.natDegree)) ∧
      (∀ (u v : Fin D → K), v ≠ 0 → ∀ T : Finset K,
        (T.filter fun t => Φ (u + t • v) = Φ (u + (-t) • v)).card ≤ 2*s - 1) := by
  obtain ⟨Φ, hΦ⟩ := exists_normLineHash K D s hDs
  refine ⟨Φ, hΦ, fun u v hv T => ?_⟩
  obtain ⟨P, he, hd, ho⟩ := hΦ u v
  simpa only [← he] using (card_reflection_collisions P (ho hv) T).trans hd

end Reflection

end Erdos66Research
