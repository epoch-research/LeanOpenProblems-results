import FormalConjecturesUtil

/-! Bounded-degree interpolation and exact finite-field evaluation probabilities. -/

namespace Erdos571

open MvPolynomial
open scoped ENNReal

section Interpolation

variable {σ K ι : Type*} [Field K]

theorem exists_linear_separator (v w : σ → K) (hne : v ≠ w) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ 1 ∧ eval v p = 1 ∧ eval w p = 0 := by
  classical
  have hi : ∃ i, v i ≠ w i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hi
  refine ⟨C ((v i - w i)⁻¹) * (X i - C (w i)), ?_, ?_, ?_⟩
  · calc
      _ ≤ (C ((v i - w i)⁻¹) : MvPolynomial σ K).totalDegree +
          (X i - C (w i) : MvPolynomial σ K).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + 1 := by
        apply Nat.add_le_add
        · simp
        · exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X i)
      _ = 1 := by omega
  · simp [sub_ne_zero.mpr hi]
  · simp

theorem exists_delta_polynomial [Fintype ι] [DecidableEq ι] (x : ι → σ → K)
    (hx : Function.Injective x) (i : ι) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  classical
  let J := {j : ι // j ≠ i}
  have hsep (j : J) : ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ 1 ∧ eval (x i) p = 1 ∧ eval (x j) p = 0 :=
    exists_linear_separator (x i) (x j) (fun h => j.property (hx h.symm))
  choose f hfdeg hfi hfj using hsep
  refine ⟨∏ j : J, f j, ?_, ?_⟩
  · calc
      _ ≤ ∑ j : J, (f j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : J, 1 := Finset.sum_le_sum (fun j _ => hfdeg j)
      _ = Fintype.card ι - 1 := by simp [J, Fintype.card_subtype_compl]
  · intro j
    rw [map_prod]
    by_cases hji : j = i
    · subst j
      simp [hfi]
    · rw [if_neg hji]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hji⟩) (hfj ⟨j, hji⟩)

theorem exists_interpolating_polynomial [Fintype ι] (x : ι → σ → K)
    (hx : Function.Injective x) (y : ι → K) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ i, eval (x i) p = y i := by
  classical
  choose p hpdeg hpeval using exists_delta_polynomial x hx
  refine ⟨∑ i : ι, C (y i) * p i, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa using hpdeg i)
  · intro i
    simp [hpeval]

end Interpolation

section Evaluation

variable {σ K ι : Type*} [Field K]

noncomputable def boundedEvaluation (x : ι → σ → K) (d : ℕ) :
    restrictTotalDegree σ K d →ₗ[K] (ι → K) :=
  (LinearMap.pi fun i => (aeval (x i)).toLinearMap).comp
    (restrictTotalDegree σ K d).subtype

@[simp]
theorem boundedEvaluation_apply (x : ι → σ → K) (d : ℕ)
    (p : restrictTotalDegree σ K d) (i : ι) :
    boundedEvaluation x d p i = eval (x i) p := by
  simp [boundedEvaluation, aeval_eq_eval]

theorem boundedEvaluation_surjective [Fintype ι] (x : ι → σ → K)
    (hx : Function.Injective x) (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (boundedEvaluation x d) := by
  intro y
  obtain ⟨p, hpdeg, hpeval⟩ := exists_interpolating_polynomial x hx y
  refine ⟨⟨p, (mem_restrictTotalDegree σ d p).mpr (hpdeg.trans hd)⟩, ?_⟩
  funext i
  exact hpeval i

instance boundedPolynomial_finite [Finite σ] [Finite K] (d : ℕ) :
    Finite (restrictTotalDegree σ K d) := Module.finite_of_finite K

noncomputable instance boundedPolynomial_fintype [Finite σ] [Finite K] (d : ℕ) :
    Fintype (restrictTotalDegree σ K d) := Fintype.ofFinite _

end Evaluation

section UniformFibers

variable {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]

theorem surjective_addHom_fiber_count (f : A →+ B) (hf : Function.Surjective f)
    (y : B) [DecidableEq B] :
    Fintype.card B * (Finset.univ.filter fun a => f a = y).card = Fintype.card A := by
  classical
  have hsum := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset A) (Finset.univ : Finset B) f
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at hsum
  calc
    _ = ∑ _z : B, (Finset.univ.filter fun a => f a = y).card := by simp
    _ = ∑ z : B, (Finset.univ.filter fun a => f a = z).card := by
      apply Finset.sum_congr rfl
      intro z _
      exact AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf z)
    _ = _ := hsum

theorem map_uniform_surjective_addHom (f : A →+ B) (hf : Function.Surjective f) :
    PMF.map f (PMF.uniformOfFintype A) = PMF.uniformOfFintype B := by
  classical
  ext y
  have hcard := surjective_addHom_fiber_count f hf y
  have hcard' : (Fintype.card A : ℝ≥0∞) =
      (Fintype.card B : ℝ≥0∞) *
        ((Finset.univ.filter fun a => f a = y).card : ℝ≥0∞) := by
    exact_mod_cast hcard.symm
  have hpos : 0 < (Finset.univ.filter fun a => f a = y).card := by
    obtain ⟨a, ha⟩ := hf y
    exact Finset.card_pos.mpr ⟨a, by simpa using ha⟩
  have hne : ((Finset.univ.filter fun a => f a = y).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hpos)
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply, eq_comm (a := y)]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hcard', ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
    (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_left_comm, ENNReal.mul_inv_cancel hne (ENNReal.natCast_ne_top _), mul_one]

end UniformFibers

section RandomEvaluation

variable {σ K ι : Type*} [Field K] [Finite σ] [Fintype K] [Fintype ι] [DecidableEq ι]

theorem boundedEvaluation_uniform (x : ι → σ → K) (hx : Function.Injective x)
    (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) :
    PMF.map (boundedEvaluation x d) (PMF.uniformOfFintype (restrictTotalDegree σ K d)) =
      PMF.uniformOfFintype (ι → K) :=
  map_uniform_surjective_addHom (boundedEvaluation x d).toAddMonoidHom
    (boundedEvaluation_surjective x hx d hd)

theorem boundedEvaluation_probability (x : ι → σ → K) (hx : Function.Injective x)
    (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    PMF.map (boundedEvaluation x d) (PMF.uniformOfFintype (restrictTotalDegree σ K d)) y =
      ((Fintype.card K : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
  rw [boundedEvaluation_uniform x hx d hd, PMF.uniformOfFintype_apply]
  simp

noncomputable def boundedMultiEvaluation (κ : Type*) (x : ι → σ → K) (d : ℕ) :
    (κ → restrictTotalDegree σ K d) →ₗ[K] (κ → ι → K) :=
  LinearMap.pi fun k => (boundedEvaluation x d).comp (LinearMap.proj k)

omit [Finite σ] [Fintype K] [Fintype ι] [DecidableEq ι] in
@[simp]
theorem boundedMultiEvaluation_apply (κ : Type*) (x : ι → σ → K) (d : ℕ)
    (p : κ → restrictTotalDegree σ K d) (k : κ) (i : ι) :
    boundedMultiEvaluation κ x d p k i = eval (x i) (p k) := by
  simp [boundedMultiEvaluation]

omit [Finite σ] [Fintype K] [DecidableEq ι] in
theorem boundedMultiEvaluation_surjective (κ : Type*) (x : ι → σ → K)
    (hx : Function.Injective x) (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (boundedMultiEvaluation κ x d) := by
  intro y
  choose p hp using fun k => boundedEvaluation_surjective x hx d hd (y k)
  exact ⟨p, funext hp⟩

theorem boundedMultiEvaluation_uniform (κ : Type*) [Fintype κ] [DecidableEq κ]
    (x : ι → σ → K) (hx : Function.Injective x) (d : ℕ)
    (hd : Fintype.card ι - 1 ≤ d) :
    PMF.map (boundedMultiEvaluation κ x d)
        (PMF.uniformOfFintype (κ → restrictTotalDegree σ K d)) =
      PMF.uniformOfFintype (κ → ι → K) :=
  map_uniform_surjective_addHom (boundedMultiEvaluation κ x d).toAddMonoidHom
    (boundedMultiEvaluation_surjective κ x hx d hd)

theorem boundedMultiEvaluation_probability (κ : Type*) [Fintype κ] [DecidableEq κ]
    (x : ι → σ → K) (hx : Function.Injective x) (d : ℕ)
    (hd : Fintype.card ι - 1 ≤ d) (y : κ → ι → K) :
    PMF.map (boundedMultiEvaluation κ x d)
        (PMF.uniformOfFintype (κ → restrictTotalDegree σ K d)) y =
      ((Fintype.card K : ℝ≥0∞) ^ (Fintype.card κ * Fintype.card ι))⁻¹ := by
  rw [boundedMultiEvaluation_uniform κ x hx d hd, PMF.uniformOfFintype_apply]
  simp [pow_mul, mul_comm (Fintype.card κ)]

end RandomEvaluation

end Erdos571
