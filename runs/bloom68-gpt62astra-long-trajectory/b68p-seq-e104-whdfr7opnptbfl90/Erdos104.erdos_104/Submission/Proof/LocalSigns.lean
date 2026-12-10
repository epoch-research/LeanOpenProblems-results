import Mathlib

/-!
# Local transfer of polynomial sign patterns

A bounded-zero principle for one nonnegative polynomial over `K` suffices to realize
finite sign patterns in any prescribed neighborhood. A rational quadratic ball keeps
all nonzero signs fixed; one slack variable encodes membership in its closure.
-/

namespace Audit104.QuantTransfer

open Filter MvPolynomial
open scoped BigOperators Topology

/-- A closed quadratic ball with rational data inside `V`, containing `x` in its
interior. Here `r` is the *squared* radius. -/
private theorem exists_rational_ball {ι : Type} [Fintype ι] (x : ι → ℝ)
    {V : Set (ι → ℝ)} (hV : V ∈ 𝓝 x) :
    ∃ (q : ι → ℚ) (r : ℚ), (∑ i, (x i - (q i : ℝ)) ^ 2) < (r : ℝ) ∧
      ∀ z : ι → ℝ, (∑ i, (z i - (q i : ℝ)) ^ 2) ≤ (r : ℝ) → z ∈ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn (half_pos hε)
  have hc : Continuous (fun v : ι → ℝ ↦ ∑ i, (x i - v i) ^ 2) := by fun_prop
  have hclose : {v : ι → ℝ | (∑ i, (x i - v i) ^ 2) < (δ : ℝ) ^ 2} ∈ 𝓝 x :=
    hc.continuousAt.tendsto.eventually_lt_const (by simpa using sq_pos_of_pos hδ)
  have hdense : DenseRange (fun q : ι → ℚ ↦ fun i ↦ (q i : ℝ)) :=
    DenseRange.piMap fun _ ↦ Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hdense.mem_nhds hclose
  change (∑ i, (x i - (q i : ℝ)) ^ 2) < (δ : ℝ) ^ 2 at hq
  refine ⟨q, δ ^ 2, by simpa only [Rat.cast_pow] using hq, ?_⟩
  intro z hz
  rw [Rat.cast_pow] at hz
  have near (v : ι → ℝ) (hv : (∑ i, (v i - (q i : ℝ)) ^ 2) ≤ (δ : ℝ) ^ 2) :
      dist v (fun i ↦ (q i : ℝ)) ≤ (δ : ℝ) := by
    refine (dist_pi_le_iff hδ.le).2 fun i ↦ ?_
    rw [Real.dist_eq]
    exact abs_le_of_sq_le_sq ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j - (q j : ℝ)))
      (Finset.mem_univ i)).trans hv) hδ.le
  apply hball
  apply Metric.mem_ball.mpr
  calc
    dist z x ≤ dist z (fun i ↦ (q i : ℝ)) + dist x (fun i ↦ (q i : ℝ)) := dist_triangle_right ..
    _ ≤ (δ : ℝ) + δ := add_le_add (near z hz) (near x hq.le)
    _ < ε := by linarith only [hδε]

/-- A finite family of evaluations locally keeps all signs that are nonzero at `x`. -/
private theorem eventually_nonzero_signs {K ι : Type} [Field K] [Algebra K ℝ]
    (S : Finset (MvPolynomial ι K)) (x : ι → ℝ) :
    ∀ᶠ z in 𝓝 x, ∀ p ∈ S, aeval x p ≠ 0 →
      SignType.sign (aeval z p) = SignType.sign (aeval x p) := by
  refine (eventually_all_finset S).2 fun p _ ↦ ?_
  by_cases hp : aeval x p = 0
  · exact Eventually.of_forall fun _ hn ↦ (hn hp).elim
  have hc : Continuous (fun z : ι → ℝ ↦ aeval z p) := by
    simpa only [aeval_def, eval_map] using (p.map (algebraMap K ℝ)).continuous_eval
  have hs : Tendsto (fun z : ι → ℝ ↦ SignType.sign (aeval z p)) (𝓝 x)
      (𝓝 (SignType.sign (aeval x p))) :=
    (continuousAt_sign_of_ne_zero hp).tendsto.comp hc.continuousAt.tendsto
  rw [nhds_discrete SignType, tendsto_pure] at hs
  exact hs.mono fun _ hz _ ↦ hz

/-- One squared ball equation and the squares of the equations in `A`. The `none`
coordinate is the slack; `some` includes all of the original variables. -/
private theorem exists_ball_polynomial {K ι : Type} [Field K] [Algebra K ℝ] [Fintype ι]
    (A : Finset (MvPolynomial ι K)) (d : ℕ) (hd : ∀ p ∈ A, p.totalDegree ≤ d)
    (q : ι → ℚ) (r : ℚ) :
    ∃ f : MvPolynomial (Option ι) K, f.totalDegree ≤ max (2 * d) 4 ∧
      (∀ w : Option ι → ℝ, 0 ≤ aeval w f) ∧
      ∀ w : Option ι → ℝ, aeval w f = 0 ↔
        (∑ i, (w (some i) - (q i : ℝ)) ^ 2) + w none ^ 2 = (r : ℝ) ∧
        ∀ p ∈ A, aeval (w ∘ some) p = 0 := by
  let b : MvPolynomial (Option ι) K :=
    (∑ i, (X (some i) - C (q i : K)) ^ 2) + X none ^ 2 - C (r : K)
  let f := b ^ 2 + ∑ p ∈ A, (rename some p) ^ 2
  have hb : b.totalDegree ≤ 2 := by
    refine (totalDegree_sub_C_le ..).trans ((totalDegree_add ..).trans (max_le ?_ ?_))
    · refine totalDegree_finsetSum_le fun i _ ↦ (totalDegree_pow ..).trans ?_
      exact Nat.mul_le_mul_left 2 ((totalDegree_sub_C_le (X (some i)) (q i : K)).trans_eq
        (totalDegree_X _))
    · simp
  have value (w : Option ι → ℝ) : aeval w f =
      ((∑ i, (w (some i) - (q i : ℝ)) ^ 2) + w none ^ 2 - (r : ℝ)) ^ 2 +
      ∑ p ∈ A, aeval (w ∘ some) p ^ 2 := by
    simp [f, b, aeval_rename]
  refine ⟨f, (totalDegree_add ..).trans (max_le ?_ ?_), ?_, ?_⟩
  · exact ((totalDegree_pow b 2).trans (Nat.mul_le_mul_left 2 hb)).trans (le_max_right ..)
  · refine (totalDegree_finsetSum_le (d := 2 * d) ?_).trans (le_max_left ..)
    intro p hp
    exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 ((totalDegree_rename_le some p).trans
      (hd p hp)))
  · intro w
    rw [value]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · intro w
    rw [value, add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      sq_eq_zero_iff, sub_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp only [sq_eq_zero_iff]

variable {K ι : Type} [Field K] [Algebra K ℝ] [Fintype ι]
variable (hzero : ∀ (κ : Type) [Fintype κ] (f : MvPolynomial κ K) (D : ℕ),
    f.totalDegree ≤ D → (∀ w : κ → ℝ, 0 ≤ aeval w f) → (∃ w : κ → ℝ, aeval w f = 0) →
    ∃ (E : IntermediateField K ℝ) (_ : FiniteDimensional K E) (y : κ → ℝ),
      Module.finrank K E ≤ (2 * D + 1) ^ Fintype.card κ ∧ (∀ i, y i ∈ E) ∧ aeval y f = 0)

include hzero

/-- Transfer all signs at `x` to a tuple in `U` over a single extension of bounded degree. -/
theorem near_signs_of_bounded_zero (S : Finset (MvPolynomial ι K)) (d : ℕ)
    (hd : ∀ p ∈ S, p.totalDegree ≤ d) (x : ι → ℝ) (U : Set (ι → ℝ)) (hU : U ∈ 𝓝 x) :
    ∃ (E : IntermediateField K ℝ) (_ : FiniteDimensional K E) (y : ι → ℝ),
      Module.finrank K E ≤ (2 * max (2 * d) 4 + 1) ^ (Fintype.card ι + 1) ∧
      y ∈ U ∧ (∀ i, y i ∈ E) ∧ ∀ p ∈ S, SignType.sign (aeval y p) = SignType.sign (aeval x p) := by
  classical
  let V : Set (ι → ℝ) := {z | z ∈ U ∧ ∀ p ∈ S, aeval x p ≠ 0 →
    SignType.sign (aeval z p) = SignType.sign (aeval x p)}
  have hV : V ∈ 𝓝 x := (eventually_mem_set.2 hU).and (eventually_nonzero_signs S x)
  obtain ⟨q, r, hx, hsub⟩ := exists_rational_ball x hV
  let A := S.filter fun p ↦ aeval x p = 0
  obtain ⟨f, hfdeg, hfnn, hroots⟩ :=
    exists_ball_polynomial A d (fun p hp ↦ hd p (Finset.mem_filter.mp hp).1) q r
  let w₀ (j : Option ι) := j.elim (Real.sqrt ((r : ℝ) - ∑ i, (x i - (q i : ℝ)) ^ 2)) x
  have hf₀ : aeval w₀ f = 0 := by
    apply (hroots w₀).2
    refine ⟨?_, fun p hp ↦ (Finset.mem_filter.mp hp).2⟩
    simp [w₀, Real.sq_sqrt (sub_nonneg.mpr hx.le)]
  obtain ⟨E, hE, w, hbound, hwE, hw⟩ := hzero (Option ι) f _ hfdeg hfnn ⟨w₀, hf₀⟩
  obtain ⟨hball, hvan⟩ := (hroots w).1 hw
  have hyV : (w ∘ some) ∈ V := hsub _ ((le_add_of_nonneg_right (sq_nonneg (w none))).trans_eq hball)
  refine ⟨E, hE, w ∘ some, by simpa only [Fintype.card_option] using hbound, hyV.1,
    fun i ↦ hwE (some i), fun p hp ↦ ?_⟩
  by_cases hp₀ : aeval x p = 0
  · rw [hvan p (Finset.mem_filter.mpr ⟨hp, hp₀⟩), hp₀]
  · exact hyV.2 p hp hp₀

/-- Transfer the exact zero/nonzero pattern, with the same field-degree bound as for signs. -/
theorem near_pattern_of_bounded_zero (S : Finset (MvPolynomial ι K)) (d : ℕ)
    (hd : ∀ p ∈ S, p.totalDegree ≤ d) (x : ι → ℝ) (U : Set (ι → ℝ)) (hU : U ∈ 𝓝 x) :
    ∃ (E : IntermediateField K ℝ) (_ : FiniteDimensional K E) (y : ι → ℝ),
      Module.finrank K E ≤ (2 * max (2 * d) 4 + 1) ^ (Fintype.card ι + 1) ∧
      y ∈ U ∧ (∀ i, y i ∈ E) ∧ ∀ p ∈ S, aeval x p = 0 ↔ aeval y p = 0 := by
  obtain ⟨E, hE, y, hbound, hyU, hyE, hs⟩ := near_signs_of_bounded_zero hzero S d hd x U hU
  refine ⟨E, hE, y, hbound, hyU, hyE, fun p hp ↦ ?_⟩
  rw [← sign_eq_zero_iff (a := aeval x p), ← sign_eq_zero_iff (a := aeval y p), hs p hp]

end Audit104.QuantTransfer
