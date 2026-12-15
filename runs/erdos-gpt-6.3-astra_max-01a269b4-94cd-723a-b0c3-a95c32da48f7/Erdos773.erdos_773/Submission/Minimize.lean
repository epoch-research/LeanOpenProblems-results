import Mathlib

/-! Normalized Rayleigh minimization and greedy packet approximation on a finite set. -/

noncomputable section
namespace E773.Minimize

/-- Inner product on `s`, linear in the first argument, with mass `1/n` per point. -/
def inn (s : Finset ℤ) (n : ℝ) (x y : ℤ → ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i ∈ s, x i * star (y i)

/-- Squared norm for the normalized counting measure. -/
def normSq (s : Finset ℤ) (n : ℝ) (x : ℤ → ℂ) : ℝ :=
  n⁻¹ * ∑ i ∈ s, ‖x i‖ ^ 2

/-- Integral operator for the same measure. -/
def applyKernel (s : Finset ℤ) (n : ℝ) (A : ℤ → ℤ → ℂ) (x : ℤ → ℂ) (i : ℤ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ j ∈ s, A i j * x j

section Rayleigh

/-- Minimize on the sphere of radius `√n` so no rescaling of the eigenvector is needed. -/
private theorem sphere_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {n : ℝ} (hn : 0 < n)
    {x : E} (hx : (inner ℂ (T x) x).re < 0) :
    ∃ (y : E) (μ : ℝ), ‖y‖ ^ 2 = n ∧ μ < 0 ∧
      μ ≤ (inner ℂ (T x) x).re / ‖x‖ ^ 2 ∧ T y = (μ : ℂ) • y := by
  have := FiniteDimensional.proper_rclike ℂ E
  let S := hT.toSelfAdjoint
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simp at hx)
  let c := ((√n / ‖x‖ : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hcx : ‖c • x‖ = √n := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hx'.ne']
  have hmem : c • x ∈ Metric.sphere (0 : E) (√n) := by simpa using hcx
  obtain ⟨y, hymem, hy⟩ := (isCompact_sphere (0 : E) (√n)).exists_isMinOn
    ⟨_, hmem⟩ S.val.reApplyInnerSelf_continuous.continuousOn
  have hy' : ‖y‖ = √n := by simpa using hymem
  have hle : S.val.rayleighQuotient y ≤ S.val.rayleighQuotient x := by
    rw [← S.val.rayleigh_smul x hc]
    unfold ContinuousLinearMap.rayleighQuotient
    rw [hy', hcx]
    exact div_le_div_of_nonneg_right (hy hmem) (sq_nonneg _)
  refine ⟨y, S.val.rayleighQuotient y, by rw [hy', Real.sq_sqrt hn.le],
    lt_of_le_of_lt hle (div_neg_of_neg_of_pos hx (by positivity)), hle, ?_⟩
  apply S.prop.eq_smul_self_of_isLocalExtrOn
  rw [hy']
  exact Or.inl hy.localize

private def vec (s : Finset ℤ) (x : ℤ → ℂ) : EuclideanSpace ℂ s :=
  WithLp.toLp 2 (fun i : s => x i)

private def mat (s : Finset ℤ) (n : ℝ) (A : ℤ → ℤ → ℂ) : Matrix s s ℂ :=
  Matrix.of (fun i j => (n : ℂ)⁻¹ * A i j)

private theorem vec_norm (s : Finset ℤ) (n : ℝ) (x : ℤ → ℂ) :
    normSq s n x = n⁻¹ * ‖vec s x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact congrArg (n⁻¹ * ·) (Finset.sum_coe_sort s (fun i => ‖x i‖ ^ 2)).symm

private theorem vec_inn (s : Finset ℤ) (n : ℝ) (x y : ℤ → ℂ) :
    inn s n x y = (n : ℂ)⁻¹ * inner ℂ (vec s y) (vec s x) := by
  exact congrArg ((n : ℂ)⁻¹ * ·) (Finset.sum_coe_sort s (fun i => x i * star (y i))).symm

private theorem mat_vec (s : Finset ℤ) (n : ℝ) (A : ℤ → ℤ → ℂ) (x : ℤ → ℂ) :
    (mat s n A).toEuclideanLin (vec s x) = vec s (applyKernel s n A x) := by
  apply PiLp.ext
  intro i
  change (∑ j : s, (n : ℂ)⁻¹ * A i j * x j) = (n : ℂ)⁻¹ * ∑ j ∈ s, A i j * x j
  rw [← Finset.sum_coe_sort s, Finset.mul_sum]
  simp only [mul_assoc]

/-- A negative test for a Hermitian kernel gives a normalized eigenfunction supported
on `s`, of eigenvalue at most the normalized Rayleigh quotient of the test. -/
theorem exists_negative_eigenfunction {s : Finset ℤ} {n : ℝ} (hn : 0 < n)
    {A : ℤ → ℤ → ℂ} (hA : ∀ i ∈ s, ∀ j ∈ s, A i j = star (A j i))
    {x : ℤ → ℂ} (hx : (inn s n (applyKernel s n A x) x).re < 0) :
    ∃ (g : ℤ → ℂ) (μ : ℝ), normSq s n g = 1 ∧ μ < 0 ∧
      μ ≤ (inn s n (applyKernel s n A x) x).re / normSq s n x ∧
      (∀ i ∈ s, applyKernel s n A g i = (μ : ℂ) * g i) ∧ (∀ i ∉ s, g i = 0) := by
  have hT : (mat s n A).toEuclideanLin.IsSymmetric := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    apply Matrix.IsHermitian.ext
    intro i j
    change star ((n : ℂ)⁻¹ * A j i) = (n : ℂ)⁻¹ * A i j
    rw [star_mul, star_inv₀, hA i i.property j j.property]
    simp [mul_comm]
  have hform : (inn s n (applyKernel s n A x) x).re =
      n⁻¹ * (inner ℂ ((mat s n A).toEuclideanLin (vec s x)) (vec s x)).re := by
    rw [vec_inn, ← mat_vec, ← hT (vec s x) (vec s x), ← Complex.ofReal_inv]
    simp
  rw [hform] at hx
  obtain ⟨y, μ, hy, hμ, hle, heq⟩ := sphere_min hT hn
    (neg_of_mul_neg_right hx (inv_nonneg.mpr hn.le))
  let g : ℤ → ℂ := fun i => if h : i ∈ s then y ⟨i, h⟩ else 0
  have hg : vec s g = y := by
    apply PiLp.ext
    intro i
    exact dif_pos i.property
  refine ⟨g, μ, ?_, hμ, ?_, ?_, fun i hi => dif_neg hi⟩
  · rw [vec_norm, hg, hy, inv_mul_cancel₀ hn.ne']
  · rw [hform, vec_norm, mul_div_mul_left _ _ (inv_ne_zero hn.ne')]
    exact hle
  · have hev : vec s (applyKernel s n A g) = (μ : ℂ) • vec s g := by
      rw [← mat_vec, hg, heq]
    intro i hi
    exact congrArg (fun v : EuclideanSpace ℂ s => v ⟨i, hi⟩) hev

end Rayleigh

section Greedy

variable {s : Finset ℤ} {n : ℝ}

theorem normSq_nonneg (hn : 0 < n) (x : ℤ → ℂ) : 0 ≤ normSq s n x := by
  unfold normSq
  positivity

theorem inn_self (s : Finset ℤ) (n : ℝ) (x : ℤ → ℂ) :
    inn s n x x = (normSq s n x : ℂ) := by
  simp [inn, normSq, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem inn_smul_left (s : Finset ℤ) (n : ℝ) (c : ℂ) (x y : ℤ → ℂ) :
    inn s n (c • x) y = c * inn s n x y := by
  simp only [inn, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem inn_smul_right (s : Finset ℤ) (n : ℝ) (c : ℂ) (x y : ℤ → ℂ) :
    inn s n x (c • y) = star c * inn s n x y := by
  simp only [inn, Pi.smul_apply, smul_eq_mul, star_mul, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem normSq_smul (s : Finset ℤ) (n : ℝ) (c : ℂ) (x : ℤ → ℂ) :
    normSq s n (c • x) = ‖c‖ ^ 2 * normSq s n x := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

theorem normSq_add (s : Finset ℤ) (n : ℝ) (x y : ℤ → ℂ) :
    normSq s n (x + y) = normSq s n x + normSq s n y + 2 * (inn s n x y).re := by
  simp only [normSq, inn, Pi.add_apply, Complex.sq_norm, Complex.normSq_add,
    Finset.sum_add_distrib, ← Finset.mul_sum, Complex.star_def, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_sum]
  ring

/-- Use a step of fixed modulus `1/K³`, pointed in the conjugate phase of the correlation.
This avoids dividing by the packet norm. -/
private theorem packet_step {K : ℝ} (hK : 1 ≤ K) {p g v : ℤ → ℂ}
    (hp : normSq s n p ≤ K ^ 2) (hc : 1 / K ≤ ‖inn s n p (g - v)‖) :
    ∃ a : ℂ, ‖a‖ ≤ 1 ∧
      normSq s n (g - (a • p + v)) ≤ normSq s n (g - v) - 1 / K ^ 4 := by
  have hK' : 0 < K := by linarith
  let z := inn s n p (g - v)
  have hz : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hc
  let a := ((1 / K ^ 3 / ‖z‖ : ℝ) : ℂ) * star z
  have ha : ‖a‖ = 1 / K ^ 3 := by
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_cancel₀ _ hz.ne']
  have haz : (a * z).re = 1 / K ^ 3 * ‖z‖ := by
    rw [mul_assoc, mul_comm (star z), Complex.star_def, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    field_simp
  refine ⟨a, ha.le.trans (div_le_self (by norm_num) (one_le_pow₀ hK)), ?_⟩
  have hsub : g - (a • p + v) = (-a) • p + (g - v) := by rw [neg_smul]; abel
  rw [hsub, normSq_add, normSq_smul, norm_neg, ha, inn_smul_left, neg_mul, Complex.neg_re]
  change _ + _ + 2 * -(a * z).re ≤ _
  rw [haz]
  calc
    _ ≤ (1 / K ^ 3) ^ 2 * K ^ 2 + normSq s n (g - v) + 2 * -(1 / K ^ 3 * (1 / K)) := by
      gcongr
    _ = _ := by field_simp; ring

/-- When the test fails, blend the residual with `g` by shrinking the old coefficients. -/
private theorem shrink_step {g v : ℤ → ℂ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hg : normSq s n g = 1) (he : t < normSq s n (g - v))
    (hc : (inn s n g (g - v)).re < t / 2) :
    ∃ b : ℂ, ‖b‖ ≤ 1 ∧
      normSq s n (g - b • v) ≤ normSq s n (g - v) - t ^ 2 / 4 := by
  have h₀ : 0 ≤ t / 2 := by positivity
  have h₁ : 0 ≤ 1 - t / 2 := by linarith
  let a := t / 2
  let b := 1 - a
  refine ⟨(b : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₁]
    exact sub_le_self _ h₀
  · have hid : g - (b : ℂ) • v = (a : ℂ) • g + (b : ℂ) • (g - v) := by
      rw [smul_sub, ← add_sub_assoc, ← add_smul, ← Complex.ofReal_add,
        show a + b = 1 by unfold b; ring, Complex.ofReal_one, one_smul]
    rw [hid, normSq_add, normSq_smul, normSq_smul, hg, inn_smul_left, inn_smul_right,
      Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h₀, abs_of_nonneg h₁]
    have hcross : (inn s n g (g - v)).re ≤ normSq s n (g - v) / 2 := by linarith
    dsimp only [b, a]
    nlinarith only [mul_le_mul_of_nonneg_left hcross (mul_nonneg h₀ h₁),
      mul_le_mul_of_nonneg_left he.le ht.le]

/-- If every residual of squared norm at most one testing positively against `g` at level
`ε²/2` correlates with a packet, a sum of at most `4(K/ε)⁴` such packets approximates
`g` to squared error `ε²`. Each coefficient has modulus at most one. -/
theorem exists_greedy_approximation {P : (ℤ → ℂ) → Prop} {g : ℤ → ℂ} {ε K : ℝ}
    (hg : normSq s n g = 1) (hε : 0 < ε) (hε' : ε ≤ 1) (hK : 1 ≤ K)
    (htest : ∀ r : ℤ → ℂ, normSq s n r ≤ 1 → ε ^ 2 / 2 ≤ (inn s n g r).re →
      ∃ p, P p ∧ normSq s n p ≤ K ^ 2 ∧ 1 / K ≤ ‖inn s n p r‖) :
    ∃ (m : ℕ) (p : Fin m → ℤ → ℂ) (c : Fin m → ℂ),
      (m : ℝ) ≤ 4 * (K / ε) ^ 4 ∧
      (∀ i, P (p i) ∧ normSq s n (p i) ≤ K ^ 2 ∧ ‖c i‖ ≤ 1) ∧
      normSq s n (g - ∑ i, c i • p i) ≤ ε ^ 2 := by
  have hK' : 0 < K := by linarith
  have hε₂ : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε'
  -- A common lower bound for the decrease in either branch, until the target is reached.
  let δ := (ε ^ 2) ^ 2 / 4 / K ^ 4
  have hδ : 0 < δ := by unfold δ; positivity
  have hδp : δ ≤ 1 / K ^ 4 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [pow_le_one₀ (n := 2) (sq_nonneg ε) hε₂]
  have hδs : δ ≤ (ε ^ 2) ^ 2 / 4 := div_le_self (by positivity) (one_le_pow₀ hK)
  have hδe : δ ≤ ε ^ 2 := hδs.trans (by nlinarith [sq_nonneg ε])
  have aux : ∀ k : ℕ, ∃ (m : ℕ) (p : Fin m → ℤ → ℂ) (c : Fin m → ℂ),
      m ≤ k ∧ (∀ i, P (p i) ∧ normSq s n (p i) ≤ K ^ 2 ∧ ‖c i‖ ≤ 1) ∧
      (normSq s n (g - ∑ i, c i • p i) ≤ ε ^ 2 ∨
       normSq s n (g - ∑ i, c i • p i) ≤ 1 - (k : ℝ) * δ) := by
    intro k
    induction k with
    | zero =>
      exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun i => Fin.elim0 i, Or.inr (by simp [hg])⟩
    | succ k ih =>
      obtain ⟨m, p, c, hm, hp, herr⟩ := ih
      let v := ∑ i, c i • p i
      by_cases h : normSq s n (g - v) ≤ ε ^ 2
      · exact ⟨m, p, c, Nat.le_succ_of_le hm, hp, Or.inl h⟩
      have he : normSq s n (g - v) ≤ 1 - (k : ℝ) * δ := herr.resolve_left h
      have he' : normSq s n (g - v) ≤ 1 := he.trans (sub_le_self _ (by positivity))
      rcases le_or_gt (ε ^ 2 / 2) (inn s n g (g - v)).re with hc | hc
      · obtain ⟨q, hq, hnq, hcorr⟩ := htest _ he' hc
        obtain ⟨a, ha, hgain⟩ := packet_step hK hnq hcorr
        refine ⟨m + 1, Fin.cons q p, Fin.cons a c, Nat.succ_le_succ hm, ?_, Or.inr ?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact ⟨hq, hnq, ha⟩
          | succ i => simpa only [Fin.cons_succ] using hp i
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
          exact hgain.trans (by linarith)
      · obtain ⟨b, hb, hgain⟩ := shrink_step (by positivity) hε₂ hg (lt_of_not_ge h) hc
        refine ⟨m, p, fun i => b * c i, Nat.le_succ_of_le hm, ?_, Or.inr ?_⟩
        · intro i
          obtain ⟨hi, hi', hi''⟩ := hp i
          exact ⟨hi, hi', by rw [norm_mul]; exact mul_le_one₀ hb (norm_nonneg _) hi''⟩
        · simp only [mul_smul, ← Finset.smul_sum, Nat.cast_succ]
          exact hgain.trans (by linarith)
  -- At the floor of the reciprocal the remaining error is at most `δ ≤ ε²`.
  obtain ⟨m, p, c, hm, hp, herr⟩ := aux ⌊1 / δ⌋₊
  refine ⟨m, p, c, ?_, hp, herr.elim id (fun h => h.trans ?_)⟩
  · have hinv : 1 / δ = 4 * (K / ε) ^ 4 := by
      unfold δ
      rw [← pow_mul, div_div, one_div_div, div_pow, mul_div_assoc]
    rw [← hinv]
    exact (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
  · have hfloor := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (1 / δ))
    linarith

end Greedy

end E773.Minimize
