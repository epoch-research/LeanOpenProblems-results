import FormalConjecturesUtil

/-! Scalar finite-sum prototypes: no projection, rank, spectral calculus, or norm instances. -/
namespace E126Architecture
open Finset

variable {I J A B : Type*} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

noncomputable def frob (X Y : I → J → ℝ) : ℝ := ∑ i, ∑ j, X i j * Y i j
noncomputable def energy (X : I → J → ℝ) : ℝ := ∑ i, ∑ j, X i j ^ 2
noncomputable def gram (w : A → ℝ) (v : A → I → ℝ) : I → I → ℝ :=
  fun i j ↦ ∑ a, w a * v a i * v a j

omit [Fintype I] in
lemma sum_cauchy (s : Finset I) (x y : I → ℝ) :
    (∑ i ∈ s, x i * y i)^2 ≤ (∑ i ∈ s, x i^2) * ∑ i ∈ s, y i^2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s x y

omit [Fintype I] in
lemma sum_sq_le_card_mul (s : Finset I) (x : I → ℝ) :
    (∑ i ∈ s, x i)^2 ≤ (s.card : ℝ) * ∑ i ∈ s, x i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) x

lemma frob_outer (u v : I → ℝ) :
    frob (fun i j ↦ u i * u j) (fun i j ↦ v i * v j) =
      (∑ i, u i * v i)^2 := by
  simp only [frob, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma gram_quadratic (w : A → ℝ) (v : A → I → ℝ) (x : I → ℝ) :
    (∑ i, ∑ j, x i * gram w v i j * x j) =
      ∑ a, w a * (∑ i, x i * v a i)^2 := by
  simp only [gram, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma gram_quadratic_nonneg (w : A → ℝ) (v : A → I → ℝ)
    (hw : ∀ a, 0 ≤ w a) (x : I → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * gram w v i j * x j := by
  rw [gram_quadratic]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (sq_nonneg _)

lemma frob_gram_right (X : I → I → ℝ) (z : B → ℝ) (u : B → I → ℝ) :
    frob X (gram z u) = ∑ b, z b * (∑ i, ∑ j, u b i * X i j * u b j) := by
  simp only [frob, gram, Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma frob_gram (w : A → ℝ) (v : A → I → ℝ)
    (z : B → ℝ) (u : B → I → ℝ) :
    frob (gram w v) (gram z u) =
      ∑ a, ∑ b, w a * z b * (∑ i, v a i * u b i)^2 := by
  rw [frob_gram_right]
  simp_rw [gram_quadratic, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have h : (∑ i, u b i * v a i) = ∑ i, v a i * u b i := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [h]
  ring

lemma frob_gram_nonneg (w : A → ℝ) (v : A → I → ℝ)
    (z : B → ℝ) (u : B → I → ℝ) (hw : ∀ a, 0 ≤ w a) (hz : ∀ b, 0 ≤ z b) :
    0 ≤ frob (gram w v) (gram z u) := by
  rw [frob_gram]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    mul_nonneg (mul_nonneg (hw a) (hz b)) (sq_nonneg _)

omit [Fintype I] in
/-- Direct block-square Cauchy. Taking `a (i,j)=σᵢσⱼ` gives a bound by |B|² energy. -/
lemma block_square_cauchy (s : Finset I) (X : I → I → ℝ) (σ : I → ℝ)
    (hσ : ∀ i ∈ s, σ i ^ 2 = 1) :
    (∑ i ∈ s, ∑ j ∈ s, σ i * σ j * X i j)^2 ≤
      (s.card : ℝ)^2 * ∑ i ∈ s, ∑ j ∈ s, X i j ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
    (fun ij : I × I ↦ σ ij.1 * σ ij.2) (fun ij ↦ X ij.1 ij.2)
  have hsign : ∑ ij ∈ s ×ˢ s, (σ ij.1 * σ ij.2)^2 = (s.card : ℝ)^2 := by
    simp only [Finset.sum_product]
    simp_rw [mul_pow]
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        rw [hσ i hi, hσ j hj, one_mul]
      _ = _ := by simp [pow_two]
  rw [hsign] at h
  simpa only [Finset.sum_product] using h

lemma energy_eq_frob (X : I → J → ℝ) : energy X = frob X X := by
  simp [energy, frob, pow_two]

lemma frob_comm (X Y : I → J → ℝ) : frob X Y = frob Y X := by
  simp only [frob, mul_comm]

lemma frob_sum_right (X : I → J → ℝ) (Y : A → I → J → ℝ) :
    frob X (fun i j ↦ ∑ a, Y a i j) = ∑ a, frob X (Y a) := by
  simp only [frob, Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

lemma frob_sum_left (X : A → I → J → ℝ) (Y : I → J → ℝ) :
    frob (fun i j ↦ ∑ a, X a i j) Y = ∑ a, frob (X a) Y := by
  rw [frob_comm, frob_sum_right]
  simp only [frob_comm Y]

/-- Crucial: no extra factor of the number of primes is lost here. -/
lemma sum_energy_le_energy_sum (X : A → I → J → ℝ)
    (hcross : ∀ a b, 0 ≤ frob (X a) (X b)) :
    (∑ a, energy (X a)) ≤ energy (fun i j ↦ ∑ a, X a i j) := by
  classical
  simp_rw [energy_eq_frob]
  rw [frob_sum_left]
  simp_rw [frob_sum_right]
  apply Finset.sum_le_sum
  intro a ha
  exact Finset.single_le_sum (fun b _ ↦ hcross a b) (Finset.mem_univ a)

/-- A scalar version of (3), using only entry bounds and the all-ones quadratic test. -/
lemma negative_offdiag_energy (X : I → I → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hdiag : ∀ i, 0 ≤ X i i ∧ X i i ≤ R)
    (hoff : ∀ i j, i ≠ j → -R ≤ X i j ∧ X i j ≤ 0)
    (hones : 0 ≤ ∑ i, ∑ j, X i j) :
    energy X ≤ 2 * R * ∑ i, X i i := by
  classical
  have hpoint : ∀ i j, X i j ^ 2 ≤ 2 * R * (if i = j then X i i else 0) - R * X i j := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      nlinarith [mul_nonneg (hdiag i).1 (sub_nonneg.mpr (hdiag i).2)]
    · simp only [if_neg hij]
      obtain ⟨hlo, hhi⟩ := hoff i j hij
      nlinarith [mul_nonneg (neg_nonneg.mpr hhi) (show 0 ≤ X i j + R by linarith)]
  calc
    energy X ≤ ∑ i, ∑ j, (2 * R * (if i = j then X i i else 0) - R * X i j) := by
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpoint i j
    _ = 2 * R * (∑ i, X i i) - R * (∑ i, ∑ j, X i j) := by
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith [mul_nonneg hR hones]

omit [Fintype I] in
/-- Empty blocks are allowed; their test is zero. This removes ceiling/nonemptiness bookkeeping. -/
lemma normalized_block_test_sq (s : Finset I) (X : I → I → ℝ) (σ : I → ℝ)
    (hσ : ∀ i ∈ s, σ i ^ 2 = 1) :
    ((∑ i ∈ s, ∑ j ∈ s, σ i * σ j * X i j) / (s.card : ℝ))^2 ≤
      ∑ i ∈ s, ∑ j ∈ s, X i j ^ 2 := by
  by_cases hs : s = ∅
  · simp [hs]
  · have hc : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hc)]
    simpa only [mul_comm] using block_square_cauchy s X σ hσ

/-- Disjoint block-square energies fit into the total energy; only fiberwise summation. -/
lemma block_energies_le [DecidableEq A] (block : I → A) (X : I → I → ℝ) :
    (∑ a, ∑ i ∈ Finset.univ.filter (fun i ↦ block i = a),
      ∑ j ∈ Finset.univ.filter (fun j ↦ block j = a), X i j ^ 2) ≤ energy X := by
  classical
  calc
    _ ≤ ∑ a, ∑ i ∈ Finset.univ.filter (fun i ↦ block i = a), ∑ j, X i j ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro i hi
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ = energy X := by
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ ∑ j, X i j ^ 2)

omit [Fintype I] in
lemma gram_diag_nonneg (w : A → ℝ) (v : A → I → ℝ) (hw : ∀ a, 0 ≤ w a) (i : I) :
    0 ≤ gram w v i i := by
  apply Finset.sum_nonneg
  intro a ha
  have h := mul_nonneg (hw a) (sq_nonneg (v a i))
  nlinarith

omit [Fintype I] in
/-- Weighted Cauchy gives the PSD entry bound without introducing sqrt weights. -/
lemma gram_entry_sq_le (w : A → ℝ) (v : A → I → ℝ) (hw : ∀ a, 0 ≤ w a) (i j : I) :
    gram w v i j ^ 2 ≤ gram w v i i * gram w v j j := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset A)
    (r := fun a ↦ w a * v a i * v a j)
    (f := fun a ↦ w a * v a i * v a i)
    (g := fun a ↦ w a * v a j * v a j)
  · intro a ha
    nlinarith [mul_nonneg (hw a) (sq_nonneg (v a i))]
  · intro a ha
    nlinarith [mul_nonneg (hw a) (sq_nonneg (v a j))]
  · intro a ha
    exact le_of_eq (by ring)

omit [Fintype I] in
lemma gram_entry_abs_le (w : A → ℝ) (v : A → I → ℝ) (hw : ∀ a, 0 ≤ w a)
    (R : ℝ) (hR : 0 ≤ R) (hdiag : ∀ i, gram w v i i ≤ R) (i j : I) :
    |gram w v i j| ≤ R := by
  have hsq := (gram_entry_sq_le w v hw i j).trans
    (mul_le_mul (hdiag i) (hdiag j) (gram_diag_nonneg w v hw j) hR)
  apply (sq_le_sq₀ (abs_nonneg _) hR).mp
  rw [sq_abs]
  simpa only [pow_two] using hsq




end E126Architecture
