import Submission.E773.Dirichlet
/-! # Complex rectangle extraction with separated unary weights

The spatial variable is averaged *outside* the cube inequality: the bounding
expression retains the mixed frequency difference rather than its pointwise
absolute value. All finite-set expectations are normalized by their sizes.
-/
noncomputable section
namespace E773.BoxCS
open Finset Complex
open scoped BigOperators ComplexConjugate
variable {α β γ : Type*}

lemma mean_sq_le (s : Finset α) (f : α → ℝ) : (𝔼 x ∈ s, f x)^2 ≤ 𝔼 x ∈ s, (f x)^2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  simpa [expect_const hs] using (expect_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f)

lemma weighted_sq_le (s : Finset α) (u f : α → ℂ) (hu : ∀ x ∈ s, ‖u x‖ ≤ 1) :
    ‖𝔼 x ∈ s, u x*f x‖^2 ≤ 𝔼 x ∈ s, ‖f x‖^2 := by
  have H : ‖𝔼 x ∈ s, u x*f x‖ ≤ 𝔼 x ∈ s, ‖f x‖ := by
    refine (RCLike.norm_expect_le (K:=ℂ)).trans (expect_le_expect fun x hx => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hu _ hx)
  exact (pow_le_pow_left₀ (norm_nonneg _) H _).trans (mean_sq_le s _)

lemma norm_sq_expand (s : Finset α) (f : α → ℂ) :
    ((‖𝔼 x ∈ s, f x‖^2 : ℝ):ℂ) = 𝔼 x ∈ s, 𝔼 x' ∈ s, f x * conj (f x') := by
  rw [Complex.ofReal_pow, ←Complex.mul_conj']
  have H : conj (𝔼 x ∈ s, f x) = 𝔼 x ∈ s, conj (f x) := by simp [Finset.expect]
  rw [H, expect_mul_expect]

private lemma swap3 (s : Finset α) (t : Finset β) (v : Finset γ) (f : α → β → γ → ℂ) :
    (𝔼 x ∈ s, 𝔼 y ∈ t, 𝔼 z ∈ v, f x y z) = 𝔼 y ∈ t, 𝔼 z ∈ v, 𝔼 x ∈ s, f x y z := by
  rw [expect_comm s t]; apply expect_congr rfl; intro y _; exact expect_comm ..

/-- The normalized cut-to-Gram inequality. -/
theorem cut_to_gram (M : Finset α) (S : Finset β) (u : α → ℂ) (v : β → ℂ)
    (F : α → β → ℂ) (hu : ∀ m∈M, ‖u m‖≤1) (hv : ∀ n∈S, ‖v n‖≤1) :
    ‖𝔼 m∈M, u m * (𝔼 n∈S, v n * F m n)‖^4 ≤
      𝔼 n∈S, 𝔼 n'∈S, ‖𝔼 m∈M, F m n * conj (F m n')‖^2 := by
  classical
  let G := fun n n' => 𝔼 m∈M, F m n * conj (F m n')
  let R := 𝔼 m ∈ M, ‖𝔼 n ∈ S, v n * F m n‖^2
  have hR : 0 ≤ R := expect_nonneg fun _ _ => sq_nonneg _
  have he : (R:ℂ) = 𝔼 p ∈ S ×ˢ S, (v p.1 * conj (v p.2))*G p.1 p.2 := by
    rw [expect_product]
    change ((𝔼 m∈M, ‖𝔼 n∈S, v n*F m n‖^2 : ℝ):ℂ) = _
    rw [show ((𝔼 m∈M, ‖𝔼 n∈S, v n*F m n‖^2 : ℝ):ℂ) = 𝔼 m∈M, ((‖𝔼 n∈S, v n*F m n‖^2:ℝ):ℂ) by simp [Finset.expect]]
    simp_rw [norm_sq_expand, map_mul]
    rw [swap3]
    apply expect_congr rfl; intro n _; apply expect_congr rfl; intro n' _
    dsimp only [G]; rw [mul_expect]; apply expect_congr rfl; intros; ring
  have h₁ := weighted_sq_le M u (fun m => 𝔼 n∈S, v n * F m n) hu
  have h₂ := weighted_sq_le (S ×ˢ S) (fun p => v p.1*conj (v p.2)) (fun p => G p.1 p.2) (by
    intro p hp; simp only [norm_mul, norm_conj]
    exact mul_le_one₀ (hv _ (mem_product.mp hp).1) (norm_nonneg _) (hv _ (mem_product.mp hp).2))
  rw [←he, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR,expect_product] at h₂
  exact (show _^4 ≤ R^2 by rw [show (4:ℕ)=2*2 by decide, pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans h₂

/-- Alternating rectangle product, with the summation order (n,n',m,m'). -/
def cube (F : α → β → ℂ) (m m' : α) (n n' : β) :=
  (F m n * conj (F m n')) * conj (F m' n * conj (F m' n'))

private lemma re_mean (s : Finset α) (f : α → ℂ) : (𝔼 i∈s,f i).re=𝔼 i∈s,(f i).re := by simp [Finset.expect, NNRat.smul_def, Complex.mul_re]

lemma expand_gram (M : Finset α) (S : Finset β) (F : α → β → ℂ) :
    ((𝔼 n∈S, 𝔼 n'∈S, ‖𝔼 m∈M, F m n * conj (F m n')‖^2:ℝ):ℂ) =
      𝔼 n∈S, 𝔼 n'∈S, 𝔼 m∈M, 𝔼 m'∈M, cube F m m' n n' := by
  have hcast (s : Finset β) (f : β → ℝ) : ((𝔼 i∈s,f i : ℝ):ℂ)=𝔼 i∈s,(f i:ℂ) := by simp [Finset.expect]
  simp only [hcast,norm_sq_expand,cube]

lemma fourth_mean (s : Finset α) (f : α → ℂ) :
    ‖𝔼 x ∈ s, f x‖^4 ≤ 𝔼 x ∈ s, ‖f x‖^4 := by
  have h := weighted_sq_le s (fun _ => 1) f (by simp)
  simp only [one_mul] at h
  have h₂ := mean_sq_le s (fun x => ‖f x‖^2)
  simpa only [←pow_mul] using (pow_le_pow_left₀ (sq_nonneg _) h 2).trans h₂

/-- Spatially averaged rectangle extraction. The inner cube is averaged over
the SAME spatial variable before taking absolute value. -/
theorem spatial (M : Finset α) (S : Finset β) (Z : Finset γ)
    (u : γ → α → ℂ) (v : γ → β → ℂ) (F : γ → α → β → ℂ)
    (hu : ∀ z∈Z, ∀ m∈M, ‖u z m‖≤1) (hv : ∀ z∈Z, ∀ n∈S, ‖v z n‖≤1) :
    ‖𝔼 z∈Z, 𝔼 m∈M, u z m * (𝔼 n∈S, v z n * F z m n)‖^4 ≤
      𝔼 n∈S, 𝔼 n'∈S, 𝔼 m∈M, 𝔼 m'∈M, ‖𝔼 z∈Z, cube (F z) m m' n n'‖ := by
  refine (fourth_mean Z _).trans ((expect_le_expect fun z hz => cut_to_gram M S _ _ _ (hu z hz) (hv z hz)).trans ?_)
  have hex (z : γ) := congrArg Complex.re (expand_gram M S (F z))
  simp only [Complex.ofReal_re,re_mean] at hex
  simp_rw [hex]
  rw [expect_comm Z S]; apply expect_le_expect; intro n _
  rw [expect_comm Z S]; apply expect_le_expect; intro n' _
  rw [expect_comm Z M]; apply expect_le_expect; intro m _
  rw [expect_comm Z M]; apply expect_le_expect; intro m' _
  rw [←re_mean]; exact Complex.re_le_norm _

end E773.BoxCS
