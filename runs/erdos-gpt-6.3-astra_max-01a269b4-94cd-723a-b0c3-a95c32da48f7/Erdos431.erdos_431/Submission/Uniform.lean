import Submission.Gain

/-!
# Uniform estimates for finite samples of either summand
-/

namespace Erdos431
open Finset Real Filter
noncomputable section

variable {A B : Set ℕ} {k : ℕ}

/-- A weighted upper bound on simultaneous centered residue correlations.
The loss is only of square-root order in the interval length. -/
theorem Decomposition.bessel (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → ∀ U : Finset ℕ, (∀ u ∈ U, u ∈ A ∧ u ≤ Q^2) →
      ∀ W : Finset (Finset ℕ), W ⊆ sqFamily Q → (∀ J ∈ W, (∑ p ∈ J, 1 / (p:ℝ)) ≤ 1/16) →
      ∀ f : ℕ → ℝ, (∑ J ∈ W, corr U f J) ≤ C * Q * ∑ u ∈ U, (f u)^2 := by
  obtain ⟨c,hc,hg⟩ := h.gain_bound hA hB
  refine ⟨(2 + 8 * π^2) * 3 / c, by positivity, ?_⟩
  intro Q hQ U hU W hW hs f
  rcases U.eq_empty_or_nonempty with he | hu
  · subst U; simp [corr]
  have hl := centered_sieve hu f (fun u h ↦ (hU u h).2) (sqFamily Q)
    (fun D h ↦ sqFamily_prime h) (fun D h ↦ sqFamily_bound h) W
  apply le_of_mul_le_mul_right _ (mul_pos hc (Nat.cast_pos.mpr hQ))
  apply le_trans _ (le_trans hl ?_)
  · rw [sum_mul]
    exact sum_le_sum (fun J hJ ↦ mul_le_mul_of_nonneg_left
      (hg U hu (fun _ h ↦ (hU _ h).1) Q J (hW hJ) (hs J hJ)) (corr_nonneg U f J))
  · rw [Nat.cast_pow]
    have he : 1 ≤ (Q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hQ)
    have hd : (2 + 8 * π^2) * ((Q:ℝ)^2 + 1 + (Q:ℝ)^2) ≤
        (2 + 8 * π^2) * 3 * (Q:ℝ)^2 := by
      linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 + 8 * π^2)]
    refine (mul_le_mul_of_nonneg_right hd (sum_nonneg (fun _ _ ↦ sq_nonneg _))).trans (le_of_eq ?_)
    field_simp

/-- Uniformity over intervals follows by translating the residue classes. -/
private theorem translate_residues {U : Finset ℕ} {a : ℕ} (ha : ∀ u ∈ U, a ≤ u) (p : ℕ) :
    #(residues (U.image (fun u ↦ u - a)) p) = #(residues U p) := by
  let g := fun x : ZMod p ↦ x - a
  have hinj : Function.Injective g := fun x y h ↦ by unfold g at h; exact sub_left_inj.mp h
  conv_rhs => rw [← card_image_of_injective _ hinj]
  unfold residues
  rw [image_image,image_image]
  exact congrArg Finset.card (image_congr fun u hu ↦ Nat.cast_sub (ha u hu))

private theorem translate_card {U : Finset ℕ} {a : ℕ} (ha : ∀ u ∈ U, a ≤ u) :
    #(U.image (fun u ↦ u - a)) = #U := by
  apply card_image_of_injOn
  intro x hx y hy he
  have := ha x hx
  have := ha y hy
  change x - a = y - a at he
  omega

/-- In particular every interval has a square-root bound, with no power of the logarithm. -/
theorem Decomposition.uniform (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite) :
    ∃ C : ℝ, 0 < C ∧ ∀ a X : ℕ, 0 < X → ∀ U : Finset ℕ,
      (∀ u ∈ U, u ∈ A ∧ a ≤ u ∧ u ≤ a + X) → (#U:ℝ) ≤ C * √X := by
  obtain ⟨c,hc,hg⟩ := h.gain_bound hA hB
  refine ⟨(2 + 8 * π^2) * 6 / c, by positivity, ?_⟩
  intro a X hX U hU
  rcases U.eq_empty_or_nonempty with he | hu
  · rw [he,card_empty, Nat.cast_zero]; positivity
  let Q := X.sqrt + 1
  have hQ : 0 < Q := Nat.zero_lt_succ _
  have hq : X ≤ Q^2 := by rw [sq]; exact (Nat.lt_succ_sqrt X).le
  have hq' : (Q:ℝ) ≤ 2 * √X := by
    have h1 : (X.sqrt:ℝ) ≤ √X := le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le _)
    have h2 : 1 ≤ (X.sqrt:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hX
    unfold Q; push_cast; linarith
  let T := U.image fun u ↦ u - a
  have ht : T.Nonempty := hu.image _
  have ha (u : ℕ) (hu : u ∈ U) := (hU u hu).2.1
  have hT (v : ℕ) (hv : v ∈ T) : v ≤ Q^2 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have := (hU u hu).2.2
    omega
  have hb (p : ℕ) : biasFactor T p = biasFactor U p := by
    unfold biasFactor invOcc T
    rw [translate_residues ha]
  have hh := sieve_count ht hT (sqFamily Q) (fun D h ↦ sqFamily_prime h)
    (fun D h ↦ sqFamily_bound h)
  have he : #T = #U := translate_card ha
  simp only [he,hb,Nat.cast_pow] at hh
  have hJ : (∅ : Finset ℕ) ∈ sqFamily Q := mem_sqFamily (by simp) (by rw [prod_empty]; exact hQ)
  have ho := hg U hu (fun u hu ↦ (hU u hu).1) Q ∅ hJ (by norm_num)
  simp only [totalGain, gain, empty_subset, if_true, prod_empty, one_mul, sdiff_empty] at ho
  have hcard := (mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg #U)).trans hh
  have he1 : 1 ≤ (Q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hQ)
  apply le_of_mul_le_mul_right _ (mul_pos hc (Nat.cast_pos.mpr hQ))
  apply hcard.trans
  have hh' : (Q:ℝ)^2 + 1 + (Q:ℝ)^2 ≤ 6 * Q * √X := by
    linarith only [he1, mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg Q)]
  refine (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 2 + 8 * π^2)).trans (le_of_eq ?_)
  field_simp

end
end Erdos431
