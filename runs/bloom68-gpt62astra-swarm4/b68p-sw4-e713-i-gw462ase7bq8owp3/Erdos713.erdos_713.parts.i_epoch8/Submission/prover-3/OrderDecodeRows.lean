import Submission.OrderDecodeCount

/-! # From intercalate tests to almost commuting rows -/

namespace Cap713.OrderDecode
open Finset Equiv
open scoped Classical
noncomputable section
variable {w : ℕ}

/-- Normalized Hamming distance, expressed as a failure probability. -/
def hd (a b : P w) : ℚ := 𝕄 x, bit (a x ≠ b x)

theorem hd_eq (a b : P w) : hd a b = (pd a b : ℚ) / w :=
  mean_bit (fun x => a x ≠ b x)

theorem hd_nonneg (a b : P w) : 0 ≤ hd a b := mean_nonneg (fun _ => bit_nonneg _)

theorem hd_self (a : P w) : hd a a = 0 := by simp [hd_eq, pd]

theorem hd_sym (a b : P w) : hd a b = hd b a := by simp only [hd_eq, pd, hammingDist_comm a b]

theorem hd_tri (a b c : P w) : hd a c ≤ hd a b + hd b c := by
  simp only [hd_eq, ← add_div, pd]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hammingDist_triangle (⇑a) b c

theorem hd_left (a b c : P w) : hd (a*b) (a*c) = hd b c := by
  simp only [hd, Perm.mul_apply, ne_eq, Equiv.apply_eq_iff_eq]

theorem hd_right (a b c : P w) : hd (a*c) (b*c) = hd a b :=
  mean_perm c (fun x => bit (a x ≠ b x))

theorem hd_to_inv (a : P w) : hd a a⁻¹ = hd (a*a) 1 := by
  rw [← hd_right a a⁻¹ a, inv_mul_cancel]

/-- Replace each outside row by its inverse, and use the square test on
`a⁻¹*b` to pass between this relative permutation and its inverse. -/
theorem commute_error (a b : P w) : hd (a*b) (b*a) ≤
    hd (a*a) 1 + hd ((a⁻¹*b)*(a⁻¹*b)) 1 + hd (b*b) 1 := by
  have h₁ := hd_tri (a*b) (a⁻¹*b) (b*a)
  have h₂ := hd_tri (a⁻¹*b) (b⁻¹*a) (b*a)
  have hm : hd (a⁻¹*b) (b⁻¹*a) = hd ((a⁻¹*b)*(a⁻¹*b)) 1 := by
    simpa only [mul_inv_rev, inv_inv] using hd_to_inv (a⁻¹*b)
  rw [hd_right, hd_to_inv] at h₁
  rw [hm, hd_right, hd_sym b⁻¹ b, hd_to_inv] at h₂
  linarith

/-- Statistics of the normalized row permutations and the independent column
permutations. They use the same relabeling of the symbol alphabet. -/
structure Rows (w : ℕ) where
  a : Fin w → P w
  c : Fin w → P w
  holes : (𝕄 i, 𝕄 x, bit (a i x ≠ c x i)) ≤ β
  invol : (𝕄 i, hd (a i * a i) 1) ≤ β
  comm : (𝕄 i, 𝕄 j, hd (a i * a j) (a j * a i)) ≤ 3*β

theorem rows_of_table (hw : 0 < w) (T : Table w)
    (h : (10^16-1)*w^3 ≤ 10^16*T.tests) : Nonempty (Rows w) := by
  obtain ⟨r, c, hr, hc⟩ := completions T
  have hf := failure_bound hw T h
  let rel (i j : Fin w) := (r i)⁻¹ * r j
  have ht : (𝕄 i, 𝕄 j, hd (rel i j * rel i j) 1) ≤ β := by
    refine le_trans ?_ hf
    apply mean_mono; intro i; apply mean_mono; intro j; apply mean_mono; intro x
    exact bit_mono (fun he hp => he (pass_square hr hp))
  obtain ⟨b, hb⟩ := exists_le_mean hw (fun i => 𝕄 j, hd (rel i j * rel i j) 1)
  let a := rel b
  let c' (x : Fin w) := (r b)⁻¹ * c x
  have hsq : (𝕄 i, hd (a i * a i) 1) ≤ β := hb.trans ht
  have hab (i j : Fin w) : (a i)⁻¹ * a j = rel i j := by simp [a, rel, mul_assoc]
  refine ⟨⟨a, c', ?_, hsq, ?_⟩⟩
  · simpa only [a, rel, c', Perm.mul_apply, ne_eq, Equiv.apply_eq_iff_eq] using
      disagreement_bound hw hr hc hf
  · have hpt (i j : Fin w) : hd (a i * a j) (a j * a i) ≤
        hd (a i * a i) 1 + hd (rel i j * rel i j) 1 + hd (a j * a j) 1 := by
      simpa only [hab] using commute_error (a i) (a j)
    have hh := mean_mono (fun i => mean_mono (hpt i))
    simp only [mean_add, mean_const hw] at hh
    linarith

end
end Cap713.OrderDecode
