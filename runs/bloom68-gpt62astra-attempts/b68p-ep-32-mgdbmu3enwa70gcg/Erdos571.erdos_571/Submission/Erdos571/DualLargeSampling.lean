import Submission.Erdos571.DualInputs

/-! A finite two-coordinate union bound. If every assignment of roles has a
failing ordered pair of distinct roles, bound the square mass of the whole
fibre by the ordered-pair failure count times the square of the role count.
This form needs no division, not even in an empty fibre. -/
namespace E571Work.Dual.Large
open Finset Function
noncomputable section
open scoped Classical

private lemma two_coords {I T : Type} [Fintype I] [Fintype T] {i j : I} (hij : i ≠ j)
    (w : T → T → ℝ) :
    (∑ f : I → T, w (f i) (f j)) * (Fintype.card T : ℝ)^2 =
    (Fintype.card (I → T) : ℝ) * (∑ p, ∑ q, w p q) := by
  let j' : {r // r ≠ i} := ⟨j, hij.symm⟩
  let Rest := ({r : {r // r ≠ i} // r ≠ j'} → T)
  let e : (I → T) ≃ T × (T × Rest) := (Equiv.funSplitAt i T).trans
    ((Equiv.refl T).prodCongr (Equiv.funSplitAt j' T))
  have hc := Fintype.card_congr e
  simp only [Fintype.card_prod] at hc
  have he := e.sum_comp (fun t : T × (T × Rest) ↦ w t.1 t.2.1)
  change (∑ f : I → T, w (f i) (f j)) = _ at he
  rw [he, hc]; simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum, Nat.cast_mul]; ring

/-- Exact finite sampling, with replacement, in a possibly empty fibre. The
relation need not be symmetric: failures in both orders are charged. -/
theorem square_le_of_no_tuple {T I : Type} [Fintype I] (A : Finset T) (C : T → T → Prop)
    (hn : ¬ ∃ f : I → T, (∀ i, f i ∈ A) ∧ Pairwise (fun i j ↦ C (f i) (f j))) :
    (A.card : ℝ)^2 ≤ (Fintype.card I : ℝ)^2 *
      (∑ p ∈ A, ∑ q ∈ A, if ¬ C p q then (1:ℝ) else 0) := by
  rcases A.eq_empty_or_nonempty with rfl|ha
  · simp
  let : Nonempty A := ha.to_subtype
  let w (p q : A) : ℝ := if ¬ C p q then 1 else 0
  let cost (f : I → A) (ij : I × I) := if ij.1 ≠ ij.2 then w (f ij.1) (f ij.2) else 0
  have hw (p q : A) : 0 ≤ w p q := by dsimp [w]; split <;> norm_num
  have covered (f : I → A) : (1:ℝ) ≤ ∑ z, cost f z := by
    have h : ¬ Pairwise (fun i j ↦ C (f i) (f j)) := fun hh ↦
      hn ⟨fun i ↦ f i, fun i ↦ (f i).2, hh⟩
    unfold Pairwise at h; push Not at h
    obtain ⟨i,j,hij,hh⟩ := h
    calc 1 = cost f (i,j) := by simp [cost, hij, w, hh]
         _ ≤ _ := single_le_sum (f := cost f) (fun z _ ↦ by dsimp [cost]; split <;> positivity [hw]) (mem_univ _)
  let tot := (Fintype.card (I → A) : ℝ)
  have ht : 0 < tot := by dsimp [tot]; exact_mod_cast Fintype.card_pos
  let n := (Fintype.card A : ℝ)
  let bad := ∑ p, ∑ q, w p q
  have hbad : 0 ≤ bad := sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦ hw p q
  have c (z : I × I) : (∑ f, cost f z) * n^2 ≤ tot * bad := by
    by_cases h : z.1 ≠ z.2
    · simpa only [cost, if_pos h] using (two_coords h w).le
    · simpa only [cost, if_neg h, sum_const_zero, zero_mul] using mul_nonneg ht.le hbad
  have hcov : tot ≤ ∑ z, ∑ f, cost f z := by
    rw [sum_comm]; simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one, tot] using
      (sum_le_sum (s := univ) (fun f _ ↦ covered f))
  have main : tot * n^2 ≤ tot * ((Fintype.card I : ℝ)^2 * bad) := calc
    _ ≤ (∑ z, ∑ f, cost f z) * n^2 := mul_le_mul_of_nonneg_right hcov (sq_nonneg _)
    _ = _ := sum_mul ..
    _ ≤ ∑ _z : I × I, tot * bad := sum_le_sum fun z _ ↦ c z
    _ = _ := by simp [Fintype.card_prod]; ring
  have h := (mul_le_mul_iff_right₀ ht).mp main
  have he : bad = ∑ p ∈ A, ∑ q ∈ A, if ¬ C p q then (1:ℝ) else 0 := by
    dsimp only [bad, w]
    rw [← sum_coe_sort A (fun p ↦ ∑ q ∈ A, if ¬ C p q then (1:ℝ) else 0)]
    apply sum_congr rfl; intro p _; exact sum_coe_sort A (fun q ↦ if ¬ C p q then (1:ℝ) else 0)
  simpa only [n, Fintype.card_coe, he] using h

end
end E571Work.Dual.Large
