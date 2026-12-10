import Submission.Ball
import Submission.Average

/-! A polynomial bound on the cardinality in terms of prime support. -/

namespace Erdos126Aux

private theorem min_weight_le_height {p z b d : ℕ} (hp : p.Prime) (hz : 0 < z)
    (hb : 0 < b) (hd : 0 < d) (hbd : b ≠ d) :
    min (weight p z b) (weight p z d) ≤ height b d := by
  have hdepth := min_plusDepth_le_minusDepth hp hz hb hd hbd
  have hlog := Real.log_natCast_nonneg p
  calc
    min (weight p z b) (weight p z d) ≤ diffWeight p b d := by
      simp only [weight, diffWeight, ← min_mul_of_nonneg _ _ hlog, ← Nat.cast_min]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdepth) hlog
    _ ≤ height b d := diffWeight_le_height hp hb hd hbd

/-- An average-height estimate gives a cubic bound in the number of distinct
prime factors of the product of the off-diagonal sums. -/
theorem size_bound (X : Finset ℕ) : X.card ≤ 2 + (∏ ⟨a,b⟩ ∈ X.offDiag, (a+b)).primeFactors.card +
      32 * (∏ ⟨a,b⟩ ∈ X.offDiag, (a+b)).primeFactors.card^3 := by
  classical
  let A := X.erase 0
  let P := ∏ ⟨a,b⟩ ∈ X.offDiag, (a+b)
  let S := P.primeFactors
  change X.card ≤ 2 + S.card + 32 * S.card^3
  have hcard : X.card - 1 ≤ A.card := Finset.pred_card_le_card_erase
  by_cases hA : A.card ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (lt_of_not_ge hA)
  have hpos : ∀ a ∈ A, 0 < a := fun _ ha ↦ Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
  have hP : 0 < P := by
    apply Finset.prod_pos
    rintro ⟨a, b⟩ hab
    have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    change 0 < a + b
    omega
  have hprime : ∀ p ∈ S, Nat.Prime p := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hfac : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S := by
    intro a ha b hb hne
    have hab : (a, b) ∈ X.offDiag := Finset.mem_offDiag.mpr
      ⟨Finset.mem_of_mem_erase ha, Finset.mem_of_mem_erase hb, hne⟩
    refine Nat.primeFactors_mono ?_ hP.ne'
    exact Finset.dvd_prod_of_mem (fun ⟨u, v⟩ ↦ u + v) hab
  have hs : 0 < S.card := Finset.card_pos.mpr <| Finset.Nonempty.mono (hfac x hx y hy hxy)
    (Nat.nonempty_primeFactors.mpr (Nat.add_le_add (hpos x hx) (hpos y hy)))
  -- Take an attained diameter over all ordered pairs in A.
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := (A ×ˢ A).exists_max_image (fun q ↦ height q.1 q.2)
    ⟨(x, y), Finset.mk_mem_product hx hy⟩
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hdiam (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : height a b ≤ height u v :=
    hmax (a, b) (Finset.mk_mem_product ha hb)
  have hH : Real.log 2 ≤ height u v :=
    (log_two_le_height (hpos x hx) (hpos y hy) hxy).trans (hdiam x hx y hy)
  have hbound := card_bound_of_height A S height weight (height u v)
    ((Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hH) hs ⟨u, hu, v, hv, rfl⟩
    height_comm height_self (fun a ha b hb ↦ height_nonneg (hpos a ha) (hpos b hb))
    (fun a ha b hb c hc ↦ height_triangle (hpos a ha) (hpos b hb) (hpos c hc))
    (average_height A S hpos hprime hfac hH hdiam)
    (fun z hz b hb hne ↦ height_le_sum_weight S (hpos z hz) (hpos b hb) (hfac z hz b hb hne))
    (fun p hp z hz b hb d hd hne ↦ min_weight_le_height (hprime p hp) (hpos z hz)
      (hpos b hb) (hpos d hd) hne)
  omega

end Erdos126Aux
