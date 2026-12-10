import Submission.E713.FanReach

/-! # The degree/slot inequality

The multiplicative inequality has no positivity hypotheses on the volume or
order. The quadratic version below keeps quantitative equality information.
-/
namespace E713.Fan
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- `volume³ ≤ n D I`, the Cauchy and Jensen budget bound. -/
theorem budget_reach (A : Finset V) (L : ℕ) : (volume G : ℝ)^3 ≤
    Fintype.card V * (arcs G (T G A L) : ℕ) * reach G A L := by
  let d (x : V) : ℝ := G.degree x
  let r (x : V) := Real.sqrt (d x)
  let S (x : V) : ℝ := ∑ a ∈ N G x, (T G A L x a : ℝ)
  let I (x : V) : ℝ := ∑ a ∈ N G x, d x / T G A L x a
  have dr (x) : r x ^ 2 = d x := Real.sq_sqrt (Nat.cast_nonneg _)
  have localCS (x) : (d x * r x)^2 ≤ S x * I x := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (N G x) (r := fun _ => r x)
      (f := fun a => (T G A L x a : ℝ)) (g := fun a => d x / T G A L x a)
      (fun _ _ => by positivity) (fun _ _ => by dsimp only [d]; positivity) (by
        intro a _; rw [dr,mul_comm,div_mul_cancel₀ _ (by exact_mod_cast (T_pos G A L x a).ne')])
    simpa only [sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,d] using h
  have h₁ := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ => show 0 ≤ S x from sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (fun x _ => show 0 ≤ I x from sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun x _ => localCS x)
  have h₂ := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := d) (f := fun x => d x*r x) (g := r)
    (fun x _ => mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (fun x _ => Real.sqrt_nonneg _)
    (fun x _ => by rw [mul_assoc, ← sq,dr,sq])
  have h₃ := sq_sum_le_card_mul_sum_sq (s := univ) (f := r)
  simp only [card_univ,dr] at h₃
  have hs : 0 ≤ ∑ x, d x := by dsimp only [d]; positivity
  have h₄ := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
  rw [mul_pow] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
  have h₆ : (∑ x, d x)^3 ≤ Fintype.card V * (∑ x, d x*r x)^2 := by
    rcases hs.eq_or_lt with h|h
    · simp only [← h,zero_pow (by decide : 3 ≠ 0)]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    · apply (mul_le_mul_iff_left₀ h).mp; nlinarith only [h₅]
  have h₇ := h₆.trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
  simpa only [S,I,d,volume,Nat.cast_sum,arcs,reach,mul_assoc] using h₇

end E713.Fan
