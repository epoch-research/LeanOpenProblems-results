import Submission.ListDef
import Submission.ZDiagOverlap

/-!
# Diagonal estimate for the rational frequencies

The weight kernel sending `x` to `x + freq i` contracts the potential `rho`
by `T^5 / T^k` (for `k > 5`). Indeed the support estimate gives `T^(-k)`
up to the two overlap charges. The numerator sum costs at most `T^3` and
the sparse denominator sum at most `T^2`. Starting at zero, the support is
small enough to apply this estimate throughout the `n` steps. At the end
we retain only tuples that returned to zero, where the potential is one.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip
open Finset Filter

namespace ZDiag

/-- One weighted step, first summing over numerators for each denominator. -/
private lemma step {T P : ℝ} {c k : ℕ} {S : Finset ℕ} {v : ℕ → ℝ}
    (hT : 1 < T) (hc : (2:ℝ)^c ≤ T) (hc' : 2 * ((c:ℝ) + 2) ≤ T)
    (hP : 1 < P) (hp : P ≤ T^c) (hS : S ⊆ seg (T^c))
    (hk : ∀ m ∈ S, k ≤ (big T m).card) (hv : Sparse T S v)
    (x : ℚ) (hx : (2:ℝ)^(big T x.den).card ≤ T) :
    ∑ i ∈ terms S P, wt v i * rho T (x + freq i) ≤ rho T x * (T^5 / T^k) := by
  have ht := zero_lt_one.trans hT
  have hr : 0 ≤ rho T x / T^k := by unfold rho; positivity
  rw [terms, sum_product]
  calc
    _ ≤ ∑ m ∈ S, rho T x / T^k * (v m * cost T (big T x.den) (big T m)) * T^3 := by
      refine sum_le_sum fun m hm ↦ ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (numerator_cost hT hc hc' hP hp (hS hm))
        (mul_nonneg hr (mul_nonneg (hv.1 m hm) (by unfold cost; positivity))))
      rw [mul_sum]
      refine sum_le_sum fun h hh ↦ ?_
      have hw : 0 ≤ wt v (m,h) := div_nonneg (hv.1 m hm) (Nat.cast_nonneg _)
      have hρ := rho_add hT (mem_seg.mp (hS hm)).1.ne' (mem_erase.mp hh).1 (hk m hm) x
      refine (mul_le_mul_of_nonneg_left hρ hw).trans_eq ?_
      dsimp [wt]
      ring
    _ = rho T x / T^k * (∑ m ∈ S, v m * cost T (big T x.den) (big T m)) * T^3 := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ rho T x / T^k * T^2 * T^3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sparse_cost ht hx hv) hr) (by positivity)
    _ = _ := by ring

/-- Separate the first coordinate in the finite set of tuples. -/
private lemma sum_tuple_succ (I : Finset (ℕ × ℤ)) (r : ℕ) (F : (Fin (r+1) → ℕ × ℤ) → ℝ) :
    ∑ f ∈ tuple I (r+1), F f =
      ∑ i ∈ I, ∑ f ∈ tuple I r, F (Fin.cons (α := fun _ ↦ ℕ × ℤ) i f) := by
  symm
  rw [← sum_product']
  refine sum_equiv (Fin.consEquiv (fun _ : Fin (r+1) ↦ ℕ × ℤ)) ?_ (fun _ _ ↦ rfl)
  intro j
  change j ∈ I ×ˢ tuple I r ↔ Fin.cons (α := fun _ ↦ ℕ × ℤ) j.1 j.2 ∈ tuple I (r+1)
  simp only [mem_product, tuple, Fintype.mem_piFinset, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ]

/-- Iterate the one-step estimate. Reserving `r*c` slots for the remaining
`r` steps makes the hypothesis stable under a shift of the starting point. -/
private lemma iterate {T A : ℝ} {c n : ℕ} {I : Finset (ℕ × ℤ)} {v : ℕ → ℝ}
    (hA : 0 ≤ A) (hw : ∀ i ∈ I, 0 ≤ wt v i)
    (hg : ∀ (x : ℚ), ∀ i ∈ I, (big T (x + freq i).den).card ≤ (big T x.den).card + c)
    (hs : ∀ x : ℚ, (big T x.den).card ≤ n*c →
      ∑ i ∈ I, wt v i * rho T (x + freq i) ≤ rho T x * A)
    (r : ℕ) (x : ℚ) (hx : (big T x.den).card + r*c ≤ n*c) :
    ∑ f ∈ tuple I r, (∏ j, wt v (f j)) * rho T (x + ∑ j, freq (f j)) ≤ rho T x * A^r := by
  induction r generalizing x with
  | zero => simp [tuple]
  | succ r ih =>
    rw [sum_tuple_succ]
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ← add_assoc, mul_assoc]
    calc
      _ ≤ ∑ i ∈ I, wt v i * (rho T (x + freq i) * A^r) := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (ih _ ?_) (hw i hi)
        have := hg x i hi
        rw [Nat.succ_mul] at hx
        omega
      _ = (∑ i ∈ I, wt v i * rho T (x + freq i)) * A^r := by
        simp_rw [← mul_assoc]; rw [← sum_mul]
      _ ≤ rho T x * A * A^r :=
        mul_le_mul_of_nonneg_right (hs x (by omega)) (pow_nonneg hA _)
      _ = _ := by rw [pow_succ', mul_assoc]

end ZDiag

open ZDiag

/-- The rationally diagonal contribution to the moment. -/
theorem diag : Diag := by
  intro c k n
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop ((2:ℝ)^c),
    eventually_ge_atTop (2 * ((c:ℝ) + 2)), eventually_ge_atTop ((2:ℝ)^(n*c))]
    with T hT hc hc' hn
  intro P hP hp S hS hk v hv
  have ht := zero_lt_one.trans hT
  have hw : ∀ i ∈ terms S P, 0 ≤ wt v i := fun i hi ↦
    div_nonneg (hv.1 i.1 (mem_product.mp hi).1) (Nat.cast_nonneg _)
  have hb := iterate (T := T) (n := n) (c := c) (A := T^5 / T^k) (by positivity) hw
    (fun x i hi ↦ card_step_le hT (hS (mem_product.mp hi).1) x i.2)
    (fun x hx ↦ step hT hc hc' hP hp hS hk hv x
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hx).trans hn)) n 0 (by simp [big])
  rw [rho_zero, one_mul] at hb
  refine le_trans ?_ hb
  rw [sum_filter]
  refine sum_le_sum fun f hf ↦ ?_
  by_cases he : (∑ i, freq (f i)) = 0
  · simp [he]
  · rw [if_neg he]
    exact mul_nonneg (prod_nonneg fun i _ ↦ hw _ (Fintype.mem_piFinset.mp hf i))
      (by unfold rho; positivity)

end E970.Zip
