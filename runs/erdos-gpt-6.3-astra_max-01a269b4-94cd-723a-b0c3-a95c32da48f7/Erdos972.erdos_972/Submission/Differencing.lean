import Submission.PrimeBoundary
import Mathlib.Algebra.Order.Chebyshev

/-! Discrete oscillatory sums: a first difference bound and a spaced
van der Corput inequality. -/

noncomputable section
namespace Erdos972.VDC
open Erdos972.Analytic Finset Complex
open scoped ComplexConjugate

variable {N P H : ℕ} {A L T : ℝ}

lemma osc_conj (x : ℝ) : conj (osc x) = osc (-x) := by
  simp [osc,← Complex.exp_conj]

lemma osc_sub (x y : ℝ) : osc (x-y) = osc x * conj (osc y) := by
  rw [osc_conj,← osc_add,sub_eq_add_neg]

lemma osc_neg_norm {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ‖∑ i ∈ s, osc (-(f i))‖ = ‖∑ i ∈ s, osc (f i)‖ := by
  simp_rw [← osc_conj]
  rw [← map_sum, Complex.norm_conj]

private lemma oscillate (x y : ℝ) (hx : y < x) (hu : x-y ≤ 1) :
    ‖osc x * I - (↑((x-y)⁻¹) : ℂ) * (osc x - osc y)‖ ≤ x-y := by
  let d := x-y
  have hd : 0 < d := sub_pos.mpr hx
  have hd' : (d:ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  have hn : ‖(↑(-d):ℂ)*I‖ = d := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hd]
  have hh := Complex.norm_exp_sub_one_sub_id_le (hn.le.trans hu)
  rw [hn] at hh
  have e : osc y = osc x * cexp (↑(-d)*I) := by
    change osc y = osc x * osc (-d)
    rw [← osc_add,show x + -d = y by unfold d; ring]
  have he : osc x * I - (↑(d⁻¹) : ℂ) * (osc x - osc y) =
      osc x * (↑(d⁻¹) : ℂ) * (cexp (↑(-d)*I) - 1 - ↑(-d)*I) := by
    rw [e,ofReal_inv,ofReal_neg]
    field_simp; ring
  rw [he,norm_mul,norm_mul,norm_osc,one_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by field_simp; exact le_rfl)

private lemma partial_bound (f : ℕ → ℂ) (a : ℕ → ℝ) (hf : ∀ n, ‖f n‖ = 1)
    (ha : ∀ n < N, 0 ≤ a n ∧ a n ≤ a (n+1)) :
    ‖∑ n ∈ range N, (a n : ℂ) * (f n - f (n+1))‖ ≤ 2 * a N ∨ N = 0 := by
  induction N with
  | zero => exact Or.inr rfl
  | succ N ih =>
    left
    have e : ∑ n ∈ range (N+1), (a n : ℂ) * (f n - f (n+1)) =
        (a 0 : ℂ) * f 0 - (a (N+1) : ℂ) * f (N+1) +
          ∑ n ∈ range (N+1), (↑(a (n+1) - a n) : ℂ) * f (n+1) := by
      rw [← sum_range_sub' (fun i => (a i:ℂ) * f i), ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [ofReal_sub]; ring
    rw [e]
    have hn := (ha 0 (Nat.zero_lt_succ N)).1
    have hn' := (ha N (Nat.lt_succ_self N)).1.trans (ha N (Nat.lt_succ_self N)).2
    refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (norm_sum_le ..)).trans ?_)
    have he : ∑ n ∈ range (N+1), ‖(↑(a (n+1) - a n) : ℂ) * f (n+1)‖ = a (N+1) - a 0 := by
      rw [← sum_range_sub]
      refine sum_congr rfl fun n hn => ?_
      rw [norm_mul,hf,mul_one,norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (ha n (mem_range.mp hn)).2)]
    rw [he,norm_mul,norm_mul,hf,hf,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hn,abs_of_nonneg hn']
    linarith

/-- A monotone first-difference estimate; the final difference is also used. -/
lemma first (f : ℕ → ℝ) {δ ε : ℝ} (hd : 0 < δ) (he : ε ≤ 1)
    (hf : ∀ n ≤ N, δ ≤ f n - f (n+1) ∧ f n - f (n+1) ≤ ε)
    (hm : ∀ n < N, f (n+1) - f (n+2) ≤ f n - f (n+1)) :
    ‖∑ n ∈ range N, osc (f n)‖ ≤ 2 / δ + N * ε := by
  let a n := (f n - f (n+1))⁻¹
  let u n := osc (f n)
  let b n := (a n:ℂ)*(u n - u (n+1))
  have h₀ : ∀ n ≤ N, 0 < f n - f (n+1) := fun n hn => hd.trans_le (hf n hn).1
  have h : ‖∑ n ∈ range N, b n‖ ≤ 2 / δ := by
    rcases partial_bound u a (fun _ => norm_osc _) (N := N) (by
      intro n hn
      exact ⟨(inv_pos.mpr (h₀ n hn.le)).le,inv_anti₀ (h₀ (n+1) hn) (hm n hn)⟩) with h|h
    · rw [div_eq_mul_inv]
      exact h.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hd (hf N le_rfl).1) (by norm_num))
    · rw [h,range_zero,sum_empty,norm_zero]; positivity
  have h' : ‖(∑ n ∈ range N, osc (f n)) * I - ∑ n ∈ range N, b n‖ ≤ N * ε := by
    rw [sum_mul, ← sum_sub_distrib]
    have ht : ∀ n ∈ range N, ‖osc (f n) * I - b n‖ ≤ ε := by
      intro n hn
      have hn' := (mem_range.mp hn).le
      exact (oscillate _ _ (sub_pos.mp (h₀ n hn')) ((hf n hn').2.trans he)).trans (hf n hn').2
    simpa using norm_sum_le_of_le _ ht
  have hh := norm_le_norm_sub_add ((∑ n ∈ range N, osc (f n)) * I) (∑ n ∈ range N, b n)
  rw [norm_mul,norm_I,mul_one] at hh
  exact hh.trans ((add_le_add h' h).trans (add_comm ..).le)

private lemma shifted (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (i : ℕ) :
    ‖(∑ n ∈ range N, f n) - ∑ n ∈ range N, f (i+n)‖ ≤ 2 * i := by
  have h := sum_range_add f i N
  rw [add_comm i N,sum_range_add] at h
  rw [show (∑ n ∈ range N, f n) - ∑ n ∈ range N, f (i+n) =
      (∑ n ∈ range i, f n) - ∑ n ∈ range i, f (N+n) by linear_combination h]
  refine (norm_sub_le ..).trans ((add_le_add (norm_sum_le ..) (norm_sum_le ..)).trans ?_)
  simp [hf,two_mul]

private lemma square (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (hA : 0 ≤ A)
    (ht : ∀ i < P, ∀ j < P, i ≠ j →
      ‖∑ n ∈ range N, f (i*H+n) * conj (f (j*H+n))‖ ≤ A) :
    ‖∑ n ∈ range N, ∑ i ∈ range P, f (i*H+n)‖^2 ≤ N * (P*((N:ℝ)+P*A)) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [card_range]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he (n : ℕ) : ‖∑ i ∈ range P, f (i*H+n)‖^2 =
      ∑ i ∈ range P, ∑ j ∈ range P, (f (i*H+n)*conj (f (j*H+n))).re := by
    simp only [← Complex.re_sum,← mul_sum,← sum_mul,← map_sum,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  simp_rw [he]
  rw [sum_comm]
  have h (i : ℕ) (hi : i ∈ range P) : ∑ n ∈ range N,
      ∑ j ∈ range P, (f (i*H+n)*conj (f (j*H+n))).re ≤ N + P*A := by
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ range P, ((if i = j then (N:ℝ) else 0) + A) := by
        refine sum_le_sum fun j hj => ?_
        by_cases hh : i = j
        · subst j; simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hf,hA]
        · rw [if_neg hh,zero_add,← Complex.re_sum]
          exact (Complex.re_le_norm _).trans (ht _ (mem_range.mp hi) _ (mem_range.mp hj) hh)
      _ = _ := by simp [sum_add_distrib,hi]
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum h

/-- Compare the original sum with equal-weight translates spaced `H` apart. -/
lemma differ (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) (hA : 0 ≤ A)
    (ht : ∀ i < P, ∀ j < P, i ≠ j →
      ‖∑ n ∈ range N, f (i*H+n) * conj (f (j*H+n))‖ ≤ A) :
    P * ‖∑ n ∈ range N, f n‖ ≤ Real.sqrt (N * (P*((N:ℝ)+P*A))) + 2 * P^2 * (H:ℝ) := by
  let x := ∑ n ∈ range N, f n
  let y := ∑ n ∈ range N, ∑ i ∈ range P, f (i*H+n)
  have hy : ‖y‖ ≤ Real.sqrt (N * (P*((N:ℝ)+P*A))) := by
    exact Real.le_sqrt_of_sq_le (square f hf hA ht)
  have hz : ‖(P:ℂ) * x - y‖ ≤ 2 * (P:ℝ)^2 * H := by
    dsimp [y]
    rw [sum_comm,← nsmul_eq_mul,← card_range P,← sum_const,card_range,← sum_sub_distrib]
    have h (i : ℕ) (hi : i ∈ range P) :
        ‖x - ∑ n ∈ range N, f (i*H+n)‖ ≤ 2*(P:ℝ)*H := by
      exact (shifted f hf (i*H)).trans (by
        rw [Nat.cast_mul, mul_assoc]; gcongr; exact (mem_range.mp hi).le)
    simpa [sq,mul_assoc,mul_left_comm,mul_comm] using norm_sum_le_of_le _ h
  have h := norm_le_norm_sub_add ((P:ℂ) * x) y
  rw [norm_mul,Complex.norm_natCast] at h
  exact h.trans ((add_le_add hz hy).trans (add_comm ..).le)

end Erdos972.VDC
