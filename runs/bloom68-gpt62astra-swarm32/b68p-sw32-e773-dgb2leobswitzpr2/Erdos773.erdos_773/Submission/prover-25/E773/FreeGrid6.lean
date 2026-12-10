import Submission.E773.Defs

/-! # Exact grid Parseval for a retained Wigner slot

The grid uses counting measure. `W` has one factor of `N⁻¹`, and `l2sq` has one
rather than two: the resulting Parseval factor is `Q/N`. Only the summation index
of `W` needs to lie in the signed box; the input itself can be arbitrary.
-/

namespace E773.FreeGrid6

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The literal grid point `j/q` in the unit additive circle. -/
def frac (q j : ℕ) : T := (((j : ℝ) / q : ℝ) : T)

private lemma e_add (x y : T) : e (x + y) = e x * e y := by
  simp only [e, AddChar.map_add_eq_mul, Circle.coe_mul]

private lemma conj_e (x : T) : conj (e x) = e (-x) := by
  simp only [e, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- Character orthogonality with literal natural grid labels and an integer mode. -/
theorem sum_e_frac {Q : ℕ} (hQ : 0 < Q) (k : ℤ) :
    ∑ j ∈ range Q, e (k • frac Q j) = if (Q : ℤ) ∣ k then (Q : ℂ) else 0 := by
  let : NeZero Q := ⟨hQ.ne'⟩
  calc
    _ = ∑ x : ZMod Q, ZMod.stdAddChar (x * (k : ZMod Q)) := by
      refine sum_nbij' (fun j : ℕ => (j : ZMod Q)) ZMod.val (by simp) ?_ ?_ ?_ ?_
      · exact fun x _ => mem_range.mpr (ZMod.val_lt x)
      · exact fun j hj => ZMod.val_natCast_of_lt (mem_range.mp hj)
      · exact fun x _ => ZMod.natCast_zmod_val x
      · intro j _
        change e _ = e (ZMod.toAddCircle ((j : ZMod Q) * (k : ZMod Q)))
        rw [mul_comm, ← zsmul_eq_mul, map_zsmul, ZMod.toAddCircle_natCast]
        rfl
    _ = _ := by
      simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q), ZMod.card,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      split_ifs <;> simp

/-- On a translated grid with integer multiplier `σ`, a mode survives exactly
when `Q ∣ k*σ`; its translation phase is retained. -/
theorem sum_e_frac_shift {Q : ℕ} (hQ : 0 < Q) (k σ : ℤ) (x : T) :
    ∑ j ∈ range Q, e (k • (x + σ • frac Q j)) =
      if (Q : ℤ) ∣ k * σ then (Q : ℂ) * e (k • x) else 0 := by
  simp only [smul_add, ← mul_zsmul, e_add, ← mul_sum, sum_e_frac hQ]
  split_ifs <;> ring

/-- A finite cross moment, with all alias pairs kept if the grid undersamples.
The coefficients need not be real and the two summation sets need not agree. -/
theorem sum_mul_conj_frac {Q : ℕ} (hQ : 0 < Q) (S R : Finset ℤ) (A B : ℤ → ℂ)
    (x : T) (σ : ℤ) :
    (∑ j ∈ range Q, (∑ n ∈ S, A n * e ((-n) • (x + σ • frac Q j))) *
      conj (∑ m ∈ R, B m * e ((-m) • (x + σ • frac Q j)))) =
      (Q : ℂ) * ∑ n ∈ S, ∑ m ∈ R with (Q : ℤ) ∣ (m-n)*σ,
        A n * conj (B m) * e ((m-n) • x) := by
  have expand (t : T) : (∑ n ∈ S, A n * e ((-n) • t)) * conj (∑ m ∈ R, B m * e ((-m) • t)) =
      ∑ n ∈ S, ∑ m ∈ R, A n * conj (B m) * e ((m-n) • t) := by
    rw [map_sum, sum_mul_sum]
    apply sum_congr rfl; intro n _
    apply sum_congr rfl; intro m _
    rw [map_mul, conj_e, ← neg_smul, neg_neg, show m-n = -n+m by omega, add_smul, e_add]
    ring
  simp_rw [expand]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl; intro n _
  rw [sum_comm, sum_filter, mul_sum]
  apply sum_congr rfl; intro m _
  rw [← mul_sum, sum_e_frac_shift hQ]
  split_ifs <;> ring

/-- No distinct modes of `box N` alias if `2*N<Q`. The integer multiplier may be
any unit modulo `Q` and the translation is arbitrary. This form has no `1/N`
normalization. -/
theorem sum_norm_sq_box {N Q : ℕ} (hQ : 2*N < Q) (A : ℤ → ℂ) (x : T) (σ : ℤ)
    (hσ : IsCoprime (Q : ℤ) σ) :
    (∑ j ∈ range Q, ‖∑ n ∈ box N, A n * e ((-n) • (x + σ • frac Q j))‖ ^ 2) =
      (Q : ℝ) * ∑ n ∈ box N, ‖A n‖ ^ 2 := by
  have hQz : 2 * (N : ℤ) < Q := by exact_mod_cast hQ
  have diag {n : ℤ} (hn : n ∈ box N) :
      (box N).filter (fun m => (Q : ℤ) ∣ (m-n)*σ) = {n} := by
    ext m
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp hm
      obtain ⟨h₃, h₄⟩ := mem_Icc.mp hn
      exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (hσ.dvd_of_dvd_mul_right hd)
        (abs_lt.mpr ⟨by omega, by omega⟩))
    · rintro rfl; simp [hn]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast, Complex.sq_norm,
    ← Complex.mul_conj]
  rw [sum_mul_conj_frac (by omega)]
  congr 1
  apply sum_congr rfl; intro n hn
  simp [diag hn, e]

/-- Shifted-grid Parseval for the actual `W`, with arbitrary frequency offset and
any multiplier coprime to `Q`. No support, boundedness, or lag restriction. -/
theorem W_parseval_coprime {N Q : ℕ} (hQ : 2*N < Q) (f : RF) (h : ℤ) (x : T) (σ : ℤ)
    (hσ : IsCoprime (Q : ℤ) σ) :
    (∑ j ∈ range Q, ‖W N f h (x + σ • frac Q j)‖ ^ 2) =
      (Q : ℝ)/N * l2sq N (fun n => f (n+h)*f n) := by
  simp only [W, norm_div, div_pow, Complex.norm_natCast, ← sum_div]
  rw [sum_norm_sq_box hQ (fun n => ((f (n+h)*f n : ℝ) : ℂ)) x σ hσ]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, l2sq, mean]
  rw [div_mul_div_comm, sq (N : ℝ)]

/-- Translated `+` or `−` grid; the right side is independent of both choices. -/
theorem W_parseval_signed {N Q : ℕ} (hQ : 2*N < Q) (f : RF) (h : ℤ) (x : T) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) :
    (∑ j ∈ range Q, ‖W N f h (x + σ • frac Q j)‖ ^ 2) =
      (Q : ℝ)/N * l2sq N (fun n => f (n+h)*f n) :=
  W_parseval_coprime hQ f h x σ (by
    rcases hσ with rfl | rfl
    · exact isCoprime_one_right
    · exact isCoprime_one_right.neg_right)

/-- Exact complete-grid second moment in the normalization of `E773.l2sq`. -/
theorem W_parseval {N Q : ℕ} (hQ : 2*N < Q) (f : RF) (h : ℤ) :
    (∑ j ∈ range Q, ‖W N f h (frac Q j)‖ ^ 2) =
      (Q : ℝ)/N * l2sq N (fun n => f (n+h)*f n) := by
  simpa only [one_smul, zero_add] using W_parseval_signed hQ f h 0 1 (Or.inl rfl)

/-- Writing `j=b+P*v` with the base `b` on the outside covers the smaller
complete grid once, without any coprimality restriction on `P,m`. -/
theorem sum_base_branch {M : Type*} [AddCommMonoid M] (P m : ℕ) (A : ℕ → M) :
    (∑ b ∈ range P, ∑ v ∈ range m, A (b + P*v)) = ∑ j ∈ range (P*m), A j := by
  rw [sum_comm]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
    simp only [Nat.add_comm]

/-- Exact smaller-grid mass written as the double sum of *actual* branch values. -/
theorem W_parseval_branches {N P m : ℕ} (hQ : 2*N < P*m) (f : RF) (h : ℤ) (x : T) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) :
    (∑ b ∈ range P, ∑ v ∈ range m, ‖W N f h (x + σ • frac (P*m) (b + P*v))‖ ^ 2) =
      ((P*m : ℕ) : ℝ)/N * l2sq N (fun n => f (n+h)*f n) := by
  calc
    _ = ∑ j ∈ range (P*m), ‖W N f h (x + σ • frac (P*m) j)‖ ^ 2 := sum_base_branch P m _
    _ = _ := W_parseval_signed hQ f h x σ hσ

/-- The sum of the squared packet norms `u(b)` is exactly the retained-slot
second moment. The displayed sqrt-sum is definitionally the signed Wigner
specialization of `CRTTriangle6.gridPacketL2`, without importing that module. -/
theorem W_packet_parseval {N P m : ℕ} (hQ : 2*N < P*m) (f : RF) (h σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) :
    (∑ b ∈ range P, (√(∑ v ∈ range m, ‖W N f h (σ • frac (P*m) (b + P*v))‖ ^ 2)) ^ 2) =
      ((P*m : ℕ) : ℝ)/N * l2sq N (fun n => f (n+h)*f n) := by
  simp_rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  simpa only [zero_add] using W_parseval_branches hQ f h 0 σ hσ

/-- A whole number of periods may be added to the numerator, even for unreduced `j`. -/
theorem frac_period (q j r : ℕ) : frac q (j + q*r) = frac q j := by
  by_cases hq : q = 0
  · simp [hq]
  let : NeZero q := ⟨hq⟩
  simp only [frac, ← ZMod.toAddCircle_natCast]
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

/-- A stride cancels its corresponding denominator factor as an equality in `T`. -/
theorem frac_stride {c : ℕ} (hc : 0 < c) (q j : ℕ) : (c : ℤ) • frac (c*q) j = frac q j := by
  simp only [frac, ← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
  apply congrArg (fun t : ℝ => (t : T))
  rw [← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hc.ne')]

/-- Exact signed-slot frequency reduction on the larger common grid. This is not
just a norm equality. It holds for any integer `σ` and requires neither `b<P`
nor `s<c*m`. -/
theorem frac_common_slot {c : ℕ} (hc : 0 < c) (P m b s : ℕ) (σ : ℤ) :
    (σ * (c : ℤ)) • frac (P*(c*m)) (b + P*s) = σ • frac (P*m) (b + P*(s%m)) := by
  have hind : b + P*s = (b + P*(s%m)) + (P*m)*(s/m) := by
    calc
      _ = b + P*(s%m + m*(s/m)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [Nat.mul_left_comm P, mul_zsmul, frac_stride hc, hind, frac_period]

/-- Norm form ready to rewrite a single slot of a compatible-branch Wigner product. -/
theorem W_common_slot {c : ℕ} (hc : 0 < c) (P m b s N : ℕ) (f : RF) (h σ : ℤ) :
    ‖W N f h ((σ * (c : ℤ)) • frac (P*(c*m)) (b + P*s))‖ =
      ‖W N f h (σ • frac (P*m) (b + P*(s%m)))‖ := by
  rw [frac_common_slot hc]

end
end E773.FreeGrid6
