import Submission.ScalarKernel

/-! Lift a Smith-coordinate gap certificate to one integer row at a dyadic width. -/

namespace E1

open Matrix Filter
open scoped BigOperators Topology

namespace Scalar

/-- After normalization, each lower-place digit vanishes. The offset `E` does
    not affect the leading coefficient, even for signed radices. -/
private lemma horner_limit {m : ℕ} (E : ℤ) (d y : Fin m → ℤ) (s : ℤ) :
    Tendsto (fun k : ℕ => ((horner ((2:ℤ)^k + E) d y s : ℤ) : ℝ) / ((2:ℝ)^k)^m)
      atTop (𝓝 (((∏ i, d i : ℤ) : ℝ) * s)) := by
  induction m with
  | zero => simp [horner]
  | succ m ih =>
    have hpow : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have h0 : Tendsto (fun k : ℕ => (y 0 : ℝ) / ((2:ℝ)^k)^(m+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop (by omega : m+1 ≠ 0)).comp hpow)
    have h1 : Tendsto (fun k : ℕ => 1 + (E : ℝ) / (2:ℝ)^k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (E:ℝ))).div_atTop hpow)
    have hh := h0.add ((h1.mul_const (d 0 : ℝ)).mul (ih (fun i => d i.succ) (fun i => y i.succ)))
    convert! hh using 1
    · ext k
      simp only [horner, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        pow_succ]
      field_simp
    · rw [Fin.prod_univ_succ, Int.cast_mul]; ring_nf

lemma row_limit {m : ℕ} (U : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ))
    (d : Fin m → ℤ) (E : ℤ) (i : Fin (m+1)) :
    Tendsto (fun k : ℕ => (row (functional U d ((2:ℤ)^k + E)) i : ℝ) / ((2:ℝ)^k)^m)
      atTop (𝓝 ((∏ j, d j : ℤ) : ℝ)) := by
  simpa only [row, functional_apply, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Int.cast_one, mul_one] using (horner_limit E d (digits U (Pi.single i 1)) 1)

end Scalar

open Scalar in
/-- Scalarization of an integer lattice gap with a supplied Smith basis. -/
theorem scalar_lift {m : ℕ} (U : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ))
    (d : Fin m → ℤ) (hd : ∀ i, d i ≠ 0)
    (gap : ∀ z : Fin m → ℤ, (∀ i, |U (fun j => d j * z j) i| ≤ 1) →
      |∑ i, U (fun j => d j * z j) i| ≤ 1 → z = 0)
    (K : ℝ) (hK : |((∏ i, d i : ℤ) : ℝ)| < K) :
    ∃ (k : ℕ) (b : Fin (m+1) → ℤ),
      (∀ x : Fin (m+1) → ℤ, b ⬝ᵥ x = 0 → (∀ i, |x i| < 2*(2:ℤ)^k) → x = 0) ∧
      (∀ i, |((b i : ℤ) : ℝ)| ≤ K * ((2:ℝ)^k)^m) := by
  obtain ⟨E, hE⟩ := kernel_offset U d hd gap
  let b (k : ℕ) := row (functional U d ((2:ℤ)^k + E))
  have hfit : ∀ᶠ k : ℕ in atTop, ∀ i, |(b k i : ℝ) / ((2:ℝ)^k)^m| < K :=
    eventually_all.mpr fun i => (row_limit U d E i).abs.eventually_lt_const hK
  obtain ⟨k, hk⟩ := hfit.exists
  refine ⟨k, b k, ?_, ?_⟩
  · intro x hx
    apply hE ((2:ℤ)^k) (by positivity) x
    exact (row_dot _ x).symm.trans hx
  · intro i
    have hp : 0 < ((2:ℝ)^k)^m := by positivity
    have h := hk i
    rw [abs_div, abs_of_pos hp] at h
    exact ((div_lt_iff₀ hp).mp h).le

end E1
