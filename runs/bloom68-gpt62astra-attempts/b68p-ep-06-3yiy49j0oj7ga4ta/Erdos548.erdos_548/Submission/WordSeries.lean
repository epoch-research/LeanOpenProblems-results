import Submission.Core

/-! # Geometric series for allowed and skipped names -/

namespace ES548
open Finset SimpleGraph MvPowerSeries
noncomputable section
variable {V : Type*}

private theorem coeff_words (s : Finset V) (d : V →₀ ℕ) :
    coeff d (words s) = coeff d ((∑ x ∈ s, name x) ^ d.degree) := rfl

theorem words_rec [Fintype V] (s : Finset V) : words s = 1 + words s * (∑ x ∈ s, name x) := by
  classical
  apply MvPowerSeries.ext
  intro d
  rw [coeff_words, map_add, mul_sum, map_sum]
  by_cases hd : d = 0
  · subst d
    simp [name, coeff_zero_mul_X]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ((Finsupp.degree_eq_zero_iff d).not.mpr hd)
  rw [hn, pow_succ, mul_sum, map_sum, coeff_one, if_neg hd, zero_add]
  refine sum_congr rfl fun x _ => ?_
  simp only [name, X_def, coeff_mul_monomial, mul_one, coeff_words]
  split_ifs with hx
  · have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hx)
    rw [map_add, Finsupp.degree_single, hn] at hdeg
    rw [Nat.succ.inj hdeg]
  · rfl

variable [Fintype V]

theorem skip_identity (G : SimpleGraph V) (x : V) :
    allWords V * skipWords G x * nbr G name x + skipWords G x = allWords V := by
  classical
  let s := univ.filter fun y => ¬ G.Adj x y
  let Z := ∑ y ∈ s, name y
  let N := nbr G name x
  let A := allWords V
  let B := skipWords G x
  have hN : (∑ y ∈ univ.filter (G.Adj x), name y) = N := by
    unfold N nbr
    apply sum_subtype
    simp [mem_neighborSet]
  have hsum : N + Z = ∑ y : V, name y := by
    rw [← hN]
    exact sum_filter_add_sum_filter_not univ (G.Adj x) name
  have hA : A = 1 + A * (N + Z) := by
    rw [hsum]
    exact words_rec univ
  have hB : B = 1 + B * Z := words_rec s
  -- Addition of series is pointwise addition of their natural coefficients.
  let : IsRightCancelAdd (Series V) := inferInstanceAs (IsRightCancelAdd ((V →₀ ℕ) → ℕ))
  apply add_right_cancel (b := A * B * Z)
  calc
    A * B * N + B + A * B * Z = (1 + A * (N + Z)) * B := by ring
    _ = A * B := congrArg (· * B) hA.symm
    _ = A * (1 + B * Z) := congrArg (A * ·) hB
    _ = _ := by ring

end
end ES548
