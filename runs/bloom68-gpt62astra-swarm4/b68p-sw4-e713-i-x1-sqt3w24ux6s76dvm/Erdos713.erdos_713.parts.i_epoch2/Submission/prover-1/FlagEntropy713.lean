import Submission.FlagWalkDefs
import Submission.FlagEntropyKernel713
import Submission.FlagEntropyFinite713

/-! # Entropy increments along dyadic powers of the reversible flag walk

All expectations below are finite sums of real numbers. Their marginal identities
use convolution and stationarity; there are no conditional path probabilities to
choose at zero-mass endpoint pairs.
-/

set_option warningAsError true

namespace FlagWalk.Complex
open Finset Real
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

/-- Mean row entropy at time `t`, for the stationary initial state. -/
noncomputable def walkEntropy (t : ℕ) : ℝ :=
  ∑ x, C.pi x * (-(∑ z, C.powK t x z * log (C.powK t x z)))

/-- The stationary mass of large forward likelihood ratios in a pair of `l`-step moves. -/
noncomputable def badMass (l : ℕ) (L : ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, if L * C.powK (l+l) x z < C.powK l y z
    then C.pi x * C.powK l x y * C.powK l y z else 0

/-- The analogous event with the tests transposed, under the same stationary triple law. -/
noncomputable def badMassRev (l : ℕ) (L : ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, if L * C.powK (l+l) z x < C.powK l y x
    then C.pi x * C.powK l x y * C.powK l y z else 0

private lemma sum_reverse {I : Type*} [Fintype I] (f : I → I → I → ℝ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ y, ∑ x, f x y z := by
  calc
    _ = ∑ x, ∑ z, ∑ y, f x y z := sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, f x y z := Finset.sum_comm
    _ = _ := sum_congr rfl fun _ _ => Finset.sum_comm

theorem badMassRev_eq (l : ℕ) (L : ℝ) : C.badMassRev l L = C.badMass l L := by
  unfold badMassRev badMass
  rw [sum_reverse]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  split
  · exact C.powK_triple_balance l l z y x
  · rfl

/-- Forgetting the initial state leaves the stationary law of `(y,z)`. -/
private theorem marginal_yz (t u : ℕ) (f : C.F → C.F → ℝ) :
    (∑ x, ∑ y, ∑ z, C.pi x * C.powK t x y * C.powK u y z * f y z) =
      ∑ y, C.pi y * ∑ z, C.powK u y z * f y z := by
  calc
    _ = ∑ y, ∑ x, (C.pi x * C.powK t x y) * (∑ z, C.powK u y z * f y z) := by
      simp only [Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp only [← Finset.sum_mul, C.powK_stationary]

/-- Forgetting the middle state composes the two kernels. -/
private theorem marginal_xz (t u : ℕ) (f : C.F → C.F → ℝ) :
    (∑ x, ∑ y, ∑ z, C.pi x * C.powK t x y * C.powK u y z * f x z) =
      ∑ x, C.pi x * ∑ z, C.powK (t+u) x z * f x z := by
  apply sum_congr rfl
  intro x _
  simp only [C.powK_add t u, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Comparison with the uniform row gives the entropy budget. -/
theorem walkEntropy_bounds (t : ℕ) :
    0 ≤ C.walkEntropy t ∧ C.walkEntropy t ≤ log (Fintype.card C.F) := by
  have hr (x : C.F) := @FiniteEntropy.rowEntropy_bounds C.F _ ⟨x⟩ (C.powK t x)
    (C.powK_nonneg t x) (C.powK_row_sum t x)
  constructor
  · exact sum_nonneg fun x _ => mul_nonneg (C.pi_nonneg x) (hr x).1
  · calc
      _ ≤ ∑ x, C.pi x * log (Fintype.card C.F) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hr x).2 (C.pi_nonneg x)
      _ = log (Fintype.card C.F) := by rw [← Finset.sum_mul, C.pi_sum, one_mul]

/-- Average KL cost of the `u`-step row from the middle state relative to the
`(t+u)`-step row from the initial state. -/
noncomputable def meanKL (t u : ℕ) : ℝ :=
  ∑ x, ∑ y, (C.pi x * C.powK t x y) * FiniteEntropy.kl (C.powK u y) (C.powK (t+u) x)

/-- Entropy increment identity, by taking the two marginals of the triple law. -/
theorem meanKL_eq (t u : ℕ) : C.meanKL t u = C.walkEntropy (t+u) - C.walkEntropy u := by
  unfold meanKL FiniteEntropy.kl
  calc
    _ = (∑ x, ∑ y, ∑ z, C.pi x * C.powK t x y * C.powK u y z * log (C.powK u y z)) -
          ∑ x, ∑ y, ∑ z, C.pi x * C.powK t x y * C.powK u y z * log (C.powK (t+u) x z) := by
      simp only [mul_sub, Finset.mul_sum, sum_sub_distrib, mul_assoc]
    _ = _ := by
      rw [C.marginal_yz t u (fun y z => log (C.powK u y z)),
        C.marginal_xz t u (fun x z => log (C.powK (t+u) x z))]
      simp only [walkEntropy, mul_neg, sum_neg_distrib]
      ring

/-- The only support fact needed for KL: a positive transition from `x` to `y`
ensures absolute continuity of the `u`-step row at `y` with respect to the combined row. -/
private theorem row_support (t u : ℕ) (x y : C.F) (hxy : 0 < C.powK t x y)
    (z : C.F) (hyz : 0 < C.powK u y z) : 0 < C.powK (t+u) x z :=
  (mul_pos hxy hyz).trans_le (C.powK_mul_le_add t u x y z)

theorem meanKL_nonneg (t u : ℕ) : 0 ≤ C.meanKL t u := by
  apply sum_nonneg
  intro x _
  apply sum_nonneg
  intro y _
  rcases (C.powK_nonneg t x y).eq_or_lt with hxy | hxy
  · simp only [← hxy, mul_zero, zero_mul, le_refl]
  · exact mul_nonneg (mul_nonneg (C.pi_nonneg x) hxy.le)
      (FiniteEntropy.kl_nonneg _ _ (C.powK_nonneg u y) (C.powK_nonneg (t+u) x)
        (C.row_support t u x y hxy) (C.powK_row_sum u y) (C.powK_row_sum (t+u) x))

theorem walkEntropy_mono : Monotone C.walkEntropy := by
  intro t u h
  have hkl := C.meanKL_nonneg (u-t) t
  rw [C.meanKL_eq, Nat.sub_add_cancel h] at hkl
  exact sub_nonneg.mp hkl

/-- Before selecting a scale, a single entropy increment controls the forward bad mass. -/
theorem badMass_mul_log_le (l : ℕ) (L : ℝ) (hL : 1 < L) :
    C.badMass l L * log L ≤ C.walkEntropy (l+l) - C.walkEntropy l + 1 := by
  have hrow (x y : C.F) :
      (∑ z, if L * C.powK (l+l) x z < C.powK l y z
        then C.pi x * C.powK l x y * C.powK l y z else 0) * log L ≤
      (C.pi x * C.powK l x y) * (FiniteEntropy.kl (C.powK l y) (C.powK (l+l) x) + 1) := by
    calc
      _ = (C.pi x * C.powK l x y) *
            ((∑ z, if L * C.powK (l+l) x z < C.powK l y z then C.powK l y z else 0) * log L) := by
        rw [← mul_assoc, Finset.mul_sum]
        simp only [mul_ite, mul_zero]
      _ ≤ _ := by
        rcases (C.powK_nonneg l x y).eq_or_lt with hxy | hxy
        · simp only [← hxy, mul_zero, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left
            (FiniteEntropy.tail_mul_log_le _ _ L hL (C.powK_nonneg l y)
              (C.powK_nonneg (l+l) x) (C.row_support l l x y hxy) (C.powK_row_sum (l+l) x))
            (mul_nonneg (C.pi_nonneg x) hxy.le)
  calc
    _ = ∑ x, ∑ y, (∑ z, if L * C.powK (l+l) x z < C.powK l y z
          then C.pi x * C.powK l x y * C.powK l y z else 0) * log L := by
      simp only [badMass, Finset.sum_mul]
    _ ≤ ∑ x, ∑ y, (C.pi x * C.powK l x y) * (FiniteEntropy.kl (C.powK l y) (C.powK (l+l) x) + 1) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => hrow x y
    _ = C.meanKL l l + 1 := by
      simp only [meanKL, mul_add, mul_one, sum_add_distrib, ← Finset.mul_sum, powK_row_sum, C.pi_sum]
    _ = _ := by rw [C.meanKL_eq]

theorem badMassRev_mul_log_le (l : ℕ) (L : ℝ) (hL : 1 < L) :
    C.badMassRev l L * log L ≤ C.walkEntropy (l+l) - C.walkEntropy l + 1 := by
  rw [C.badMassRev_eq]
  exact C.badMass_mul_log_le l L hL

/-- The KL costs of the dyadic scales telescope exactly. -/
theorem sum_dyadic_meanKL (K : ℕ) :
    ∑ s ∈ range K, C.meanKL (2^s) (2^s) = C.walkEntropy (2^K) - C.walkEntropy 1 := by
  calc
    _ = ∑ s ∈ range K, (C.walkEntropy (2^(s+1)) - C.walkEntropy (2^s)) := by
      apply sum_congr rfl
      intro s _
      rw [C.meanKL_eq, pow_succ, mul_two]
    _ = _ := by
      simpa only [pow_zero] using Finset.sum_range_sub (fun s => C.walkEntropy (2^s)) K

/-- One of the `K` dyadic scales spends at most a `1/K` share of the log-cardinality budget. -/
theorem exists_dyadic_meanKL_le (K : ℕ) (hK : 0 < K) :
    ∃ s < K, C.meanKL (2^s) (2^s) ≤ log (Fintype.card C.F) / (K : ℝ) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hsum : ∑ s ∈ range K, C.meanKL (2^s) (2^s) ≤
      ∑ _s ∈ range K, log (Fintype.card C.F) / (K : ℝ) := by
    rw [C.sum_dyadic_meanKL, sum_const, card_range, nsmul_eq_mul]
    have hcancel : (K : ℝ) * (log (Fintype.card C.F) / (K : ℝ)) = log (Fintype.card C.F) := by
      field_simp
    rw [hcancel]
    exact (sub_le_self _ (C.walkEntropy_bounds 1).1).trans (C.walkEntropy_bounds (2^K)).2
  obtain ⟨s, hs, h⟩ := exists_le_of_sum_le (show (range K).Nonempty from ⟨0, mem_range.mpr hK⟩) hsum
  exact ⟨s, mem_range.mp hs, h⟩

/-- Select the scale before the threshold. At this same scale the bound holds for
*every* `L > 1`, in both orientations. -/
theorem exists_dyadic_badMass_le_all (K : ℕ) (hK : 0 < K) :
    ∃ s < K, ∀ (L : ℝ), 1 < L →
      C.badMass (2^s) L ≤ (log (Fintype.card C.F) / (K : ℝ) + 1) / log L ∧
      C.badMassRev (2^s) L ≤ (log (Fintype.card C.F) / (K : ℝ) + 1) / log L := by
  obtain ⟨s, hs, h⟩ := C.exists_dyadic_meanKL_le K hK
  rw [C.meanKL_eq] at h
  refine ⟨s, hs, fun L hL => ?_⟩
  have hf : C.badMass (2^s) L ≤ (log (Fintype.card C.F) / (K : ℝ) + 1) / log L :=
    (le_div_iff₀ (log_pos hL)).mpr <| (C.badMass_mul_log_le (2^s) L hL).trans (add_le_add_left h 1)
  exact ⟨hf, (C.badMassRev_eq _ L).le.trans hf⟩

/-- Main finite dyadic estimate, with the transposed event on the very same stationary triples. -/
theorem exists_dyadic_badMass_le (K : ℕ) (hK : 0 < K) (L : ℝ) (hL : 1 < L) :
    ∃ s < K,
      C.badMass (2^s) L ≤ (log (Fintype.card C.F) / (K : ℝ) + 1) / log L ∧
      C.badMassRev (2^s) L ≤ (log (Fintype.card C.F) / (K : ℝ) + 1) / log L := by
  obtain ⟨s, hs, h⟩ := C.exists_dyadic_badMass_le_all K hK
  exact ⟨s, hs, h L hL⟩

/-- If at most `n²` flags are active, the state-space entropy budget is at most `2 log n`. -/
theorem log_flagCard_le_two_log (n : ℕ) (hn : Fintype.card C.F ≤ n^2) :
    log (Fintype.card C.F) ≤ 2 * log n := by
  have hc : 0 < Fintype.card C.F := by
    apply Nat.pos_of_ne_zero
    intro h
    let _ : IsEmpty C.F := Fintype.card_eq_zero_iff.mp h
    have he := C.pi_sum
    rw [Finset.sum_of_isEmpty] at he
    exact zero_ne_one he
  have hc' : 0 < (Fintype.card C.F : ℝ) := by exact_mod_cast hc
  have hn' : (Fintype.card C.F : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hn
  simpa only [log_pow, Nat.cast_ofNat] using log_le_log hc' hn'

/-- Finite-`n` version with an external bound on the number of active flags. -/
theorem exists_dyadic_badMass_le_of_card_le_sq (K : ℕ) (hK : 0 < K) (L : ℝ) (hL : 1 < L)
    (n : ℕ) (hn : Fintype.card C.F ≤ n^2) :
    ∃ s < K,
      C.badMass (2^s) L ≤ (2 * log n / (K : ℝ) + 1) / log L ∧
      C.badMassRev (2^s) L ≤ (2 * log n / (K : ℝ) + 1) / log L := by
  obtain ⟨s, hs, hf, hr⟩ := C.exists_dyadic_badMass_le K hK L hL
  have h := div_le_div_of_nonneg_right
    (add_le_add_left (div_le_div_of_nonneg_right (C.log_flagCard_le_two_log n hn) (Nat.cast_nonneg K)) 1)
    (log_pos hL).le
  exact ⟨s, hs, hf.trans h, hr.trans h⟩

/-- In a finite host no separate bound on the number of flags is needed. -/
theorem exists_dyadic_badMass_le_vertices [Fintype V] (K : ℕ) (hK : 0 < K) (L : ℝ) (hL : 1 < L) :
    ∃ s < K,
      C.badMass (2^s) L ≤ (2 * log (Fintype.card V) / (K : ℝ) + 1) / log L ∧
      C.badMassRev (2^s) L ≤ (2 * log (Fintype.card V) / (K : ℝ) + 1) / log L := by
  apply C.exists_dyadic_badMass_le_of_card_le_sq K hK L hL
  calc
    Fintype.card C.F = C.flags.card := Fintype.card_coe _
    _ ≤ Fintype.card (V × V) := Finset.card_le_univ _
    _ = (Fintype.card V)^2 := by rw [Fintype.card_prod, pow_two]

/-- Filtered-sum form of the forward event, convenient for comparisons with other bad events. -/
theorem badMass_eq_sum_filter (l : ℕ) (L : ℝ) : C.badMass l L =
    ∑ x, ∑ y, ∑ z ∈ univ.filter (fun z : C.F => L * C.powK (l+l) x z < C.powK l y z),
      C.pi x * C.powK l x y * C.powK l y z := by
  simp only [badMass, Finset.sum_filter]

theorem badMassRev_eq_sum_filter (l : ℕ) (L : ℝ) : C.badMassRev l L =
    ∑ x, ∑ y, ∑ z ∈ univ.filter (fun z : C.F => L * C.powK (l+l) z x < C.powK l y x),
      C.pi x * C.powK l x y * C.powK l y z := by
  simp only [badMassRev, Finset.sum_filter]

end FlagWalk.Complex
