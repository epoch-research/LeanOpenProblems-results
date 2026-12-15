import FormalConjecturesUtil
import Submission.ZoneFlags
import Submission.ZoneVC

/-! # A combinatorial zone bound for Boolean sign families

For `n = d+1` we descend on the size of the inner cube of a flag. At each step
we solve the deletion recurrence in `t = #S - d` with comparison function
`(t+1)^(d+ε)`. This shift gives a uniform gap already for `t ≥ 1`.
-/

open Finset

namespace Erdos1083.Zone

universe u

private theorem gap_pow (d : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (d + x) * x ^ d ≤ x * (x + 1) ^ d := by
  have hx0 : 0 ≤ x := by linarith
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ x + 1 by positivity)
    have h' : 0 ≤ (d : ℝ) * x ^ d := by positivity
    linarith only [h, h']

private theorem gap_rpow {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    x * x ^ ε + (min ε 1 / 2) * (x + 1) ^ ε ≤ x * (x + 1) ^ ε := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by positivity
  let r := x / (x + 1)
  have hr : 1 / 2 ≤ r := (le_div_iff₀ hx1).mpr (by linarith)
  have hr0 : 0 < r := by linarith
  have hr1 : r ≤ 1 := (div_le_iff₀ hx1).mpr (by linarith)
  have hd : 0 ≤ min ε 1 := by positivity
  have hb : r ^ ε ≤ 1 + min ε 1 * (r - 1) := by
    refine (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (min_le_left ε 1)).trans ?_
    simpa only [show 1 + (r - 1) = r by ring] using
      rpow_one_add_le_one_add_mul_self (s := r - 1) (by linarith) hd (min_le_right ε 1)
  have hxr : x * (r - 1) = -r := by
    dsimp [r]
    field_simp
    ring
  have h : x * r ^ ε + min ε 1 / 2 ≤ x := by
    calc
      _ ≤ x * (1 + min ε 1 * (r - 1)) + min ε 1 / 2 := by gcongr
      _ = x + min ε 1 * (x * (r - 1)) + min ε 1 / 2 := by ring
      _ ≤ x := by rw [hxr]; linarith only [mul_le_mul_of_nonneg_left hr hd]
  have he : r ^ ε * (x + 1) ^ ε = x ^ ε := by
    rw [← Real.mul_rpow hr0.le hx1.le, div_mul_cancel₀ x hx1.ne']
  calc
    _ = (x * r ^ ε + min ε 1 / 2) * (x + 1) ^ ε := by rw [add_mul, mul_assoc, he]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

/-- The surplus from the positive extra exponent pays for the collision term. -/
private theorem gap (d : ℕ) {ε x : ℝ} (hε : 0 < ε) (hx : 1 ≤ x) :
    (d + x) * x ^ ((d : ℝ) + ε) + (min ε 1 / 2) * (x + 1) ^ ((d : ℝ) + ε) ≤
      x * (x + 1) ^ ((d : ℝ) + ε) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_add (by positivity : 0 < x + 1),
    Real.rpow_natCast, Real.rpow_natCast]
  have h₁ := mul_le_mul_of_nonneg_right (gap_pow d hx) (show 0 ≤ x ^ ε by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (gap_rpow hε hx) (show 0 ≤ (x + 1) ^ d by positivity)
  linarith only [h₁, h₂]

private theorem step_constant (d a : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ (2 : ℝ) ^ d * (2 ^ d * 2 ^ d) ≤ B ∧
      ∀ x : ℝ, 1 ≤ x →
        (d + x) * (B * x ^ ((d : ℝ) + ε)) + (a + 1 : ℝ) * (A * (x + 1) ^ ((d : ℝ) + ε)) ≤
          x * (B * (x + 1) ^ ((d : ℝ) + ε)) := by
  let B := max ((2 : ℝ) ^ d * (2 ^ d * 2 ^ d)) ((a + 1 : ℝ) * A / (min ε 1 / 2))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, le_max_left _ _, fun x hx => ?_⟩
  have hb : (a + 1 : ℝ) * A ≤ B * (min ε 1 / 2) :=
    (div_le_iff₀ (by positivity : 0 < min ε 1 / 2)).mp (le_max_right _ _)
  have hx0 : 0 < x := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (gap d hε hx) hB.le
  have h₂ := mul_le_mul_of_nonneg_right hb (show 0 ≤ (x + 1) ^ ((d : ℝ) + ε) by positivity)
  linarith only [h₁, h₂]

/-- Induction on the number of coordinates for the short flags. -/
private theorem short_bound {I : Type*} [DecidableEq I] [Fintype I]
    {d a : ℕ} {A B p : ℝ} (P Z : Finset (I → Bool))
    (hinit : (2 : ℝ) ^ d * (2 ^ d * 2 ^ d) ≤ B)
    (hstep : ∀ x : ℝ, 1 ≤ x → (d + x) * (B * x ^ p) + (a + 1 : ℝ) * (A * (x + 1) ^ p) ≤
      x * (B * (x + 1) ^ p))
    (hF : ∀ (t : ℕ) (S : Finset I), #S = d + t →
      (#(flags P Z S (a + 1) (d + 1)) : ℝ) ≤ A * (t + 1 : ℝ) ^ p)
    (t : ℕ) (S : Finset I) (hS : #S = d + t) :
    (#(flags P Z S a d) : ℝ) ≤ B * (t + 1 : ℝ) ^ p := by
  induction t generalizing S with
  | zero =>
    have h := (Nat.cast_le (α := ℝ)).mpr (card_flags_le P Z S a d)
    push_cast at h
    simpa [hS] using h.trans (by simpa [hS] using hinit :
      (2 : ℝ) ^ #S * (2 ^ #S * 2 ^ #S) ≤ B)
  | succ t ih =>
    have hr := card_flags_recurrence P Z S a d
    rw [show #S - d = t + 1 by omega] at hr
    have hr' := (Nat.cast_le (α := ℝ)).mpr hr
    push_cast at hr'
    have hs : (∑ i ∈ S, (#(flags P Z (S.erase i) a d) : ℝ)) ≤
        ((d : ℝ) + (t + 1 : ℝ)) * (B * (t + 1 : ℝ) ^ p) := by
      have h := sum_le_card_nsmul S (fun i => (#(flags P Z (S.erase i) a d) : ℝ))
        (B * (t + 1 : ℝ) ^ p) fun i hi => ih (S.erase i) (by rw [card_erase_of_mem hi]; omega)
      simpa only [nsmul_eq_mul, hS, Nat.cast_add, Nat.cast_succ] using h
    have hf := hF (t + 1) S hS
    push_cast at hf ⊢
    refine le_of_mul_le_mul_left (hr'.trans ?_) (by positivity)
    exact (add_le_add hs (mul_le_mul_of_nonneg_left hf (by positivity))).trans
      (hstep ((t : ℝ) + 1) (by simp))

private theorem shift_base (C : ℝ) (d t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    C * ((d : ℝ) + t + 1) ^ d ≤
      (|C| + 1) * (d + 1 : ℝ) ^ d * (t + 1 : ℝ) ^ ((d : ℝ) + ε) := by
  have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hdt : (d : ℝ) + t + 1 ≤ (d + 1 : ℝ) * (t + 1 : ℝ) := by
    linarith [show (0 : ℝ) ≤ d * (t : ℝ) by positivity]
  calc
    _ ≤ (|C| + 1) * ((d + 1 : ℝ) * (t + 1 : ℝ)) ^ d := by gcongr
    _ = (|C| + 1) * (d + 1 : ℝ) ^ d * (t + 1 : ℝ) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)

/-- Descend on the size of the inner cube. All constants are chosen before the
coordinate type or either of the two families is given. -/
private theorem bound_flags (d : ℕ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) {a : ℕ}
    (ha : a ≤ d + 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {I : Type u} [DecidableEq I] [Fintype I] (P Z : Finset (I → Bool)),
      TwoExtensions (d + 1) P Z → Base (d + 1) C Z →
      ∀ (t : ℕ) (S : Finset I), #S = d + t →
        (#(flags P Z S a (d + 1)) : ℝ) ≤ A * (t + 1 : ℝ) ^ ((d : ℝ) + ε) := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨(|C| + 1) * (d + 1 : ℝ) ^ d, by positivity, ?_⟩
    intro I _ _ P Z _ hb t S hS
    have hf := (Nat.cast_le (α := ℝ)).mpr (card_flags_diag_le P Z S (d + 1))
    refine (hf.trans (hb S)).trans ?_
    rw [Nat.add_sub_cancel, hS, Nat.cast_add]
    exact shift_base C d t hε
  | of_succ a ha ih =>
    obtain ⟨A, -, ih⟩ := ih
    obtain ⟨B, hB, hinit, hstep⟩ := step_constant d a A hε
    refine ⟨2 * B, by positivity, ?_⟩
    intro I _ _ P Z he hb t S hS
    have hG := short_bound P Z hinit hstep (ih P Z he hb) t S hS
    have hf := (Nat.cast_le (α := ℝ)).mpr (card_flags_extend he (Nat.le_of_lt_succ ha) S)
    push_cast at hf
    rw [mul_assoc]
    exact hf.trans (mul_le_mul_of_nonneg_left hG (by norm_num))

/-- The combinatorial zone bound given the incidence estimate on `Z` itself.
The hypotheses need only control strict patterns in the traces of `Z`. In particular
one can apply this to `Z ⊆ P`, though even this inclusion is unnecessary. -/
theorem zone_bound_of_base {n : ℕ} (hn : 1 ≤ n) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {I : Type u} [DecidableEq I] [Fintype I] (P Z : Finset (I → Bool)),
      TwoExtensions n P Z → Base n C Z →
      ((∑ p ∈ Z, #(cubes P univ p n) : ℕ) : ℝ) ≤
        A * (Fintype.card I + 1 : ℝ) ^ ((n : ℝ) - 1 + ε) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨A, hA, h⟩ := bound_flags.{u} d C hε (Nat.zero_le _)
  refine ⟨A, hA, ?_⟩
  intro I _ _ P Z he hb
  rw [Nat.cast_succ, add_sub_cancel_right]
  by_cases hI : d ≤ Fintype.card I
  · have hF := h P Z he hb (Fintype.card I - d) univ (by rw [card_univ, Nat.add_sub_of_le hI])
    rw [card_flags_zero, proj_univ] at hF
    refine hF.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_
      (by positivity)) hA.le)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _
  · have hs : (univ : Finset I).powersetCard d.succ = ∅ :=
      powersetCard_eq_empty.mpr (by rw [card_univ]; omega)
    simp only [cubes, hs, filter_empty, card_empty, sum_const_zero, Nat.cast_zero]
    positivity

/-- **Combinatorial zone bound.** A local two-extension hypothesis in `P` at the
trace patterns of `Z`, and polynomial trace growth of `Z`, give a uniform bound
on the sum over `Z` of the number of incident ambient `n`-cubes. No geometric
assumptions, VC hypothesis or separate base estimate is needed. -/
theorem zone_bound {n : ℕ} (hn : 1 ≤ n) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {I : Type u} [DecidableEq I] [Fintype I] (P Z : Finset (I → Bool)),
      TwoExtensions n P Z → Growth n C Z →
      ((∑ p ∈ Z, #(cubes P univ p n) : ℕ) : ℝ) ≤
        A * (Fintype.card I + 1 : ℝ) ^ ((n : ℝ) - 1 + ε) := by
  obtain ⟨d, hd⟩ := growth_vc.{u} n C
  obtain ⟨A, hA, h⟩ := zone_bound_of_base.{u} hn (4 ^ d * C) hε
  refine ⟨A, hA, ?_⟩
  intro I _ _ P Z he hg
  exact h P Z he (hg.base (hd Z hg))

end Erdos1083.Zone
