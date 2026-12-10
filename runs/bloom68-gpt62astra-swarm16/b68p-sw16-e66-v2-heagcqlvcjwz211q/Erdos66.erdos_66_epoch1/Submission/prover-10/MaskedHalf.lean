import Submission.HalfRows
import Submission.MaskPeriodic

/-!
# Weighted half-rows for the stream masks

The full-period hypotheses test the signed-complement extensions `PeriodRows.normMask`
and `PeriodRows.markedMask`. They agree with the physical acceptance tests *on the row*;
no cell or acceptance condition is imposed outside that interval. All stage indices here
are physical indices (there is no shift). The marked endpoint error is multiplied by the
same small period mean as the marked main term, even after exponential reweighting.
-/

namespace Erdos66.Stream.MaskedHalf

open Finset HalfRows

variable (C : Configuration)

/-- A common period of the two physical masks. -/
def P (ij : ℕ × ℕ) : ℕ := place C.B (max (C.hi ij.1) (C.hi ij.2))

theorem P_pos (hB : ∀ r, 0 < C.B r) (ij : ℕ × ℕ) : 0 < P C ij :=
  PeriodRows.place_pos hB _

/-- The correction factor for one physical epoch, in the calibration convention. -/
abbrev D (prime : ℕ → ℕ) (i : ℕ) : ℝ := (StreamCal.boost C prime i : ℝ)

theorem gain_eq_boost (prime : ℕ → ℕ) (i : ℕ) : PeriodRows.gain C prime i = D C prime i := by
  simp only [PeriodRows.gain, D, StreamCal.boost, Nat.cast_prod]

/-- Some common active digit flags this ordered pair of summands. -/
def mark (bad : ℕ → ℕ × ℕ → Prop) (ij z : ℕ × ℕ) : Prop :=
  ∃ r ∈ PeriodRows.shared C ij.1 ij.2, bad r (atDigit C.B z.1 r, atDigit C.B z.2 r)

/-- Normalized mass of one complete period, starting at zero. -/
noncomputable def fullMean (prime : ℕ → ℕ) (n : ℕ) (ij : ℕ × ℕ) : ℝ :=
  (∑ a ∈ range (P C ij), PeriodRows.normMask C prime ij.1 ij.2 n a) / P C ij

/-- The part of the normalized period mass flagged by a common active digit. -/
noncomputable def markedMean (prime : ℕ → ℕ) (bad : ℕ → ℕ × ℕ → Prop) (n : ℕ) (ij : ℕ × ℕ) : ℝ :=
  (∑ a ∈ range (P C ij), PeriodRows.markedMask C prime bad ij.1 ij.2 n a) / P C ij

/-- `HalfRows.pair_mean_compare`'s relative calibration, with the actual boosts. -/
def RowCal (T : Finset (ℕ × ℕ)) (n : ℕ) (prime : ℕ → ℕ) (p : Key → ℝ) (η : ℝ) : Prop :=
  ∀ ij ∈ nonemptyRows C T n, ∀ a ∈ row C ij.1 ij.2 n,
    |p (C.key ij.1 a) * p (C.key ij.2 (n-a)) / Real.log n -
        kernel n a * (D C prime ij.1 * D C prime ij.2)| ≤
      η * (kernel n a * (D C prime ij.1 * D C prime ij.2))

/-- The one-sided calibration sufficient for the marked estimate. -/
def RowUpper (T : Finset (ℕ × ℕ)) (n : ℕ) (prime : ℕ → ℕ) (p : Key → ℝ) (c : ℝ) : Prop :=
  ∀ ij ∈ nonemptyRows C T n, ∀ a ∈ row C ij.1 ij.2 n,
    p (C.key ij.1 a) * p (C.key ij.2 (n-a)) / Real.log n ≤
      c * (kernel n a * (D C prime ij.1 * D C prime ij.2))

theorem RowCal.upper {C : Configuration} {T : Finset (ℕ × ℕ)} {n : ℕ} {prime : ℕ → ℕ}
    {p : Key → ℝ} {η : ℝ} (h : RowCal C T n prime p η) : RowUpper C T n prime p (1 + η) := by
  intro ij hij a ha
  rw [add_mul, one_mul]
  linarith only [(abs_le.mp (h ij hij a ha)).2]

open Classical in
/-- Value of the periodized full mask on its physical half-row. -/
theorem normMask_on_row (prime : ℕ → ℕ) {n a : ℕ} {ij : ℕ × ℕ}
    (ha : a ∈ row C ij.1 ij.2 n) :
    PeriodRows.normMask C prime ij.1 ij.2 n a =
      if C.accept ij.1 a ∧ C.accept ij.2 (n-a) then D C prime ij.1 * D C prime ij.2 else 0 := by
  obtain ⟨hhalf, hleft, hright⟩ := (mem_row C).mp ha
  rw [PeriodRows.normMask_eq C prime _ _ n a (by omega) hleft hright,
    gain_eq_boost, gain_eq_boost]

open Classical in
/-- Value of the periodized marked mask on its physical half-row. -/
theorem markedMask_on_row (prime : ℕ → ℕ) (bad : ℕ → ℕ × ℕ → Prop) {n a : ℕ} {ij : ℕ × ℕ}
    (ha : a ∈ row C ij.1 ij.2 n) :
    PeriodRows.markedMask C prime bad ij.1 ij.2 n a =
      if C.accept ij.1 a ∧ C.accept ij.2 (n-a) ∧ mark C bad ij (a,n-a)
      then D C prime ij.1 * D C prime ij.2 else 0 := by
  have hhalf := ((mem_row C).mp ha).1
  rw [PeriodRows.markedMask_eq C prime bad _ _ n a (by omega), normMask_on_row C prime ha]
  by_cases hleft : C.accept ij.1 a <;> by_cases hright : C.accept ij.2 (n-a) <;>
    simp [mark, hleft, hright]

/-- Full actual half-pair mass from a bound on each nonempty row's normalized period. -/
theorem pair_mean_compare (T : Finset (ℕ × ℕ)) (n : ℕ) (prime : ℕ → ℕ) (p : Key → ℝ)
    (hB : ∀ r, 0 < C.B r) {ε η : ℝ} (hη : 0 ≤ η)
    (hmean : ∀ ij ∈ nonemptyRows C T n, |fullMean C prime n ij - 1| ≤ ε)
    (hCal : RowCal C T n prime p η) :
    |(∑ ij ∈ T, pairMass C p n ij) / Real.log n - baseline C T n| ≤
      (ε + η * (1+ε)) * baseline C T n + (1+η) * (1+ε) * edgeCost C T n (P C) :=
  HalfRows.pair_mean_compare C T n (P C) p (D C prime)
    (fun ij ↦ PeriodRows.normMask C prime ij.1 ij.2 n) hη (fun ij _ ↦ P_pos C hB ij)
    (fun ij _ ↦ PeriodRows.normMask_periodic C hB prime ij.1 ij.2 n)
    (fun ij _ ↦ PeriodRows.normMask_nonneg C prime ij.1 ij.2 n) hmean
    (fun _ _ _ ha ↦ normMask_on_row C prime ha) hCal

/-- One-sided estimate from the period mean of the marked mask alone. -/
theorem marked_mean_upper (T : Finset (ℕ × ℕ)) (n : ℕ) (prime : ℕ → ℕ) (p : Key → ℝ)
    (bad : ℕ → ℕ × ℕ → Prop) (hB : ∀ r, 0 < C.B r) {δ c : ℝ} (hc : 0 ≤ c)
    (hmean : ∀ ij ∈ nonemptyRows C T n, markedMean C prime bad n ij ≤ δ)
    (hCal : RowUpper C T n prime p c) :
    (∑ ij ∈ T, subMass C p (mark C bad) n ij) / Real.log n ≤
      c * δ * (baseline C T n + edgeCost C T n (P C)) :=
  HalfRows.marked_mean_upper C T n (P C) p (D C prime)
    (fun ij ↦ PeriodRows.markedMask C prime bad ij.1 ij.2 n) (mark C bad) hc
    (fun ij _ ↦ P_pos C hB ij)
    (fun ij _ ↦ PeriodRows.markedMask_periodic C hB prime bad ij.1 ij.2 n)
    (fun ij _ ↦ PeriodRows.markedMask_nonneg C prime bad ij.1 ij.2 n) hmean
    (fun _ _ _ ha ↦ markedMask_on_row C prime bad ha) hCal

/-- A uniform budget *after* exponential reweighting multiplies both baseline and edge
cost; there is no unscaled endpoint error. No lower bound on the logarithm is needed. -/
theorem marked_mean_exp_upper (T : Finset (ℕ × ℕ)) (n : ℕ) (prime : ℕ → ℕ) (p : Key → ℝ)
    (bad : ℕ → ℕ × ℕ → Prop) (hB : ∀ r, 0 < C.B r) {W δ c : ℝ} (hc : 0 ≤ c)
    (hmean : ∀ ij ∈ nonemptyRows C T n, Real.exp W * markedMean C prime bad n ij ≤ δ)
    (hCal : RowUpper C T n prime p c) :
    Real.exp W * ((∑ ij ∈ T, subMass C p (mark C bad) n ij) / Real.log n) ≤
      c * δ * (baseline C T n + edgeCost C T n (P C)) := by
  have hE := Real.exp_pos W
  have hm (ij) (hij : ij ∈ nonemptyRows C T n) : markedMean C prime bad n ij ≤ δ / Real.exp W :=
    (le_div_iff₀ hE).mpr (by simpa only [mul_comm (markedMean C prime bad n ij)] using hmean ij hij)
  have h := marked_mean_upper C T n prime p bad hB hc hm hCal
  exact (mul_le_mul_of_nonneg_left h hE.le).trans_eq (by field_simp)

/-- Simultaneous full and marked comparison with one common relative calibration.
`η` is the error in the *pair* weights; for single-factor errors `e` use `η = 3*e`. -/
theorem means_compare (T : Finset (ℕ × ℕ)) (n : ℕ) (prime : ℕ → ℕ) (p : Key → ℝ)
    (bad : ℕ → ℕ × ℕ → Prop) (hB : ∀ r, 0 < C.B r) {ε η W δ : ℝ} (hη : 0 ≤ η)
    (hmean : ∀ ij ∈ nonemptyRows C T n,
      |fullMean C prime n ij - 1| ≤ ε ∧ Real.exp W * markedMean C prime bad n ij ≤ δ)
    (hCal : RowCal C T n prime p η) :
    |(∑ ij ∈ T, pairMass C p n ij) / Real.log n - baseline C T n| ≤
        (ε + η * (1+ε)) * baseline C T n + (1+η) * (1+ε) * edgeCost C T n (P C) ∧
    Real.exp W * ((∑ ij ∈ T, subMass C p (mark C bad) n ij) / Real.log n) ≤
        (1+η) * δ * (baseline C T n + edgeCost C T n (P C)) :=
  ⟨pair_mean_compare C T n prime p hB hη (fun ij hij ↦ (hmean ij hij).1) hCal,
   marked_mean_exp_upper C T n prime p bad hB (by linarith) (fun ij hij ↦ (hmean ij hij).2) hCal.upper⟩

/-- Specialization of the marked conclusion to pair error `3*e`, written with the
exponential factor in the numerator, as in a reweighted mean budget. -/
theorem marked_mean_exp_three (T : Finset (ℕ × ℕ)) (n : ℕ) (prime : ℕ → ℕ) (p : Key → ℝ)
    (bad : ℕ → ℕ × ℕ → Prop) (hB : ∀ r, 0 < C.B r) {e W δ : ℝ} (he : 0 ≤ e)
    (hmean : ∀ ij ∈ nonemptyRows C T n,
      Real.exp W * (∑ a ∈ range (P C ij), PeriodRows.markedMask C prime bad ij.1 ij.2 n a) /
        (P C ij : ℝ) ≤ δ)
    (hCal : RowCal C T n prime p (3*e)) :
    Real.exp W * (∑ ij ∈ T, subMass C p (mark C bad) n ij) / Real.log n ≤
      (1+3*e) * δ * (baseline C T n + edgeCost C T n (P C)) := by
  rw [mul_div_assoc]
  exact marked_mean_exp_upper C T n prime p bad hB (by linarith : 0 ≤ 1+3*e)
    (fun ij hij ↦ by simpa only [markedMean, mul_div_assoc] using hmean ij hij) hCal.upper

end Erdos66.Stream.MaskedHalf
