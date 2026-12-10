import FormalConjecturesUtil
import Submission.IdentityCase

/-!
# The harmonic sum over integers coprime to a fixed positive integer

Every block of length `a` contains exactly `Nat.totient a` integers coprime to `a`.
Comparing their reciprocals with the endpoints of the block gives harmonic-number
bounds, and hence the exact logarithmic asymptotic with coefficient `φ(a) / a`.
-/

open Filter
open scoped Topology

namespace Erdos975

private noncomputable def coprimeHarmonicSum (a N : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 N, if Nat.Coprime a d then (1 : ℝ) / (d : ℝ) else 0

private noncomputable def coprimeHarmonicBlock (a k : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ico (a * k + 1) (a * k + 1 + a),
    if Nat.Coprime a d then (1 : ℝ) / (d : ℝ) else 0

private lemma coprimeHarmonicSum_zero (a : ℕ) : coprimeHarmonicSum a 0 = 0 := by
  simp [coprimeHarmonicSum]

private lemma coprimeHarmonicSum_mono (a : ℕ) : Monotone (coprimeHarmonicSum a) := by
  intro m n hmn
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl hmn)
  intro d _ _
  split_ifs <;> positivity

private lemma coprimeHarmonicSum_block_succ (a k : ℕ) :
    coprimeHarmonicSum a (a * (k + 1)) =
      coprimeHarmonicSum a (a * k) + coprimeHarmonicBlock a k := by
  unfold coprimeHarmonicSum coprimeHarmonicBlock
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc]
  have he : a * k + 1 + a = a * (k + 1) + 1 := by ring
  rw [he]
  exact (Finset.sum_Ico_consecutive _ (by omega) (by nlinarith)).symm

private lemma coprimeHarmonicBlock_const (a k : ℕ) (c : ℝ) :
    (∑ d ∈ Finset.Ico (a * k + 1) (a * k + 1 + a),
      if Nat.Coprime a d then c else 0) = (Nat.totient a : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, Nat.filter_coprime_Ico_eq_totient,
    nsmul_eq_mul]

private lemma coprimeHarmonicBlock_lower (a : ℕ) (k : ℕ) :
    ((Nat.totient a : ℝ) / (a : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) ≤
      coprimeHarmonicBlock a k := by
  calc
    _ = (Nat.totient a : ℝ) * (1 / ((a * (k + 1) : ℕ) : ℝ)) := by
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ = ∑ d ∈ Finset.Ico (a * k + 1) (a * k + 1 + a),
        if Nat.Coprime a d then (1 : ℝ) / ((a * (k + 1) : ℕ) : ℝ) else 0 :=
      (coprimeHarmonicBlock_const a k _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Finset.mem_Ico.mp hd
      split_ifs
      · apply one_div_le_one_div_of_le
        · exact_mod_cast (show 0 < d by omega)
        · exact_mod_cast (show d ≤ a * (k + 1) by nlinarith)
      · exact le_rfl

private lemma coprimeHarmonicBlock_upper (a : ℕ) (ha : 0 < a) (k : ℕ)
    (hk : 0 < k) :
    coprimeHarmonicBlock a k ≤
      ((Nat.totient a : ℝ) / (a : ℝ)) * (1 / (k : ℝ)) := by
  calc
    _ ≤ ∑ d ∈ Finset.Ico (a * k + 1) (a * k + 1 + a),
        if Nat.Coprime a d then (1 : ℝ) / ((a * k : ℕ) : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Finset.mem_Ico.mp hd
      split_ifs
      · apply one_div_le_one_div_of_le
        · exact_mod_cast Nat.mul_pos ha hk
        · exact_mod_cast (show a * k ≤ d by omega)
      · exact le_rfl
    _ = (Nat.totient a : ℝ) * (1 / ((a * k : ℕ) : ℝ)) :=
      coprimeHarmonicBlock_const a k _
    _ = _ := by
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring

private lemma coprimeHarmonicBlock_zero_le (a : ℕ) :
    coprimeHarmonicBlock a 0 ≤ (Nat.totient a : ℝ) := by
  calc
    _ ≤ ∑ d ∈ Finset.Ico (a * 0 + 1) (a * 0 + 1 + a),
        if Nat.Coprime a d then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := Finset.mem_Ico.mp hd
      split_ifs
      · simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
          (show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast (show 1 ≤ d by simpa using hd'.1))
      · exact le_rfl
    _ = _ := by simpa using coprimeHarmonicBlock_const a 0 1

private lemma coprimeHarmonicSum_mul_lower (a : ℕ) (k : ℕ) :
    ((Nat.totient a : ℝ) / (a : ℝ)) * (harmonic k : ℝ) ≤
      coprimeHarmonicSum a (a * k) := by
  induction k with
  | zero => simp [coprimeHarmonicSum_zero]
  | succ k ih =>
    rw [coprimeHarmonicSum_block_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, mul_add]
    exact add_le_add ih (by simpa only [one_div] using coprimeHarmonicBlock_lower a k)

private lemma coprimeHarmonicSum_mul_upper (a : ℕ) (ha : 0 < a) (k : ℕ) :
    coprimeHarmonicSum a (a * (k + 1)) ≤
      (Nat.totient a : ℝ) + ((Nat.totient a : ℝ) / (a : ℝ)) * (harmonic k : ℝ) := by
  induction k with
  | zero =>
    rw [coprimeHarmonicSum_block_succ]
    simpa [coprimeHarmonicSum_zero] using coprimeHarmonicBlock_zero_le a
  | succ k ih =>
    rw [coprimeHarmonicSum_block_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, mul_add ((Nat.totient a : ℝ) / (a : ℝ)), ← add_assoc]
    exact add_le_add ih
      (by simpa only [one_div] using coprimeHarmonicBlock_upper a ha (k + 1) (by omega))

private lemma coprimeHarmonicSum_bounds (a : ℕ) (ha : 0 < a) (N : ℕ) :
    ((Nat.totient a : ℝ) / (a : ℝ)) * (harmonic (N / a) : ℝ) ≤
        coprimeHarmonicSum a N ∧
      coprimeHarmonicSum a N ≤
        (Nat.totient a : ℝ) + ((Nat.totient a : ℝ) / (a : ℝ)) * (harmonic N : ℝ) := by
  constructor
  · exact (coprimeHarmonicSum_mul_lower a (N / a)).trans
      (coprimeHarmonicSum_mono a (Nat.mul_div_le N a))
  · exact (coprimeHarmonicSum_mono a (show N ≤ a * (N + 1) by nlinarith)).trans
      (coprimeHarmonicSum_mul_upper a ha N)

/-- Dividing a harmonic number's natural index by a fixed positive integer
leaves its leading logarithmic coefficient unchanged. -/
lemma tendsto_harmonic_nat_div_div_log (a : ℕ) (ha : 0 < a) :
    Tendsto (fun N : ℕ ↦ (harmonic (N / a) : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 1) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hscale : Tendsto (fun N : ℕ ↦ (N : ℝ) / (a : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const haR
  have harg : Tendsto (fun N : ℕ ↦ N / a) atTop atTop := by
    simpa only [Function.comp_def, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_atTop (α := ℝ)).comp hscale
  have hratio : Tendsto (fun N : ℕ ↦ ((N / a : ℕ) : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (a : ℝ))) := by
    have h := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hscale).div_const (a : ℝ)
    simpa only [Function.comp_def, Nat.floor_div_eq_div, div_div,
      div_mul_cancel₀ _ haR.ne'] using h
  have hlogratio := hratio.log (one_div_ne_zero haR.ne')
  have herror := (Real.tendsto_harmonic_sub_log.comp harg).add hlogratio
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto
      (fun N : ℕ ↦ (((harmonic (N / a) : ℝ) - Real.log ((N / a : ℕ) : ℝ) +
        Real.log (((N / a : ℕ) : ℝ) / (N : ℝ))) / Real.log (N : ℝ)) + 1)
      atTop (𝓝 1) := by
    simpa using (herror.div_atTop hlog).add_const 1
  apply hlim.congr'
  filter_upwards [harg.eventually (eventually_ge_atTop (1 : ℕ)),
    eventually_ge_atTop (2 : ℕ)] with N hq hN
  have hq0 : ((N / a : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show N / a ≠ 0 by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := (lt_trans zero_lt_one hN1).ne'
  have hl0 : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
  rw [Real.log_div hq0 hN0, sub_add_sub_cancel, sub_div, div_self hl0, sub_add_cancel]

/-- The reciprocal sum over the integers coprime to a positive `a` has exact
leading logarithmic coefficient `Nat.totient a / a`. -/
theorem tendsto_coprime_harmonic_div_log (a : ℕ) (ha : 0 < a) :
    Tendsto
      (fun N : ℕ ↦
        (∑ d ∈ Finset.Icc 1 N, if Nat.Coprime a d then (1 : ℝ) / (d : ℝ) else 0) /
          Real.log (N : ℝ))
      atTop (𝓝 ((Nat.totient a : ℝ) / (a : ℝ))) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun N : ℕ ↦ (Nat.totient a : ℝ) / Real.log (N : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have hlower : Tendsto
      (fun N : ℕ ↦ (((Nat.totient a : ℝ) / (a : ℝ)) * (harmonic (N / a) : ℝ)) /
        Real.log (N : ℝ)) atTop (𝓝 ((Nat.totient a : ℝ) / (a : ℝ))) := by
    simpa only [mul_div_assoc, mul_one] using
      (tendsto_harmonic_nat_div_div_log a ha).const_mul ((Nat.totient a : ℝ) / (a : ℝ))
  have hupper : Tendsto
      (fun N : ℕ ↦ ((Nat.totient a : ℝ) +
        ((Nat.totient a : ℝ) / (a : ℝ)) * (harmonic N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 ((Nat.totient a : ℝ) / (a : ℝ))) := by
    simpa only [add_div, mul_div_assoc, mul_one, zero_add] using
      hconst.add (tendsto_harmonic_div_log.const_mul ((Nat.totient a : ℝ) / (a : ℝ)))
  have hbounds : ∀ᶠ N : ℕ in atTop,
      (((Nat.totient a : ℝ) / (a : ℝ)) * (harmonic (N / a) : ℝ)) / Real.log (N : ℝ) ≤
          coprimeHarmonicSum a N / Real.log (N : ℝ) ∧
        coprimeHarmonicSum a N / Real.log (N : ℝ) ≤
          ((Nat.totient a : ℝ) + ((Nat.totient a : ℝ) / (a : ℝ)) * (harmonic N : ℝ)) /
            Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hlogN : 0 ≤ Real.log (N : ℝ) :=
      (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).le
    exact ⟨div_le_div_of_nonneg_right (coprimeHarmonicSum_bounds a ha N).1 hlogN,
      div_le_div_of_nonneg_right (coprimeHarmonicSum_bounds a ha N).2 hlogN⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

/-- In particular, the coprime harmonic sum has a positive logarithmic constant. -/
theorem exists_pos_coprime_harmonic_div_log (a : ℕ) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ Tendsto
      (fun N : ℕ ↦
        (∑ d ∈ Finset.Icc 1 N, if Nat.Coprime a d then (1 : ℝ) / (d : ℝ) else 0) /
          Real.log (N : ℝ)) atTop (𝓝 A) := by
  refine ⟨(Nat.totient a : ℝ) / (a : ℝ), ?_, tendsto_coprime_harmonic_div_log a ha⟩
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr ha) (by exact_mod_cast ha)

end Erdos975
