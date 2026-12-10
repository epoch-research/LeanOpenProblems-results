import Submission.TransferSlab

/-! Elementary integer transfer from a finite-index lattice with a short-charge
gap.  No geometric approximation theorem or conjectural input is used. -/

open scoped BigOperators
open Matrix

namespace Erdos1Disproof

/-- A positive-rank finite-index lattice with a ternary charge gap produces a
positive independent integer row with strictly smaller normalized maximum. -/
theorem row_of_gap {d : ℕ} (hd : 0 < d)
    (P : AddSubgroup (Fin d → ℤ)) (hP : P.FiniteIndex) (hgap : HasChargeGap P) :
    ∃ n N : ℕ, 0 < n ∧ N ≠ 0 ∧ ∃ a : Fin n → ℤ,
      (∀ i, 0 < a i ∧ a i ≤ (N : ℤ)) ∧ IndependentRow a ∧
      (N : ℝ) < latticeDensity P * (2 : ℝ) ^ n := by
  classical
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨U, V, A, hUV, hVU, hA, hmem, hindex⟩ := positive_smith_data P hP
    obtain ⟨m, hm, hc⟩ := exists_transfer_slack (n + 1)
    let a := 2 * m
    let h := 2 * (m + 1)
    let vnum := 2 * m + 1
    let D : Fin (n + 1) → ℕ := fun i => (m + 1) * A i
    let theta : ℝ := (vnum : ℝ) / (h : ℝ)
    let rho : ℝ := (vnum : ℝ) / (a : ℝ)
    let r : ℝ := ((m + 1 : ℕ) : ℝ) / (a : ℝ)
    let u : Fin (n + 1) → ℤ := fun i => (vnum : ℤ) * ∑ j, U j i
    have ha : 0 < a := Nat.mul_pos (by decide) hm
    have hh : 0 < h := Nat.mul_pos (by decide) (Nat.succ_pos _)
    have hvnum : 0 < vnum := Nat.succ_pos _
    have hD : ∀ i, 0 < D i := fun i => Nat.mul_pos (Nat.succ_pos _) (hA i)
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    have hvR : (0 : ℝ) < vnum := by exact_mod_cast hvnum
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have htheta : 0 < theta := div_pos hvR hhR
    have htheta1 : theta < 1 := by
      apply (div_lt_iff₀ hhR).mpr
      dsimp [vnum, h]
      push_cast
      linarith
    have hrho : 1 < rho := by
      apply (lt_div_iff₀ haR).mpr
      dsimp [vnum, a]
      push_cast
      linarith
    have hr : 0 ≤ r := le_of_lt (div_pos (by positivity) haR)
    have hrhoeq : rho = 2 * r * theta := by
      dsimp [rho, r, theta, vnum, a, h]
      push_cast
      field_simp
    have hnormal : (transferRealMat U).transpose *ᵥ (fun _ => theta) =
        fun i => (u i : ℝ) / (h : ℝ) := by
      ext i
      change (∑ j, (U j i : ℝ) * ((vnum : ℝ) / (h : ℝ))) =
        (((vnum : ℤ) * ∑ j, U j i : ℤ) : ℝ) / (h : ℝ)
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_sum, ← Finset.sum_mul]
      ring
    have hslab : ∀ w : Fin (n + 1) → ℤ, w ≠ 0 →
        rho ≤ max ‖smithRealMatrix U D a *ᵥ transferRealVec w‖
          |(fun _ : Fin (n + 1) => theta) ⬝ᵥ
            (smithRealMatrix U D a *ᵥ transferRealVec w)| := by
      intro w hw
      have hv : U *ᵥ (fun i => (A i : ℤ) * w i) ≠ 0 :=
        smith_lattice_vector_ne_zero U V hVU A hA w hw
      have he : smithRealMatrix U D a *ᵥ transferRealVec w =
          r • transferRealVec (U *ᵥ (fun i => (A i : ℤ) * w i)) :=
        smithRealMatrix_scaled_mulVec U A (m + 1) a w
      rw [he, hrhoeq]
      exact scaled_charge_gap P hgap _ (hmem w) hv r theta hr htheta.le htheta1.le
    exact row_of_smith_slab U V hUV hVU D hD a h ha hh u theta rho
      htheta htheta1 hrho hnormal hslab (latticeDensity P)
      (transfer_slack_budget P hP A hindex m hm hc)

end Erdos1Disproof
