import Submission.FarCharges
import Submission.FarStartup
import Submission.FarDesignBase
import Submission.FarGraphCover
import Submission.SeamCriterion

/-! Quantities used on the oriented distant-stage pool. -/
noncomputable section
namespace Erdos66.Far.Global
open Geom Geom.Remote Assembly Finset Filter
open scoped unitInterval

variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ}

/-- Actual ordered pairs, with the older endpoint first. -/
def asc (A : Layout) (n : ℕ) : Finset Pair := by
  classical
  exact (Seam.raw A.live n).filter (fun z => A.stage z.1 + 2 ≤ A.stage z.2)

lemma mem_asc {A : Layout} {n : ℕ} {z : Pair} : z ∈ asc A n ↔
    z.1+z.2=n ∧ A.stage z.1 + 2 ≤ A.stage z.2 ∧ A.live z.1 ∧ A.live z.2 := by
  classical simp only [asc, Seam.raw, mem_filter, HasAntidiagonal.mem_antidiagonal]; tauto

theorem asc_edges {A : Layout} {n : ℕ} {z : Pair} (hz : z ∈ asc A n) :
    z ∈ A.edges (A.stage z.1) (A.stage z.2) n :=
  A.mem_edges.mpr ⟨(mem_asc.mp hz).1,rfl,rfl,(mem_asc.mp hz).2.2⟩

abbrev θ (W : Design E r charge) := W.S.keyProb 32 W.lay
def L (n : ℕ) : ℝ := Real.log ((n:ℝ)+1)
abbrev j (W : Design E r charge) (n : ℕ) := W.S.occ 32 n
abbrev k (W : Design E r charge) (n : ℕ) := W.S.k (j W n)
abbrev Z (W : Design E r charge) (n : ℕ) : ℝ := (j W n:ℝ)+W.S.A
noncomputable abbrev gain (W : Design E r charge) (n : ℕ) : ℝ := Real.exp (-(L n)/(16*((k W n:ℝ)+1)^192))
/-- A common (nonnegative) per-index envelope for the two kinds of mass. -/
def binCap (W : Design E r charge) (n : ℕ) : ℝ :=
  32 * (1+L n) * Real.exp (24*(Z W n)^2) * gain W n

lemma L_nonneg (n : ℕ) : 0 ≤ L n := Real.log_nonneg (by simp)
lemma binCap_nonneg (W : Design E r charge) (n : ℕ) : 0 ≤ binCap W n := by
  unfold binCap; positivity [L_nonneg n]

theorem small_le_binCap (W : Design E r charge) (n : ℕ) :
    2*(1+L n)*gain W n ≤ binCap W n := by
  unfold binCap
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 32) (by positivity [L_nonneg n])).trans
    (le_mul_of_one_le_right (by positivity [L_nonneg n]) (Real.one_le_exp (by positivity)))

end Erdos66.Far.Global
