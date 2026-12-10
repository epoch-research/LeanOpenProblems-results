import Submission.DiagPrec4
import Submission.RollWorld9

/-! # Actual diagonal bound for a realized rolling schedule -/
namespace Erdos66.Roll
open Filter Finset

variable {C : ℕ} {pmin : ℕ→ℕ}

theorem World9.diagonal4 (w : World9 C pmin) (eps : ℕ→ℝ) (h : w.sat (Diag4.precisionTest eps)) :
    ∀ᶠ v in atTop, ∀ n r s : ℕ, r ≤ v → (#(w.M.pairs n r s (w.M.diag r s)):ℝ) ≤
      eps (w.G.width v) * Real.log (w.M.N v) := by
  refine Diag4.grid_eventual_diag_prec w.G w.layout.left_eq w.layout.k_eq w.layout.b_eq ?_
    (fun c _i hi ↦ (w.fact c).nz hi) eps h
  intro c
  let _ : NeZero (w.M.p c) := ⟨(w.M.prime_p c).ne_zero⟩
  have : 2 < w.M.p c := by have := (w.fact c).p_four; have := (w.M.prime_p c).two_le; omega
  intro h₂
  exact Nat.not_dvd_of_pos_of_lt (by decide) this ((ZMod.natCast_eq_zero_iff 2 _).mp h₂)

/-- Supply theorem in the global existential-assembly interface. -/
theorem World9.enforce_diagonal4 (eps : ℕ→ℝ) (h : ∀ᶠ d in atTop, 0 < eps d) :
    Enforceable (World9.sat (C:=C) (pmin:=pmin)) (fun w ↦
      ∀ᶠ v in atTop, ∀ n r s : ℕ, r ≤ v → (#(w.M.pairs n r s (w.M.diag r s)):ℝ) ≤
        eps (w.G.width v) * Real.log (w.M.N v)) :=
  ⟨_, Diag4.precisionTest_admissible h, fun w hw ↦ w.diagonal4 eps hw⟩

end Erdos66.Roll
