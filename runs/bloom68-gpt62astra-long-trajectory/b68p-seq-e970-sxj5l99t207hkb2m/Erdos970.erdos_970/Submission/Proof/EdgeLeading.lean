import Submission.Proof.EdgeSchedule
import Submission.Proof.EdgeDescent
import Submission.Proof.EdgeTransfer

/-! # Positive density on the interior side of the critical square

The comparison is uniform in the starting point and, more generally, on a
coprime row with unrounded length. The constant from the even semiprimes is
positive for each fixed `s > 2`; it does not remain positive at `s = 2`.
-/

namespace Erdos970.Research.Brun.Edge
open Finset Real Filter
noncomputable section

/-- At all sufficiently large `T`, before choosing the row. -/
theorem leading_row {s : ℝ} (hs : 2 < s) : ∀ᶠ T : ℝ in atTop,
    ∀ {d : ℕ}, 0 < d → (∀ q ∈ Nat.primesLE ⌊T^(1/s)⌋₊, d.Coprime q) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T →
    log (s/2)/4 * primaryUnit T ≤ ((liv (Nat.primesLE ⌊T^(1/s)⌋₊) d a m).card : ℝ) := by
  have hc := log_pos (by linarith only [hs] : 1 < s/2)
  have hδ : 0 < log (s/2)/4 := by positivity
  filter_upwards [eventually_exists_envelope hs hδ, Boundary.even_root_eventually hs,
    eventually_ge_atTop (2 : ℝ)] with T hsched hmass hT
  obtain ⟨V,h,A,B,cert,hsV,hh,hw,herr⟩ := hsched
  intro d hd hcop a m hm
  have he := envelope_comparison cert _ hT le_rfl hs.le hsV (prefixAt_inclusive _) hd hcop a m hm
    (σ := 1) (Or.inl rfl)
  rw [neg_one_mul, Model.gap, neg_sub] at he
  have hr := hmass hh hw
  rw [← Model.sifted_eq_targets] at hr
  change log (s/2)/2 * primaryUnit T ≤ _ at hr
  linarith only [he, herr, hr]

/-- A full prefix at integer roots. The constant depends on `s`, not on
any initial phases, the length, or the number of prime labels. -/
theorem prefix_lower (s : ℝ) (hs : 2 < s) : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ m : ℕ in atTop, ∀ a : ℤ, c * primaryUnit (m : ℝ) ≤
      ((liv (Nat.primesLE ⌊(m : ℝ)^(1/s)⌋₊) 1 a m).card : ℝ) := by
  refine ⟨log (s/2)/4, div_pos (log_pos (by linarith)) (by norm_num), ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (leading_row hs)] with m hm
  intro a
  exact hm (d := 1) (by decide) (by simp) a m (by simp)

/-- For each positive exponent loss, a genuine uniform bound on Jacobsthal's
function. No asserted bound on the constants as the loss tends to zero. -/
theorem uniform_two_plus (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
    (uniformLength k : ℝ) ≤ C * (k : ℝ)^(2+ε) :=
  jacobsthal_rpow_of_prefix_lower prefix_lower ε hε

theorem uniform_two_plus_inv (j : ℕ) (hj : 0 < j) : ∃ C : ℕ, ∀ k : ℕ, 0 < k →
    (uniformLength k)^j ≤ C * k^(2*j+1) :=
  jacobsthal_pow_of_prefix_lower prefix_lower j hj

end
end Erdos970.Research.Brun.Edge
