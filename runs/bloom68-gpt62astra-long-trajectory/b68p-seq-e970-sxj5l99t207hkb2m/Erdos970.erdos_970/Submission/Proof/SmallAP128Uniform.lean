import Submission.Proof.SmallAP128Siegel
import Submission.Proof.SmallAP128Abel

/-! Remove the L-value from the Mertens bound, uniformly in the cutoff.
In particular relative error in one reduced class costs φ(q), not a
hypothetical uniformly bounded head. -/
namespace Erdos970.Research.SmallAP128
open Real Finset Filter DirichletCharacter
open scoped Classical
noncomputable section

theorem twist_subpower {ε : ℝ} (ep : 0 < ε) : ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ≠1 → ∀ X : ℕ, ‖primeTwist χ X‖ ≤ (q:ℝ)^ε := by
  let e := ε/2; have epos : 0 < e := half_pos ep
  filter_upwards [siegel_value epos,log_cost_eventually 10 16 (by norm_num) (by norm_num) 2 epos,
    ((tendsto_rpow_atTop ep).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2*powerCost),eventually_gt_atTop (0:ℕ)] with q lb lc pc qp
  intro iq χ nt X; change 2*powerCost ≤ (q:ℝ)^ε at pc; apply (primeTwist_bound χ nt X).trans
  have qr := Nat.cast_pos (α:=ℝ).mpr qp; have lo := lb χ nt
  have b := div_le_div_of_nonneg_left (show 0 ≤ 8*(conductorLog q)^2 by positivity) (rpow_pos_of_pos qr (-e)) lo
  have up := mul_le_mul_of_nonneg_right lc (rpow_nonneg qr.le e); rw [←rpow_add qr,show e+e=ε by dsimp [e]; ring] at up
  rw [rpow_neg qr.le,div_inv_eq_mul] at b; dsimp only [conductorLog] at b ⊢; linarith only [b,pc,up]

/-- The exponent cost is absolute. The constant over the finitely many small
conductors is included, so `q` need NOT tend to infinity along a cover. -/
theorem twist_growth {ε : ℝ} (ep : 0 < ε) : ∃ C > (0:ℝ), ∀ q : ℕ, ∀ [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ≠1 → ∀ X : ℕ, ‖primeTwist χ X‖ ≤ C*(q:ℝ)^ε := by
  obtain ⟨M,th⟩ := eventually_atTop.mp (twist_subpower ep)
  let E (q : ℕ) := if h : 0 < q then @headCost q ⟨h.ne'⟩ else 0
  have pos (q : ℕ) : 0 ≤ E q := by
    dsimp only [E]; split_ifs with h
    · unfold headCost; positivity [Brun.Edge.primeLogBound_pos,powerCost_nonneg]
    · exact le_rfl
  let C := 1+∑ q∈range M,E q; have cp : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun _ _ => pos _)
  refine ⟨C,zero_lt_one.trans_le cp,?_⟩; intro q iq χ nt X
  have qr := Nat.one_le_cast (α:=ℝ).mpr (NeZero.pos q)
  by_cases hi : M ≤ q
  · exact (th q hi χ nt X).trans (le_mul_of_one_le_left (by positivity) cp)
  · have hmem : χ∈({1}ᶜ : Finset (DirichletCharacter ℂ q)) := by simpa using nt
    have sum := single_le_sum (f:=fun c : DirichletCharacter ℂ q => powerCost+8*(conductorLog q)^2/‖c.LFunction 1‖) (fun _ _ => by positivity [powerCost_nonneg]) hmem
    have cap : ‖primeTwist χ X‖ ≤ E q := by rw [show E q=headCost q by simp [E,NeZero.pos q]]; unfold headCost; linarith only [Brun.Edge.primeLogBound_pos,log_natCast_nonneg q,sum,primeTwist_bound χ nt X]
    apply cap.trans; apply le_trans _ (le_mul_of_one_le_right (zero_le_one.trans cp) (one_le_rpow qr ep.le))
    have := single_le_sum (f:=E) (fun q _ => pos q) (mem_range.mpr (lt_of_not_ge hi)); dsimp only [C]; linarith

end
end Erdos970.Research.SmallAP128
