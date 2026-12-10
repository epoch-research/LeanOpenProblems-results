import Mathlib

/-! # Signature and dimension after quotienting by the radical -/

namespace Erdos1083.WittReduced24

open Module (finrank)
open QuadraticMap (associated)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- The associated bilinear form factors through the radical quotient in both arguments. -/
theorem associated_reduced (x y : V) :
    associated Q x y = associated (Q.lift Q.radical le_rfl) (Q.radical.mkQ x) (Q.radical.mkQ y) :=
  rfl

theorem ker_projection : Q.radical.mkQ.ker = Q.radical := Q.radical.ker_mkQ

variable [FiniteDimensional ℝ V]

theorem finrank_reduced_add_radical :
    finrank ℝ (V ⧸ Q.radical) + finrank ℝ Q.radical = finrank ℝ V :=
  Q.radical.finrank_quotient_add_finrank

/-- A maximal positive-definite subspace of a pullback maps injectively to a
positive-definite subspace of the target. -/
private theorem sigPos_comp_le {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (q : QuadraticForm ℝ W) (f : V →ₗ[ℝ] W) :
    sigPos (q.comp f) ≤ sigPos q := by
  obtain ⟨S, hdim, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (q.comp f)
  let g := f.domRestrict S
  have hinj : Function.Injective g := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ hpos.anisotropic x ?_)
    change q (g x) = 0
    rw [hx, map_zero]
  refine (sigPos_isGreatest q).2 ⟨g.range, (LinearMap.finrank_range_of_inj hinj).trans hdim, ?_⟩
  rintro ⟨_, x, rfl⟩ hx
  exact hpos x (fun hx0 ↦ hx (Subtype.ext (hx0 ▸ g.map_zero)))

/-- Removing the radical preserves both the positive and the negative indices. -/
theorem signature_reduced :
    sigPos (Q.lift Q.radical le_rfl) = sigPos Q ∧ sigNeg (Q.lift Q.radical le_rfl) = sigNeg Q := by
  let q := Q.lift Q.radical le_rfl
  change sigPos q = sigPos Q ∧ sigNeg q = sigNeg Q
  have hp : sigPos Q ≤ sigPos q := sigPos_comp_le q Q.radical.mkQ
  have hn : sigNeg Q ≤ sigNeg q := by
    simpa only [sigPos_neg] using
      (show sigPos (-Q) ≤ sigPos (-q) from sigPos_comp_le (-q) Q.radical.mkQ)
  -- The original two indices already sum to the dimension of the quotient.
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hq := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := q)
  have hd := finrank_reduced_add_radical Q
  omega

/-- At the weak signature threshold, the remaining budget can be only `a - 1`.
For `a = 0` the zero form can have `r = B + 1`; for `a ≥ 2` the center costs strictly less than `B`. -/
theorem weak_budget {a B : ℕ} (hd : finrank ℝ V = a + B + 1)
    (ha : a ≤ min (sigPos Q) (sigNeg Q)) :
    let r := finrank ℝ Q.radical
    a + r ≤ B + 1 ∧ a - 1 ≤ B - r ∧ (0 < a → r ≤ B) ∧ (2 ≤ a → r < B) := by
  obtain ⟨hp, hn⟩ := le_min_iff.mp ha
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  dsimp only
  omega

/-- Strict slack on both indices leaves a positive reduced budget large enough for `a`.
The additive inequality records the sharper bound without truncated subtraction. -/
theorem strict_budget {a B : ℕ} (hd : finrank ℝ V = a + B + 1)
    (ha : a < min (sigPos Q) (sigNeg Q)) :
    let r := finrank ℝ Q.radical
    a + r < B ∧ a ≤ B - r ∧ 1 ≤ B - r := by
  obtain ⟨hp, hn⟩ := lt_min_iff.mp ha
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  dsimp only
  omega

end Erdos1083.WittReduced24
