import Submission.CoreSupportChain
import Submission.CoreSupportFar
import Submission.CoreSym

/-! # Certified support normals for the complete polygon

All normal slopes and comparison bounds are in the **source site's local frame**.
A principal relative rotation is measured in half-sectors (units of `π/N`).
-/
namespace E97Core
noncomputable section

/-- The local support comparison for every admissible principal relative rotation, including the
`k = 0` comparisons within a sector. This is uniform over the *entire* certified root box. -/
theorem support_expose {z : Row → ℝ} (hc : |Real.cos angle - (C:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ))
    (hs : |Real.sin angle - (S:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ)) (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (b c : Row) (k : ℤ) (hk : |k| ≤ (N:ℤ))
    (hp : k % 2 = (sector (baseVert c) - sector (baseVert b)) % 2) (hne : c ≠ b ∨ k ≠ 0) :
    supportEval b (rot k * supportSite z c) < supportEval b (supportSite z b) := by
  by_cases h : k = 0
  · subst k
    rw [rot_zero, one_mul]
    refine support_same hx b c ?_ (hne.resolve_right (by simp))
    rcases sector_cases (baseVert b) with hb | hb <;> rcases sector_cases (baseVert c) with hc | hc <;> omega
  · exact support_nonzero hc hs hx b c k hk h

/-- The same strict separation as a positive dot product with the difference vector. -/
theorem support_gap {z : Row → ℝ} (hc : |Real.cos angle - (C:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ))
    (hs : |Real.sin angle - (S:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ)) (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (b c : Row) (k : ℤ) (hk : |k| ≤ (N:ℤ))
    (hp : k % 2 = (sector (baseVert c) - sector (baseVert b)) % 2) (hne : c ≠ b ∨ k ≠ 0) :
    0 < (supportSite z b - rot k * supportSite z c).re +
      supportEta b * (supportSite z b - rot k * supportSite z c).im := by
  have h := support_expose hc hs hx b c k hk hp hne
  unfold supportEval at h
  rw [Complex.sub_re, Complex.sub_im]
  linarith only [h]

private def supportPhase (p : Idx) : ℤ := 2*(p.2.val:ℤ) + sector (baseVert p.1)

/-- The actual exposing linear functional at the index `p`, now in the *fixed* plane. -/
def supportFace (p : Idx) : ℂ →ₗ[ℝ] ℝ where
  toFun w := supportEval p.1 (rot (-supportPhase p) * w)
  map_add' a b := by simp only [mul_add, supportEval, Complex.add_re, Complex.add_im]; ring
  map_smul' t w := by
    rw [mul_smul_comm]
    simp only [supportEval, Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
    ring

private theorem supportFace_apply (z : Row → ℝ) (p q : Idx) :
    supportFace p (point z q) = supportEval p.1 (rot (supportPhase q - supportPhase p) * supportSite z q.1) := by
  change supportEval p.1 (rot _ * (rot _ * (rot _ * supportSite z q.1))) = _
  rw [← mul_assoc (rot (2*(q.2.val:ℤ))), ← rot_add, ← mul_assoc, ← rot_add]
  change supportEval p.1 (rot (-supportPhase p + supportPhase q) * supportSite z q.1) = _
  rw [sub_eq_add_neg, add_comm (-supportPhase p)]

/-- Center the half-step exponent modulo the full period `2*N`. -/
private def principal (d : ℤ) : ℤ := (d + (N:ℤ)) % (2*(N:ℤ)) - (N:ℤ)

private theorem rot_principal (d : ℤ) : rot (principal d) = rot d := by
  have h : principal d = d + (-((d+(N:ℤ))/(2*(N:ℤ)))) * (2*(N:ℤ)) := by
    unfold principal
    linear_combination Int.emod_add_ediv_mul (d+(N:ℤ)) (2*(N:ℤ))
  rw [h]; exact rotPeriod.int_mul _ _

private theorem principal_bounds (d : ℤ) : |principal d| ≤ (N:ℤ) := by
  have h := Int.emod_nonneg (d+1000001) (by decide : (2000002:ℤ) ≠ 0)
  have h' := Int.emod_lt_of_pos (d+1000001) (by decide : (0:ℤ) < 2000002)
  change |(d+1000001)%2000002 - 1000001| ≤ 1000001
  apply abs_le.mpr; omega

/-- A strict support inequality for the actual `337*N` indexed points (no bounds, parity,
trigonometric phase, or index arithmetic left for the caller). -/
theorem supportFace_strict {z : Row → ℝ} (hc : |Real.cos angle - (C:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ))
    (hs : |Real.sin angle - (S:ℝ)/(D:ℝ)| ≤ 2/(D:ℝ)) (hx : ∀ i, |z i - x0 i| ≤ 1/(R:ℝ))
    (p q : Idx) (hne : q ≠ p) : supportFace p (point z q) < supportFace p (point z p) := by
  let d := supportPhase q - supportPhase p
  have hpar : (principal d) % 2 = (sector (baseVert q.1) - sector (baseVert p.1)) % 2 := by
    change ((2*(q.2.val:ℤ) + sector (baseVert q.1) - (2*(p.2.val:ℤ) + sector (baseVert p.1))
              + 1000001) % 2000002 - 1000001) % 2 = _
    omega
  have hne' : q.1 ≠ p.1 ∨ principal d ≠ 0 := by
    by_cases hrow : q.1 = p.1
    · right; intro h0; apply hne
      apply Prod.ext hrow
      apply ZMod.val_injective N
      have hp : p.2.val < 1000001 := ZMod.val_lt _
      have hq : q.2.val < 1000001 := ZMod.val_lt _
      change (2*(q.2.val:ℤ) + sector (baseVert q.1) - (2*(p.2.val:ℤ) + sector (baseVert p.1))
              + 1000001) % 2000002 - 1000001 = 0 at h0
      rw [hrow] at h0
      omega
    · exact Or.inl hrow
  have h := support_expose hc hs hx p.1 q.1 (principal d) (principal_bounds _) hpar hne'
  rw [rot_principal] at h
  rw [supportFace_apply, supportFace_apply, sub_self, rot_zero, one_mul]
  exact h

end
end E97Core
