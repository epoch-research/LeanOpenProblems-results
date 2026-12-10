import Submission.EG.ScalesBasic

/-! # A bounded potential for the branch product

For `T = 1 + 10B`, use density `2 - T / max T (log log s)`, between 1 and 2.
A large parent's drop in loglog is at least `1/(5y²)`. Its gain over *any*
child's density is then at least `T/(5y⁴)`, enough to pay the factor on the
**entire** priced order. Clamping at `T` makes this true for base children
as well, including the empty graph. There is no summability hypothesis.
-/

namespace EG.Scales
open Filter Real
noncomputable section

def T (B : ℝ) : ℝ := 1 + 10*B

def density (B s : ℝ) : ℝ := 2 - T B / max (T B) (y s)

theorem T_ge_one {B : ℝ} (hB : 0 ≤ B) : 1 ≤ T B := by unfold T; linarith

theorem one_le_density {B : ℝ} (hB : 0 ≤ B) (s : ℝ) : 1 ≤ density B s := by
  have ht := T_ge_one hB
  have hz := le_max_left (T B) (y s)
  have := (div_le_one (by linarith : 0 < max (T B) (y s))).mpr hz
  unfold density
  linarith

theorem density_le_two {B : ℝ} (hB : 0 ≤ B) (s : ℝ) : density B s ≤ 2 := by
  have ht := T_ge_one hB
  unfold density
  exact sub_le_self _ (div_nonneg (by linarith) ((by linarith : 0 ≤ T B).trans (le_max_left ..)))

theorem one_le_factor {B : ℝ} (hB : 0 ≤ B) (s : ℝ) : 1 ≤ factor B s := by
  unfold factor
  linarith only [div_nonneg hB (by positivity : 0 ≤ (y s)^4)]

theorem factor_mono {A B : ℝ} (h : A ≤ B) (s : ℝ) : factor A s ≤ factor B s := by
  unfold factor; gcongr

/-- The reciprocal potential gain from one loglog step. -/
theorem reciprocal_gain {t u w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) (hu : 0 < u)
    (h : w ≤ u - 1/(5*u^2)) : t/(5*u^4) ≤ t/w - t/u := by
  have hwu : w ≤ u := by linarith [show 0 ≤ 1/(5*u^2) by positivity]
  calc t/(5*u^4) = t * ((1/(5*u^2))/(u*u)) := by ring
       _ ≤ t * ((u-w)/(u*u)) := by gcongr; linarith
       _ ≤ t * ((u-w)/(w*u)) := by
         apply mul_le_mul_of_nonneg_left _ ht
         exact div_le_div_of_nonneg_left (sub_nonneg.mpr hwu) (by positivity) (by gcongr)
       _ = t/w - t/u := by field_simp

/-- The parent density pays the local inflation for every allowed child. -/
theorem density_step {B s : ℝ} {n : ℕ} (hB : 0 ≤ B) (hs : 1 < s)
    (hlarge : T B + 1 ≤ y s) (hn : (n : ℝ) ≤ cap s) :
    density B n * factor B s ≤ density B s := by
  have ht := T_ge_one hB
  have hy : 1 ≤ y s := by linarith
  let w := max (T B) (y n)
  have hwp : 0 < w := lt_of_lt_of_le (by linarith : 0 < T B) (le_max_left ..)
  have hw : w ≤ y s - ε s / 5 := max_le (by linarith [ε_le_one hy]) (loglog_progress_nat hs hy hn)
  have hgain := reciprocal_gain (by linarith : 0 ≤ T B) hwp (by linarith : 0 < y s) (by
    simpa only [ε, div_div, mul_comm ((y s)^2)] using hw)
  have hp : (2*B)/(y s)^4 ≤ T B/(5*(y s)^4) := by
    rw [mul_comm (5 : ℝ), ← div_div, div_right_comm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold T; linarith
  have hfee : density B n * (B/(y s)^4) ≤ (2*B)/(y s)^4 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (density_le_two hB _) (by positivity)
  change density B n * (1 + B/(y s)^4) ≤ 2 - T B / max (T B) (y s)
  rw [max_eq_right (by linarith : T B ≤ y s), mul_add, mul_one]
  have hd : density B n = 2 - T B / w := rfl
  linarith only [hfee.trans (hp.trans hgain), hd]

/-- The fee itself fits in the same common multiplier even at a leaf. -/
theorem factor_le_density {B s : ℝ} (hB : 0 ≤ B) (hs : 1 < s) (hy : T B + 1 ≤ y s) :
    factor B s ≤ density B s := by
  have h := density_step (n := 0) hB hs hy (by simpa [cap] using
    (rpow_nonneg (by linarith : 0 ≤ s) (1 - ε s / 5)))
  have hf : 0 ≤ factor B s := le_trans zero_le_one (one_le_factor hB _)
  exact (le_mul_of_one_le_left hf (by simpa using one_le_density hB (0 : ℝ))).trans h

/-- Telescoping form, retaining the terminal density. No bound on the number
of nodes of the branch is assumed. Only the *parents* have to be large. -/
theorem branch_telescopes {B : ℝ} (hB : 0 ≤ B) (n : ℕ → ℕ) (d : ℕ)
    (path : ∀ i < d, 1 < (n i : ℝ) ∧ T B + 1 ≤ y (n i) ∧ (n (i+1) : ℝ) ≤ cap (n i)) :
    (∏ i ∈ Finset.range d, factor B (n i)) * density B (n d) ≤ density B (n 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨hs, hy, hn⟩ := path d (Nat.lt_succ_self _)
    rw [Finset.prod_range_succ, mul_assoc]
    apply le_trans _ (ih (fun i hi => path i (by omega)))
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using density_step hB hs hy hn)
      (Finset.prod_nonneg fun i _ => le_trans zero_le_one (one_le_factor hB (n i)))

/-- Uniform product bound on *every* branch above the base cutoff. -/
theorem branch_product {B : ℝ} (hB : 0 ≤ B) (n : ℕ → ℕ) (d : ℕ)
    (path : ∀ i < d, 1 < (n i : ℝ) ∧ T B + 1 ≤ y (n i) ∧ (n (i+1) : ℝ) ≤ cap (n i)) :
    (∏ i ∈ Finset.range d, factor B (n i)) ≤ 2 :=
  (le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => le_trans zero_le_one (one_le_factor hB (n i)))
    (one_le_density hB (n d))).trans ((branch_telescopes hB n d path).trans (density_le_two hB _))

end
end EG.Scales
