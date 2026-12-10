import Submission.Proof.BufferUnits
import Submission.Proof.BufferEven
import Submission.Proof.BufferOdd
import Submission.Proof.BufferBoundarySumMass

/-! # Gap plus income at buffered exits

The sign is the child's sign. At an even exit the actual count cancels;
at an odd exit the count and the nonnegative saving combine to the larger
of the actual count and the nominal cap. Only the resulting *allowances*,
not the signed gaps, are estimated using prime bands.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

/-- At sign `+1` the income returns exactly the actual count subtracted by the gap. -/
theorem even_last_charge_eq (j : ℕ) (h T : ℝ) (p d : ℕ) (a : ℤ) (m : ℕ) :
    -(1:ℝ)*gap j 1 h (T/p) (Nat.primesBelow p) (d*p) a m + income 1 T p d a m =
      sifted j 1 h (T/p) (Nat.primesBelow p) := by
  simp [gap, income]

/-- At sign `-1` the saving does not truncate the actual count from above. -/
theorem odd_last_charge_eq (j : ℕ) (h T : ℝ) (p d : ℕ) (a : ℤ) (m : ℕ) :
    -(-1:ℝ)*gap j (-1) h (T/p) (Nat.primesBelow p) (d*p) a m + income (-1) T p d a m =
      max (2*primaryUnit (T/p)) ((liv (Nat.primesBelow p) (d*p) a m).card : ℝ) -
        sifted j (-1) h (T/p) (Nat.primesBelow p) := by
  let S : ℝ := (liv (Nat.primesBelow p) (d*p) a m).card
  have e : max 0 (2*primaryUnit (T/p)-S) = max (2*primaryUnit (T/p)) S - S := by
    rw [← max_sub_sub_right, sub_self, max_comm]
  simp only [gap, income, neg_neg, one_mul, if_neg (by norm_num : (-1:ℝ) ≠ 1)]
  rw [e]; ring

/-- Uniform pointwise coefficient; the strip multiplier is kept separate. -/
def leafPointConst (j : ℕ) : ℝ := evenConst j + oddConst j

theorem leafPointConst_pos (j : ℕ) : 0 < leafPointConst j := add_pos (evenConst_pos j) (oddConst_pos j)

/-- A one-sided charge at the inherited exit. Only the strip pays the extra
`h+1` allowance. Coprimality is for the actual child, but the exact length
hypothesis is at the parent. -/
theorem last_charge_le (j : ℕ) {σ h T V s : ℝ} {p d m : ℕ} {a : ℤ} (hh : 1 ≤ h) (hT : 0 < T)
    (hb : buffered T s (radius j h)) (hL : 100*(radius j h+1) ≤ log T) (hscale : log T ≤ h^(j+1))
    (hp : p ∈ lastRows T V s (radius j h)) (hd : 0 < d) (hc : ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q)
    (hlen : (m:ℝ)/d = T) (hσ : σ = 1 ∨ σ = -1) :
    -σ*gap j σ h (T/p) (Nat.primesBelow p) (d*p) a m + income σ T p d a m ≤
      leafPointConst j*(1 + (if p ∈ stripRows T V s (radius j h) then h+1 else 0))*secondaryUnit (T/p) := by
  let t := T/(p:ℝ)
  let u : ℝ := if p ∈ stripRows T V s (radius j h) then h+1 else 0
  have hh₀ := zero_lt_one.trans_le hh
  have g : LastRowGeometry p (radius j h) t := lastRow_geometry hT (by unfold radius; positivity) hL hb hp
  have hF : 0 ≤ secondaryUnit t := div_nonneg g.pos.le (sq_nonneg _)
  have hu : 0 ≤ u := by dsimp only [u]; split_ifs <;> linarith only [hh]
  have hu₁ : 1 ≤ 1+u := le_add_of_nonneg_right hu
  have hpoint : evenConst j*(1+u)*secondaryUnit t + oddConst j*secondaryUnit t ≤
      leafPointConst j*(1+u)*secondaryUnit t := by
    rw [← add_mul, leafPointConst]
    apply mul_le_mul_of_nonneg_right _ hF
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (oddConst_pos j).le hu₁)
  refine le_trans ?_ hpoint
  rcases hσ with rfl | rfl
  · rw [even_last_charge_eq]
    have he := even_sifted_upper j hh hT hL hb hp
    have hbase : evenConst j*u*secondaryUnit t ≤ evenConst j*(1+u)*secondaryUnit t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (evenConst_pos j).le) hF
    refine (he.trans_eq ?_).trans (hbase.trans (le_add_of_nonneg_right (mul_nonneg (oddConst_pos j).le hF)))
    dsimp only [t,u]; split_ifs <;> ring
  · rw [odd_last_charge_eq]
    have ht : 1 < t := (log_pos_iff g.pos.le).mp (by linarith only [g.room,g.nonneg])
    have hscale' : log t ≤ h^(j+1) := by
      rw [show log t = log T - log p from log_div hT.ne' (Nat.cast_ne_zero.mpr g.prime.ne_zero)]
      linarith only [hscale, log_natCast_nonneg p]
    have hlo := odd_sifted_lower j ht hh (by linarith only [g.room,g.nonneg]) hscale' g.prime g.cut
    have hcap := lastRow_sharp_cap j (a := a) hh hT hL hb hp hd hc hlen
    have hcost : 0 ≤ evenConst j*(1+u)*secondaryUnit t :=
      mul_nonneg (mul_nonneg (evenConst_pos j).le (zero_le_one.trans hu₁)) hF
    have hmax := max_le (le_add_of_nonneg_right hcost) hcap
    exact (sub_le_sub hmax hlo).trans_eq (by ring)

/-- Cost of the full stop band and the strip, converted to the weighted
parent unit using `wt 4` as a lower bound for every nonempty selection. -/
def leafConst (j : ℕ) : ℝ := leafPointConst j * (8*lastHarmonicConst) / wt 4

theorem leafConst_pos (j : ℕ) : 0 < leafConst j :=
  div_pos (mul_pos (leafPointConst_pos j) (mul_pos (by norm_num) lastHarmonicConst_pos)) (wt_pos 4)

/-- Total gap plus income on **any subset** of the last rows with a common
exit sign. The absolute coefficient depends only on the tower degree. -/
theorem last_sum_le (j : ℕ) {σ h T V s : ℝ} {R : Finset ℕ} {d m : ℕ} {a : ℤ}
    (hh : 1 ≤ h) (hT : 2 ≤ T) (hs : 2 ≤ s) (hsV : s ≤ V) (hb : buffered T s (radius j h))
    (hL : 100*(radius j h+1) ≤ log T) (hw : (h+1)*(radius j h+1) ≤ log T) (hscale : log T ≤ h^(j+1))
    (hR : R ⊆ lastRows T V s (radius j h)) (hd : 0 < d)
    (hc : ∀ p ∈ R, ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q) (hlen : (m:ℝ)/d = T) (hσ : σ = 1 ∨ σ = -1) :
    (∑ p ∈ R, (-σ*gap j σ h (T/p) (Nat.primesBelow p) (d*p) a m + income σ T p d a m)) ≤
      leafConst j*(secondaryUnit T * wt s) := by
  have hT₁ := one_lt_two.trans_le hT
  have hT₀ := zero_lt_one.trans hT₁
  have hF : 0 ≤ secondaryUnit T := div_nonneg hT₀.le (sq_nonneg _)
  rcases R.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]; exact mul_nonneg (leafConst_pos j).le (mul_nonneg hF (wt_pos s).le)
  have hh₀ := zero_le_one.trans hh
  have hH : 0 ≤ radius j h := by unfold radius; positivity
  have hwt : wt 4 ≤ wt s := by
    simpa only [wt, max_comm 4 b] using lastRows_wt_lower hT₁ hH hL hR hne
  calc
    _ ≤ ∑ p ∈ R, leafPointConst j*((1 + (if p ∈ stripRows T V s (radius j h) then h+1 else 0))*secondaryUnit (T/p)) :=
      sum_le_sum fun p hp => (last_charge_le j (a := a) hh hT₀ hb hL hscale (hR hp) hd (hc p hp) hlen hσ).trans_eq (mul_assoc ..)
    _ = leafPointConst j*∑ p ∈ R, (1 + (if p ∈ stripRows T V s (radius j h) then h+1 else 0))*secondaryUnit (T/p) :=
      (mul_sum ..).symm
    _ ≤ leafPointConst j*((8*lastHarmonicConst)*secondaryUnit T) := mul_le_mul_of_nonneg_left
      (last_allowance_sum_le hh₀ hT₁ hs hsV hH hL hw hR) (leafPointConst_pos j).le
    _ = leafConst j*(secondaryUnit T * wt 4) := by unfold leafConst; field_simp [(wt_pos 4).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwt hF) (leafConst_pos j).le

/-- Existential API: the same positive budget precedes every scale, subset,
conductor, phase, and exit sign. -/
theorem exists_last_sum_le (j : ℕ) : ∃ C > (0:ℝ), ∀ {σ h T V s : ℝ} {R : Finset ℕ} {d m : ℕ} {a : ℤ},
    1 ≤ h → 2 ≤ T → 2 ≤ s → s ≤ V → buffered T s (radius j h) →
    100*(radius j h+1) ≤ log T → (h+1)*(radius j h+1) ≤ log T → log T ≤ h^(j+1) →
    R ⊆ lastRows T V s (radius j h) → 0 < d → (∀ p ∈ R, ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q) →
    (m:ℝ)/d = T → σ = 1 ∨ σ = -1 →
    (∑ p ∈ R, (-σ*gap j σ h (T/p) (Nat.primesBelow p) (d*p) a m + income σ T p d a m)) ≤ C*(secondaryUnit T * wt s) :=
  ⟨leafConst j, leafConst_pos j, fun hh hT hs hsV hb hL hw hscale hR hd hc hlen hσ =>
    last_sum_le j hh hT hs hsV hb hL hw hscale hR hd hc hlen hσ⟩

end
end Erdos970.Research.Brun.Edge.Buffer
