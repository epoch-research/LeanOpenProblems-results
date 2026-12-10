import Submission.KG3HoleCounts
import Submission.KG3HolePair
import Submission.KG3HoleShift

/-! # The shifted-hole flag inequalities

At `n = 3*r+1`, fixing a hole leaves exactly enough vertices for the three
rows. Inclusion--exclusion and transposition of the hole bound differences
of the degree-one coefficients. Without fixing the hole, the nonnegativity
of the same count gives the mean bound and requires no shifting hypothesis.
-/
namespace K3Flags
open Finset
noncomputable section
namespace Hole
variable {r : ℕ}

/-- Unnormalized all-missing count when a prescribed vertex is left out. -/
lemma missing_off_eq {F : Finset (Finset (Fin (3*r+1)))} (hn : NoThree F) (i : Fin (3*r+1)) :
    let x := ind (r := r) F
    flags {i}ᶜ (missing (r := r) F) =
      ((2*r).choose r : ℝ) * ((3*r).choose r : ℝ) -
      3 * ((2*r).choose r : ℝ) * (total x - moment x i) +
      3 * ((2*r+1).choose r : ℝ) * (total (massPair x) - 2 * moment (massPair x) i) := by
  dsimp only
  rw [missing_eq _ hn, flags_first, flags_first, flags_pair, rows_one, rows_off, pairs_off (by omega)]
  simp only [card_compl, card_singleton, Fintype.card_fin, Nat.add_sub_cancel,
    show 3*r-2*r = r by omega, show 3*r-r = 2*r by omega,
    show 3*r+1-r = 2*r+1 by omega, Nat.choose_self, Nat.cast_one, one_mul]
  ring

private lemma ratio_counts (r : ℕ) : ((2*r).choose r : ℝ) =
    2 * ((2*r+1).choose r : ℝ) * (p r - l r) := by
  have h := Nat.choose_mul_succ_eq (2*r) r
  rw [show 2*r+1-r = r+1 by omega] at h
  have hh : ((2*r).choose r : ℝ) * (2*(r:ℝ)+1) = ((2*r+1).choose r : ℝ) * (r+1) := by
    exact_mod_cast h
  have e : ((r:ℝ)+1)/(2*r+1) = 2 * (p r - l r) := by unfold p l; field_simp; ring
  calc
    _ = ((2*r+1).choose r : ℝ) * (((r:ℝ)+1)/(2*r+1)) := by
      rw [← mul_div_assoc]; exact (eq_div_iff (by positivity)).2 hh
    _ = _ := by rw [e]; ring

/-- The comparison before dividing the coordinate moments by their common
normalizer. The factor `2` in `ratio_counts` comes from the two disjoint rows. -/
lemma massPair_diff_le {F : Finset (Finset (Fin (3*r+1)))} (hs : Left F) (hn : NoThree F)
    {i j : Fin (3*r+1)} (hij : i ≤ j) :
    let x := ind (r := r) F
    moment (massPair x) i - moment (massPair x) j ≤ (p r - l r) * (moment x i - moment x j) := by
  dsimp only
  have h := missing_off_antitone (r := r) hs hij
  rw [missing_off_eq hn j, missing_off_eq hn i, ratio_counts] at h
  have hd : 0 < ((2*r+1).choose r : ℝ) := by exact_mod_cast Nat.choose_pos (show r ≤ 2*r+1 by omega)
  apply le_of_mul_le_mul_left (a := ((2*r+1).choose r : ℝ)) _ hd
  linarith only [h]

/-- Averaging over all flags (no hole prescribed). The common numbers of
completions cancel, leaving the lower bound on the mean selected-pair mass. -/
lemma mean_massPair_ge {n : ℕ} (hrn : 3*r ≤ n) {F : Finset (Finset (Fin n))} (hn : NoThree F) :
    mean (ind (r := r) F) - 1/3 ≤ mean (massPair (ind (r := r) F)) := by
  let x := ind (r := r) F
  have h := flags_missing_nonneg (r := r) univ F
  rw [missing_eq _ hn, flags_first, flags_first, flags_pair, rows_univ, rows_univ, total_one,
      pairs_univ (by omega)] at h
  simp only [card_univ, Fintype.card_fin] at h
  have hf : 0 < ((n-2*r).choose r : ℝ) * ((n-r).choose r : ℝ) := by
    apply mul_pos <;> exact_mod_cast Nat.choose_pos (by omega)
  have htotal : 0 ≤ (n.choose r : ℝ) - 3 * total x + 3 * total (massPair x) := by
    apply le_of_mul_le_mul_left _ hf
    rw [mul_zero]
    dsimp [x]
    linarith only [h]
  have hv : 0 < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
  change total x / _ - 1/3 ≤ total (massPair x) / _
  apply (mul_le_mul_iff_left₀ hv).mp
  rw [sub_mul, div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hv.ne']
  linarith only [htotal]

private lemma p_pos_nat (hr : 2 ≤ r) : 0 < p r := by
  have : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  unfold p; positivity

end Hole

/-- Comparison of the ordered differences for the selected indicator and its
normalized link deficit. No uniformity assumption on the ambient family is needed. -/
theorem hole_comparison {r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin (3*r+1)))} (hs : Left F)
    (hn : NoThree F) (i j : Fin (3*r+1)) (hij : i ≤ j) :
    l r * (coef (ind (r := r) F) i - coef (ind (r := r) F) j) ≤
      p r * (coef (gap (ind (r := r) F)) i - coef (gap (ind (r := r) F)) j) := by
  let x := ind (r := r) F
  change l r * (coef x i - coef x j) ≤ p r * (coef (gap x) i - coef (gap x) j)
  have hg : p r * (Hole.moment (gap x) i - Hole.moment (gap x) j) =
      p r * (Hole.moment x i - Hole.moment x j) - (Hole.moment (massPair x) i - Hole.moment (massPair x) j) := by
    rw [Hole.moment_gap, Hole.moment_gap]; field_simp [(Hole.p_pos_nat hr).ne']; ring
  rw [Hole.coef_diff, Hole.coef_diff, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (Hole.normalizer_pos hr (by omega)), hg]
  have h := Hole.massPair_diff_le hs hn hij
  change Hole.moment (massPair x) i - Hole.moment (massPair x) j ≤ _ * (Hole.moment x i - Hole.moment x j) at h
  linarith only [h]

/-- The unshifted mean bound follows from the same all-missing flag count. -/
theorem mean_gap_le {r : ℕ} (hr : 2 ≤ r) {F : Finset (Finset (Fin (3*r+1)))} (hn : NoThree F) :
    mean (gap (ind (r := r) F)) ≤ M r (mean (ind (r := r) F)) := by
  rw [Hole.mean_gap_eq, M]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Hole.mean_massPair_ge (by omega) hn) (Hole.p_pos_nat hr).le) _

end
end K3Flags
