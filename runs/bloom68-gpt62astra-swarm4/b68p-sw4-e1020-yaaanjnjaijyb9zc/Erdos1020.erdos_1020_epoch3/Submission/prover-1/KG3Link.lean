import Submission.KG3Base
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! # Link and density bounds on the uniform slice -/

namespace K3Flags
open Finset
noncomputable section

variable {n r : ℕ}

/-- Off a selected row, the selected `r`-sets form an intersecting family
on the remaining `2*r+1` points. EKR bounds their relative density by `p r`. -/
theorem link_bound (hr : 2 ≤ r) {F : Finset (Finset (Fin (3*r+1)))} (hn : NoThree F)
    (A : Slice (3*r+1) r) (hA : A.val ∈ F) : K (ind F) A ≤ p r := by
  classical
  have hc : A.valᶜ.card = 2*r+1 := by simp [card_compl]; omega
  let e := (A.valᶜ.orderEmbOfFin hc).toEmbedding
  have he : univ.map e = A.valᶜ := map_orderEmbOfFin_univ _ _
  let L := ((univ : Finset (Fin (2*r+1))).powersetCard r).filter (fun B ↦ B.map e ∈ F)
  have hoff (B : Finset (Fin (2*r+1))) : Disjoint A.val (B.map e) := by
    apply subset_compl_iff_disjoint_left.mp
    rw [← he]
    exact map_subset_map.mpr (subset_univ B)
  have hi : (L : Set (Finset (Fin (2*r+1)))).Intersecting := by
    intro B hB C hC hd
    exact hn _ hA _ (mem_filter.mp hB).2 _ (mem_filter.mp hC).2 (hoff B) (hoff C)
      ((disjoint_map e).mpr hd)
  have hs : (L : Set (Finset (Fin (2*r+1)))).Sized r := by
    intro B hB
    exact (mem_powersetCard.mp (mem_filter.mp hB).1).2
  have hL : L.card ≤ (2*r).choose (r-1) := by
    simpa using erdos_ko_rado hi hs (by omega)
  have hf : ((univ : Finset (Fin (3*r+1))).powersetCard r).filter (Disjoint A.val) =
      A.valᶜ.powersetCard r := by
    ext B
    simp [mem_powersetCard, subset_compl_iff_disjoint_left, and_comm]
  have hK : K (ind F) A = (L.card : ℝ) / ((2*r+1).choose r : ℝ) := by
    unfold K ind
    rw [sum_coe_sort _ (fun B ↦ if Disjoint A.val B then (if B ∈ F then (1:ℝ) else 0) else 0),
      ← sum_filter, hf, ← he, powersetCard_map, sum_map, sum_boole,
      show 3*r+1-r = 2*r+1 by omega]
    rfl
  have hid := Nat.add_one_mul_choose_eq (2*r) (r-1)
  rw [show r-1+1 = r by omega] at hid
  have hcount : L.card * (2*r+1) ≤ r * (2*r+1).choose r := calc
    _ ≤ (2*r+1) * (2*r).choose (r-1) := by
      simpa only [mul_comm (2*r+1) L.card] using Nat.mul_le_mul_left (2*r+1) hL
    _ = _ := hid.trans (mul_comm _ _)
  rw [hK, p, div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : r ≤ 2*r+1))
    (by positivity)]
  exact_mod_cast hcount

/-- Count the slice avoiding two fixed points by removing the points one at a time. -/
private theorem off_two_count (hr : 0 < r) :
    (3*r-1).choose r * (3*(3*r+1)) = 2*(2*r+1) * (3*r+1).choose r := by
  have h₀ := Nat.choose_mul_succ_eq (3*r-1) r
  rw [show 3*r-1+1 = 3*r by omega, show 3*r-r = 2*r by omega] at h₀
  have h₁ : (3*r-1).choose r * 3 = (3*r).choose r * 2 :=
    Nat.eq_of_mul_eq_mul_right hr (by simpa only [mul_assoc] using h₀)
  have h₂ := Nat.choose_mul_succ_eq (3*r) r
  rw [show 3*r+1-r = 2*r+1 by omega] at h₂
  calc
    _ = ((3*r-1).choose r * 3) * (3*r+1) := by ac_rfl
    _ = 2 * ((3*r).choose r * (3*r+1)) := by rw [h₁]; ac_rfl
    _ = _ := by rw [h₂]; ac_rfl

/-- On a uniform family the slice mean is the usual density. Clearing the two
positive denominators yields the cardinality of the union of two stars. -/
theorem card_bound_of_density (hr : 2 ≤ r) {F : Finset (Finset (Fin (3*r+1)))}
    (hu : ∀ e ∈ F, e.card = r) (h : mean (ind (r := r) F) ≤ S r) :
    F.card ≤ (3*r+1).choose r - (3*r-1).choose r := by
  classical
  have hf : ((univ : Finset (Fin (3*r+1))).powersetCard r).filter (· ∈ F) = F := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact and_iff_right_of_imp (hu e)
  have hN : (0 : ℝ) < (3*r+1).choose r := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ 3*r+1)
  unfold mean ind S at h
  rw [sum_coe_sort _ (fun e ↦ if e ∈ F then (1:ℝ) else 0), sum_boole, hf,
    div_le_div_iff₀ hN (by positivity)] at h
  have hF : F.card * (3*(3*r+1)) ≤ (5*r+1) * (3*r+1).choose r := by exact_mod_cast h
  apply Nat.le_sub_of_add_le
  apply Nat.le_of_mul_le_mul_right (c := 3*(3*r+1)) ?_ (by positivity)
  rw [add_mul, off_two_count (by omega : 0 < r)]
  calc
    _ ≤ (5*r+1) * (3*r+1).choose r + 2*(2*r+1) * (3*r+1).choose r := Nat.add_le_add_right hF _
    _ = _ := by ring

/-- Every row has `r` incidences, so subtracting the mean incidence `r/n`
centers the coefficient vector. This also holds on the empty ground set. -/
theorem coef_sum_zero (f : Slice n r → ℝ) : ∑ i, coef f i = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hrow (A : Slice n r) : ∑ i, inc i A = (r : ℝ) := by simp [inc]
  have hsum : ∑ i, dot f (inc i) = (r : ℝ) * mean f := by
    unfold dot mean
    rw [← sum_div, sum_comm]
    simp only [← mul_sum, hrow, ← sum_mul]
    ring
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n : ℝ) * ((r : ℝ)/n * mean f) = r * mean f := by field_simp
  simp only [coef, ← sum_div, sum_sub_distrib, hsum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, he, sub_self, zero_div]

private lemma coef_add_eq (f g : Slice n r → ℝ) : coef (f+g) = coef f + coef g := by
  funext i
  simp only [coef, dot, mean, Pi.add_apply, add_mul, sum_add_distrib, add_div, mul_add]
  ring

/-- `levelNorm` is the Euclidean norm of the incidence coefficients, scaled
by `sqrt rho`, so it satisfies the triangle inequality. -/
theorem levelNorm_add_le (hr : 2 ≤ r) (f g : Slice (3*r+1) r → ℝ) :
    levelNorm (f+g) ≤ levelNorm f + levelNorm g := by
  let v (q : Slice (3*r+1) r → ℝ) : EuclideanSpace ℝ (Fin (3*r+1)) := WithLp.toLp 2 (coef q)
  have hρ : 0 ≤ rho (3*r+1) r := by
    have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
    unfold rho
    push_cast
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hnorm (q : Slice (3*r+1) r → ℝ) : levelNorm q = √(rho (3*r+1) r) * ‖v q‖ := by
    rw [levelNorm, levelSq, Real.sqrt_mul hρ, EuclideanSpace.norm_eq]
    simp [v, Real.norm_eq_abs]
  have hadd : v (f+g) = v f + v g := by
    unfold v
    rw [coef_add_eq, WithLp.toLp_add]
  rw [hnorm, hnorm, hnorm, hadd, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)

end
end K3Flags
