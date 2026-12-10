import FormalConjecturesUtil

/-!
# Weighted transfer from cyclic tests to intervals

The total mass in one period controls the mass in a long interval with
monotone weights.  The endpoint loss is at most the mass of one period
times the largest weight.  In the additive application different pairs
of epochs may use different periods and densities.
-/

namespace Erdos66.NearMean
open Finset
open scoped BigOperators

/-- A complete period, starting at any offset. -/
theorem sum_period_shift {F : ℕ → ℝ} {P : ℕ} (hper : Function.Periodic F P) (a : ℕ) :
    ∑ j ∈ range P, F (a+j) = ∑ j ∈ range P, F j := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Finset.sum_range_succ' (fun j ↦ F (a+j)) P
    rw [Finset.sum_range_succ] at h
    simpa [add_assoc, add_comm, add_left_comm] using
      (show (∑ j ∈ range P, F (a+(j+1))) = ∑ j ∈ range P, F j from by
        simp only [hper a, Nat.add_zero] at h
        linarith)

/-- Prefix discrepancy of a nonnegative periodic function about its own average. -/
theorem prefix_discrepancy {F : ℕ → ℝ} {P : ℕ} (hP : 0 < P)
    (hper : Function.Periodic F P) (h0 : ∀ j, 0 ≤ F j) (a m : ℕ) :
    let R := ∑ j ∈ range P, F j
    |∑ j ∈ range m, (F (a+j) - R/P)| ≤ R := by
  intro R
  have hP' : 0 < (P:ℝ) := by exact_mod_cast hP
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ h0 j
  have full (k : ℕ) : ∑ j ∈ range (P*k), F (a+j) = k * R := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      have hwin := sum_period_shift hper (a+P*k)
      dsimp [R] at *
      simp only [← Nat.add_assoc] at *
      rw [hwin, Nat.cast_succ, add_mul, one_mul]
  let k := m/P
  let r := m%P
  have hkr : P*k+r = m := Nat.div_add_mod m P
  have hr : r < P := Nat.mod_lt _ hP
  have hsum : (∑ j ∈ range m, F (a+j)) = k*R + ∑ j ∈ range r, F ((a+P*k)+j) := by
    rw [← hkr, Finset.sum_range_add, full]
    simp only [Nat.add_assoc]
  have hp0 : 0 ≤ ∑ j ∈ range r, F ((a+P*k)+j) := Finset.sum_nonneg (fun _ _ ↦ h0 _)
  have hp1 : ∑ j ∈ range r, F ((a+P*k)+j) ≤ R := by
    calc _ ≤ ∑ j ∈ range P, F ((a+P*k)+j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr.le) (fun _ _ _ ↦ h0 _)
         _ = R := sum_period_shift hper _
  have hcast : (P:ℝ)*k+r = m := by exact_mod_cast hkr
  have hscale : (m:ℝ)*(R/P) = k*R + r*(R/P) := by rw [← hcast]; field_simp
  have hd0 : 0 ≤ (r:ℝ)*(R/P) := by positivity
  have hd1 : (r:ℝ)*(R/P) ≤ R := by
    calc _ ≤ (P:ℝ)*(R/P) :=
             mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by positivity)
         _ = R := by field_simp
  rw [Finset.sum_sub_distrib, hsum]
  simp only [Finset.sum_const, card_range, nsmul_eq_mul, hscale]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Abel summation for bounded partial sums against decreasing weights. -/
theorem weighted_bound {g W : ℕ → ℝ} {m : ℕ} {B : ℝ} (_hB : 0 ≤ B)
    (hg : ∀ k ≤ m, |∑ j ∈ range k, g j| ≤ B)
    (hpos : ∀ j < m, 0 ≤ W j)
    (hdec : ∀ j, j+1 < m → W (j+1) ≤ W j) :
    |∑ j ∈ range m, W j*g j| ≤ B * (if m = 0 then 0 else W 0) := by
  cases m with
  | zero => simp
  | succ k =>
    have parts := Finset.sum_range_by_parts W g (k+1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at parts
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [parts]
    calc _ ≤ |W k * ∑ j ∈ range (k+1), g j| +
          ∑ j ∈ range k, |(W (j+1) - W j) * ∑ i ∈ range (j+1), g i| :=
            (abs_sub _ _).trans (add_le_add (le_refl _) (Finset.abs_sum_le_sum_abs _ _))
         _ ≤ W k * B + ∑ j ∈ range k, (W j - W (j+1)) * B := by
           apply add_le_add
           · rw [abs_mul, abs_of_nonneg (hpos k (by omega))]
             exact mul_le_mul_of_nonneg_left (hg _ le_rfl) (hpos k (by omega))
           · apply Finset.sum_le_sum
             intro j hj
             have hj' := Finset.mem_range.mp hj
             have h := hdec j (by omega)
             rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
             exact mul_le_mul_of_nonneg_left (hg (j+1) (by omega)) (sub_nonneg.mpr h)
         _ = B*W 0 := by rw [←Finset.sum_mul, Finset.sum_range_sub']; ring

/-- Weighted count with its exact periodic mean.  Hypotheses on `W` are
local to the tested interval. -/
theorem weighted_period {F W : ℕ → ℝ} {P a b : ℕ} (hP : 0 < P)
    (hper : Function.Periodic F P) (h0 : ∀ j, 0 ≤ F j)
    (hpos : 0 ≤ W a) (hW : ∀ j ∈ Ico a b, 0 ≤ W j)
    (hdec : ∀ j, a ≤ j → j+1 < b → W (j+1) ≤ W j) :
    let R := ∑ j ∈ range P, F j
    |(∑ j ∈ Ico a b, W j * F j) - (R/P)*∑ j ∈ Ico a b, W j| ≤ R * W a := by
  intro R
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ h0 j
  have h := weighted_bound (g := fun j ↦ F (a+j) - R/P) (W := fun j ↦ W (a+j))
      (m := b-a) hR (fun k _ ↦ prefix_discrepancy hP hper h0 a k)
      (fun j hj ↦ hW (a+j) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      (fun j hj ↦ by simpa only [Nat.add_assoc] using hdec (a+j) (by omega) (by omega))
  have hc : |∑ j ∈ range (b-a), W (a+j) * (F (a+j) - R/P)| ≤ R * W a := by
    apply le_trans h
    split_ifs with hempty
    · exact mul_le_mul_of_nonneg_left hpos hR
    · simp
  convert hc using 1
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If one complete period has mass `P(1±ε)`, its weighted count approximates
the archimedean baseline on *every interval*, with one endpoint error. -/
theorem weighted_period_approx {F W : ℕ → ℝ} {P a b : ℕ} {ε : ℝ} (hP : 0 < P)
    (hper : Function.Periodic F P) (h0 : ∀ j, 0 ≤ F j)
    (hpos : 0 ≤ W a) (hW : ∀ j ∈ Ico a b, 0 ≤ W j)
    (hdec : ∀ j, a ≤ j → j+1 < b → W (j+1) ≤ W j)
    (hmass : |(∑ j ∈ range P, F j)/(P:ℝ) - 1| ≤ ε) :
    |(∑ j ∈ Ico a b, W j*F j) - ∑ j ∈ Ico a b, W j| ≤
       ε * ∑ j ∈ Ico a b, W j + ((1+ε)*P)*W a := by
  let R := ∑ j ∈ range P, F j
  let S := ∑ j ∈ Ico a b, W j
  let T := ∑ j ∈ Ico a b, W j * F j
  have hR : |R/(P:ℝ)-1| ≤ ε := hmass
  have hs : 0 ≤ S := Finset.sum_nonneg hW
  have hp : 0 < (P:ℝ) := by exact_mod_cast hP
  have h := weighted_period hP hper h0 hpos hW hdec
  change |T - (R/P)*S| ≤ R*W a at h
  have h2 := mul_le_mul_of_nonneg_right hR hs
  rw [← abs_of_nonneg hs, ← abs_mul] at h2
  have h3 : R ≤ (1+ε)*P := by
    apply (div_le_iff₀ hp).mp
    linarith [(abs_le.mp hR).2]
  change |T-S| ≤ ε*S + ((1+ε)*P)*W a
  calc |T-S| = |(T - (R/P)*S) + (R/P-1)*S| := by ring_nf
       _ ≤ |T - (R/P)*S| + |(R/P-1)*S| := abs_add_le _ _
       _ ≤ ε*S + ((1+ε)*P)*W a := by
         rw [abs_of_nonneg hs] at h2
         linarith [mul_le_mul_of_nonneg_right h3 hpos]

/-- Upper bound version, in particular for the portion of the mask with
bad tags (its one-period mean need only be bounded above, not below). -/
theorem weighted_period_upper {F W : ℕ → ℝ} {P a b : ℕ} {δ : ℝ} (hP : 0 < P)
    (hper : Function.Periodic F P) (h0 : ∀ j, 0 ≤ F j)
    (hpos : 0 ≤ W a) (hW : ∀ j ∈ Ico a b, 0 ≤ W j)
    (hdec : ∀ j, a ≤ j → j+1 < b → W (j+1) ≤ W j)
    (hmass : (∑ j ∈ range P, F j)/(P:ℝ) ≤ δ) :
    ∑ j ∈ Ico a b, W j*F j ≤ δ*((∑ j ∈ Ico a b, W j) + P*W a) := by
  have h := (abs_le.mp (weighted_period hP hper h0 hpos hW hdec)).2
  have h1 := mul_le_mul_of_nonneg_right hmass (Finset.sum_nonneg hW)
  have h2 := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (show 0 < (P:ℝ) by exact_mod_cast hP)).mp hmass) hpos
  linarith only [h,h1,h2,show (δ*P)*W a = δ*(P*W a) by ring]

/-- Sum of the deterministic mean approximations over a finite family of
epoch intersections.  Each interval uses its own normalized periodic mask.
`U` is the actual rounded/binwise probability, after dividing out the
common logarithm.  No positivity of `U` is required here. -/
theorem rows_approx {I : Type*} (T : Finset I) (L H P : I → ℕ) (W : ℕ → ℝ)
    (F U : I → ℕ → ℝ) {ε η : ℝ} (hη : 0 ≤ η)
    (hW : ∀ j, 0 ≤ W j) (hP : ∀ i ∈ T, 0 < P i)
    (hper : ∀ i ∈ T, Function.Periodic (F i) (P i)) (hF : ∀ i ∈ T, ∀ j, 0 ≤ F i j)
    (hdec : ∀ i ∈ T, ∀ j, L i ≤ j → j+1 < H i → W (j+1) ≤ W j)
    (hmass : ∀ i ∈ T, |(∑ j ∈ range (P i), F i j)/(P i:ℝ) - 1| ≤ ε)
    (hround : ∀ i ∈ T, ∀ j ∈ Ico (L i) (H i),
      |U i j - W j*F i j| ≤ η*(W j*F i j)) :
    let B := ∑ i ∈ T, ∑ j ∈ Ico (L i) (H i), W j
    let E := ∑ i ∈ T, (P i:ℝ)*W (L i)
    |(∑ i ∈ T, ∑ j ∈ Ico (L i) (H i), U i j) - B| ≤
        (ε+η*(1+ε))*B + (1+η)*(1+ε)*E := by
  intro B E
  let Z := ∑ i ∈ T, ∑ j ∈ Ico (L i) (H i), W j*F i j
  let Y := ∑ i ∈ T, ∑ j ∈ Ico (L i) (H i), U i j
  have h1 : |Z-B| ≤ ε*B+(1+ε)*E := by
    dsimp [B,E,Z]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply Finset.sum_le_sum
    intro i hi
    simpa only [← Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc] using
      weighted_period_approx (hP i hi) (hper i hi) (hF i hi) (hW _) (fun j _ ↦ hW j)
        (hdec i hi) (hmass i hi)
  have h2 : |Y-Z| ≤ η*Z := by
    dsimp [Y,Z]
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    apply Finset.sum_le_sum
    intro i hi
    apply le_trans (Finset.abs_sum_le_sum_abs ..)
    exact Finset.sum_le_sum (hround i hi)
  change |Y-B| ≤ _
  have h3 : Z ≤ B+(ε*B + (1+ε)*E) := by linarith [(abs_le.mp h1).2]
  calc |Y-B| ≤ |Y-Z| + |Z-B| := abs_sub_le _ _ _
       _ ≤ η*Z + (ε*B+(1+ε)*E) := add_le_add h2 h1
       _ ≤ η*(B+(ε*B+(1+ε)*E)) + (ε*B+(1+ε)*E) := by gcongr
       _ = _ := by ring

/-- An upper-tail version for a submask. A small one-period proportion `δ`
remains small after summing over all compatible epoch intersections. -/
theorem rows_upper {I : Type*} (T : Finset I) (L H P : I → ℕ) (W : ℕ → ℝ)
    (F U : I → ℕ → ℝ) {δ C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ j, 0 ≤ W j) (hP : ∀ i ∈ T, 0 < P i)
    (hper : ∀ i ∈ T, Function.Periodic (F i) (P i)) (hF : ∀ i ∈ T, ∀ j, 0 ≤ F i j)
    (hdec : ∀ i ∈ T, ∀ j, L i ≤ j → j+1 < H i → W (j+1) ≤ W j)
    (hmass : ∀ i ∈ T, (∑ j ∈ range (P i), F i j)/(P i:ℝ) ≤ δ)
    (hround : ∀ i ∈ T, ∀ j ∈ Ico (L i) (H i), U i j ≤ C*(W j*F i j)) :
    ∑ i ∈ T, ∑ j ∈ Ico (L i) (H i), U i j ≤ C*δ*
      ((∑ i ∈ T, ∑ j ∈ Ico (L i) (H i), W j) + (∑ i ∈ T, (P i:ℝ)*W (L i))) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply le_trans (Finset.sum_le_sum (hround i hi))
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (weighted_period_upper (hP i hi) (hper i hi) (hF i hi) (hW _) (fun j _ ↦ hW j)
      (hdec i hi) (hmass i hi)) hC

end Erdos66.NearMean
