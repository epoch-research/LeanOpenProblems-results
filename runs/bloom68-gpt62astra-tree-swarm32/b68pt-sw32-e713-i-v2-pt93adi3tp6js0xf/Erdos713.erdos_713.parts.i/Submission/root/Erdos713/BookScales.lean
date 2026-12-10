import FormalConjecturesUtil

/-! # Cutoffs for the book-stability parameters

The tolerance is fixed before the book size is chosen. The final lower
cutoff on the size of the plane is allowed to depend on the book size.
-/

namespace Lac713

/-- The book-count and plane-order bounds used after deletion of heavy edges.
`L` is explicit in this bundle to allow subsequent statements to use the
threshold `L` without expanding `t^3`. -/
structure BookScaleBounds (M t b L : ℕ) (ε ν : ℝ) : Prop where
  pos_t : 0 < t
  cube : L = t^3
  round_le : ∀ r : ℕ, (r : ℝ) ≤ (2+ν) * t → r ≤ b
  upper : (b : ℝ) ≤ (2 + 2*ν) * t
  hall : 2*(b+1)+2 ≤ L
  budget : (b:ℝ) + 2 ≤ 2*(1+ε)*t
  lost : (b:ℝ) / L ≤ ε / 2
  planes : ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → M ≤ q ∧ 2*L ≤ t*q ∧
    1 + 2*(b:ℝ) + (2*(b:ℝ) + 2*(b:ℝ)*L)*L ≤ ε/2 * Real.sqrt ((t:ℝ)*q)

/-- Generic cutoff, with `ν=ε/2`. -/
theorem book_scales_of_tolerance (M : ℕ) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      BookScaleBounds M t ⌊(2+ε/2)*t⌋₊ (t^3) ε (ε/2) := by
  obtain ⟨T₀,hT₀⟩ := exists_nat_gt (6/ε)
  refine ⟨max T₀ 3, ?_⟩
  intro t ht
  have ht₀ : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht₃ : 3 ≤ t := (le_max_right _ _).trans ht
  have ht' : (3:ℝ) ≤ t := by exact_mod_cast ht₃
  have ht₁ : (1:ℝ) ≤ t := by linarith
  have ht₆ : 6 ≤ ε*(t:ℝ) := by
    have hh : 6/ε ≤ (t:ℝ) := hT₀.le.trans (Nat.cast_le.mpr ht₀)
    simpa [mul_comm] using (div_le_iff₀ he).mp hh
  let b : ℕ := ⌊(2+ε/2)*t⌋₊
  have hf : (b:ℝ) ≤ (2+ε/2)*t := Nat.floor_le (by positivity)
  have hb : (b:ℝ) ≤ 3*t := hf.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hcub : t^3 ≥ 9*(t:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (add_nonneg (Nat.cast_nonneg (α:=ℝ) t) (by norm_num : (0:ℝ)≤3)),
      mul_nonneg (sub_nonneg.mpr ht') (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) (add_nonneg (Nat.cast_nonneg (α:=ℝ) t) (by norm_num : (0:ℝ)≤3)))]
  refine { pos_t := by omega, cube := rfl, round_le := fun _ h => Nat.le_floor h,
           upper := ?_, hall := ?_, budget := ?_, lost := ?_, planes := ?_ }
  · exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · have hh : 2*((b:ℝ)+1)+2 ≤ (t:ℝ)^3 := by linarith
    exact_mod_cast hh
  · dsimp only [b] at hf
    linarith
  · change (b:ℝ) / ((t^3 : ℕ):ℝ) ≤ ε / 2
    push_cast
    apply (div_le_iff₀ (by positivity : 0 < (t:ℝ)^3)).mpr
    have h₁ : (t:ℝ) ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (Nat.cast_nonneg (α:=ℝ) t)]
    have h₂ := mul_le_mul_of_nonneg_right ht₆ (sq_nonneg (t:ℝ))
    nlinarith
  · let C : ℝ := 1 + 2*(b:ℝ) + (2*(b:ℝ)+2*(b:ℝ)*(t:ℝ)^3)*(t:ℝ)^3
    obtain ⟨Q₀,hQ₀⟩ := exists_nat_gt ((C/(ε/2))^2)
    refine ⟨max M (max Q₀ (2*(t^3))), ?_⟩
    intro q hq
    obtain ⟨hMq,hq'⟩ := max_le_iff.mp hq
    obtain ⟨hQq,hLq⟩ := max_le_iff.mp hq'
    refine ⟨hMq, hLq.trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
    have htr : (q:ℝ) ≤ (t:ℝ)*q := by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (Nat.cast_nonneg (α:=ℝ) q)]
    have hsq := Real.le_sqrt_of_sq_le (hQ₀.le.trans ((Nat.cast_le.mpr hQq).trans htr))
    have hC : C ≤ ε/2 * Real.sqrt ((t:ℝ)*q) := by
      simpa [mul_comm] using (div_le_iff₀ (half_pos he)).mp hsq
    simpa [C,b] using hC

/-- The cutoff specialized to `e=1/M`, `ε=e^200`. In particular the tolerance
`ν` is chosen before *all* sufficiently large `t`, including on any prescribed
infinite congruence class. -/
theorem book_scales (M : ℕ) (hM : 1 ≤ M) :
    ∃ ν : ℝ, 0 < ν ∧ ν = ((M:ℝ)⁻¹)^200/2 ∧ ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      BookScaleBounds M t ⌊(2+ν)*t⌋₊ (t^3) (((M:ℝ)⁻¹)^200) ν := by
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hM'' : (0:ℝ) < M := by linarith
  let ε : ℝ := ((M:ℝ)⁻¹)^200
  have he : 0 < ε := by dsimp [ε]; positivity
  have he' : ε ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hM''.le) (inv_le_one_of_one_le₀ hM')
  exact ⟨ε/2,half_pos he,rfl,book_scales_of_tolerance M he he'⟩

end Lac713
