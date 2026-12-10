import Submission.Proof.Work25.PoissonRow

/-! Pooled finite truncation on an arbitrary rectangle of marked moduli. -/
namespace Erdos970.Work25
open Finset
open scoped BigOperators FourierTransform SchwartzMap
noncomputable section

/-- Fourier phase in the notation of the arithmetic phase split. -/
lemma rowMode_eq_fourierChar (W : 𝓢(ℝ, ℂ)) (t x : ℝ) (h : ℤ) :
    rowMode W t x h = (t • W ((h:ℝ)*t)) * (Real.fourierChar ((h:ℝ)*x) : ℂ) := by
  rw [rowMode, Complex.real_smul, Real.fourierChar_apply]

/-- The unnormalized, dyad-uniform frequency band. -/
def rowModes (U t₀ : ℝ) : Finset ℤ := Finset.Icc (-⌊U/t₀⌋) ⌊U/t₀⌋

lemma mem_rowModes {U t₀ : ℝ} {h : ℤ} (ht : 0 < t₀) :
    h ∈ rowModes U t₀ ↔ |(h:ℝ)| *t₀ ≤ U := by
  rw [rowModes, mem_Icc, ← le_div_iff₀ ht, abs_le]
  constructor
  · rintro ⟨a,b⟩
    have c : (-h:ℤ) ≤ ⌊U/t₀⌋ := by omega
    have h' := Int.le_floor.mp c
    simp only [Int.cast_neg] at h'
    exact ⟨by linarith, Int.le_floor.mp b⟩
  · rintro ⟨a,b⟩
    have c : (-h:ℤ) ≤ ⌊U/t₀⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr b⟩

lemma zero_mem_rowModes {U t₀ : ℝ} (hU : 0 ≤ U) (ht : 0 < t₀) : 0 ∈ rowModes U t₀ := by
  exact (mem_rowModes ht).mpr (by simpa using hU)

/-- Pooled Poisson estimate over arbitrary finite packet axes. The caller may use different
bilinear estimates/phase factorizations at each `h`; no CRT input is assumed here. -/
theorem pooled_row_modes {ι κ : Type*} (W : 𝓢(ℝ, ℂ)) (P : Finset ι) (Q : Finset κ)
    (t x : ι → κ → ℝ) (z : ι → κ → ℂ) (j : ℕ) {U t₀ : ℝ}
    (hU : 0 ≤ U) (ht₀ : 0 < t₀)
    (ht : ∀ p ∈ P, ∀ q ∈ Q, t₀ ≤ 4*t p q)
    (hz : ∀ p ∈ P, ∀ q ∈ Q, ‖z p q‖ ≤ 1)
    (B : ℤ → ℝ) (hB : ∀ h ∈ (rowModes U t₀).erase 0,
      ‖∑ p ∈ P, ∑ q ∈ Q, z p q * rowMode (𝓕 W) (t p q) (x p q) h‖ ≤ B h) :
    ‖∑ p ∈ P, ∑ q ∈ Q, z p q * ((∑' n : ℤ, W ((x p q+n)/t p q)) - (t p q:ℂ)*(𝓕 W) 0)‖ ≤
      (P.card:ℝ)*Q.card*(2*rowBound (𝓕 W) (j+2)/(1+U/4)^j) +
        ∑ h ∈ (rowModes U t₀).erase 0, B h := by
  classical
  set S := rowModes U t₀
  let g := fun p q ↦ rowMode (𝓕 W) (t p q) (x p q)
  let r := fun p q ↦ (∑' n : ℤ, W ((x p q+n)/t p q)) - ∑ h ∈ S, g p q h
  let C := 2*rowBound (𝓕 W) (j+2)/(1+U/4)^j
  have h0 : 0 ∈ S := zero_mem_rowModes hU ht₀
  have hr (p) (hp : p∈P) (q) (hq : q∈Q) : ‖r p q‖ ≤ C := by
    have ht' := ht p hp q hq
    refine row_truncated W (by linarith) (by positivity) _ _ _ h0 (fun h hh ↦ ?_)
    have h' : U < |(h:ℝ)| *t₀ := lt_of_not_ge (fun a ↦ hh ((mem_rowModes ht₀).mpr a))
    have h'' := mul_le_mul_of_nonneg_left ht' (abs_nonneg (h:ℝ))
    linarith
  have eqn (p) (q) : z p q * ((∑' n : ℤ, W ((x p q+n)/t p q)) - (t p q:ℂ)*(𝓕 W) 0) =
      z p q * r p q + ∑ h ∈ S.erase 0, z p q * g p q h := by
    dsimp only [r]
    rw [← mul_sum, ← mul_add, ← sum_erase_add S _ h0, ← rowMode_zero (𝓕 W) (t p q) (x p q)]
    dsimp only [g]
    ring
  have boundR : ‖∑ p ∈ P, ∑ q ∈ Q, z p q * r p q‖ ≤ P.card*Q.card*C := calc
    _ ≤ ∑ p ∈ P, ‖∑ q ∈ Q, z p q * r p q‖ := norm_sum_le ..
    _ ≤ ∑ _p ∈ P, ∑ _q ∈ Q, C := by
      apply sum_le_sum; intro p hp
      apply le_trans (norm_sum_le ..)
      apply sum_le_sum; intro q hq
      calc
        _ = ‖z p q‖*‖r p q‖ := norm_mul ..
        _ ≤ 1*C := mul_le_mul (hz p hp q hq) (hr p hp q hq) (norm_nonneg _) zero_le_one
        _ = C := one_mul _
    _ = _ := by simp; ring
  have hsum (p) : ∑ q ∈ Q, ∑ h ∈ S.erase 0, z p q * g p q h =
      ∑ h ∈ S.erase 0, ∑ q ∈ Q, z p q * g p q h := sum_comm
  simp_rw [eqn, sum_add_distrib, hsum]
  rw [sum_comm (s:=P) (t:=S.erase 0)]
  exact (norm_add_le ..).trans (add_le_add boundR ((norm_sum_le ..).trans (sum_le_sum hB)))

/-- The cost of summing the absolute `1/|h|` amplitudes up to a common frequency bound. -/
theorem int_frequency_harmonic {S : Finset ℤ} {Y : ℝ} (hY : 1 ≤ Y)
    (hS : ∀ h ∈ S, |(h:ℝ)| ≤ Y) : ∑ h ∈ S, |(h:ℝ)|⁻¹ ≤ 2*(1+Real.log Y) := by
  let N := ⌊Y⌋₊
  let J := Finset.Icc 1 N
  let P : Finset ℤ := J.image (fun n : ℕ ↦ (n:ℤ))
  let Q : Finset ℤ := J.image (fun n : ℕ ↦ -(n:ℤ))
  have hpQ : Disjoint P Q := by
    refine disjoint_left.mpr (fun h hP hQ ↦ ?_)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hP
    obtain ⟨b,hb,he⟩ := mem_image.mp hQ
    have ha1 := (mem_Icc.mp ha).1
    omega
  have inc : S.erase 0 ⊆ P ∪ Q := by
    intro h hh
    obtain ⟨hn,hs⟩ := mem_erase.mp hh
    have hmax : h.natAbs ≤ N := by
      apply Nat.le_floor
      simpa [Nat.cast_natAbs] using hS h hs
    have hj : h.natAbs ∈ J := mem_Icc.mpr ⟨by omega, hmax⟩
    rw [mem_union]
    by_cases hh0 : 0 ≤ h
    · left; exact mem_image.mpr ⟨h.natAbs, hj, by omega⟩
    · right; exact mem_image.mpr ⟨h.natAbs, hj, by omega⟩
  have hsum : ∑ h ∈ S, |(h:ℝ)|⁻¹ = ∑ h ∈ S.erase 0, |(h:ℝ)|⁻¹ := by
    by_cases hz : 0 ∈ S
    · simpa using (sum_erase_add S (fun h : ℤ ↦ |(h:ℝ)|⁻¹) hz).symm
    · rw [erase_eq_of_notMem hz]
  have hNat : ∑ n ∈ J, (n:ℝ)⁻¹ ≤ 1+Real.log Y := by
    simpa only [N,J,harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_floor_le_one_add_log Y hY
  have hP : ∑ h ∈ P, |(h:ℝ)|⁻¹ = ∑ n ∈ J, (n:ℝ)⁻¹ := by
    change ∑ h ∈ J.image _, _ = _
    rw [sum_image (by intro a ha b hb he; exact Int.natCast_inj.mp he)]
    simp
  have hQ : ∑ h ∈ Q, |(h:ℝ)|⁻¹ = ∑ n ∈ J, (n:ℝ)⁻¹ := by
    change ∑ h ∈ J.image _, _ = _
    rw [sum_image (by intro a ha b hb he; simpa using he)]
    simp
  rw [hsum]
  calc
    _ ≤ ∑ h ∈ P ∪ Q, |(h:ℝ)|⁻¹ := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ ↦ by positivity)
    _ = _ := sum_union hpQ
    _ ≤ 2*(1+Real.log Y) := by rw [hP,hQ]; linarith

end
end Erdos970.Work25
