import Mathlib

/-!
An exact finite Fourier calculation for the structured dual kernels appearing
in the number-field approach to Erdős 975.  No asymptotic claim is made.
-/

namespace Erdos975FiniteFourier975

variable {F J : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A finite superposition of additive characters. -/
noncomputable def characterKernel (s : Finset J) (freq : J → F)
    (coeff : J → ℂ) (ψ : AddChar F ℂ) (x : F) : ℂ :=
  ∑ j ∈ s, coeff j * ψ (x * freq j)

/-- The Fourier transform is supported precisely on the chosen frequencies,
    with repeated frequencies adding their coefficients. -/
theorem fourier_characterKernel (s : Finset J) (freq : J → F)
    (coeff : J → ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h : F) :
    (∑ x : F, characterKernel s freq coeff ψ x * ψ (-(x * h))) =
      ∑ j ∈ s, if freq j = h then (Fintype.card F : ℂ) * coeff j else 0 := by
  classical
  unfold characterKernel
  calc
    (∑ x : F, (∑ j ∈ s, coeff j * ψ (x * freq j)) * ψ (-(x * h))) =
        ∑ x : F, ∑ j ∈ s, coeff j * ψ (x * (freq j - h)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          rw [mul_assoc, ← ψ.map_add_eq_mul]
          have harg : x * freq j + -(x * h) = x * (freq j - h) := by ring
          rw [harg]
    _ = ∑ j ∈ s, coeff j * ∑ x : F, ψ (x * (freq j - h)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
    _ = ∑ j ∈ s, if freq j = h then (Fintype.card F : ℂ) * coeff j else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [AddChar.sum_mulShift (freq j - h) hψ]
          by_cases heq : freq j = h <;> simp [heq, sub_eq_zero, mul_comm]

/-- A selected frequency survives with full normalized multiplier; this is
    an exact finite obstruction to a generic strict spectral contraction. -/
theorem selected_frequency_full_multiplier (s : Finset J) (freq : J → F)
    (coeff : J → ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hfreq : Set.InjOn freq (s : Set J)) {j₀ : J} (hj₀ : j₀ ∈ s) :
    (∑ x : F, characterKernel s freq coeff ψ x * ψ (-(x * freq j₀))) =
      (Fintype.card F : ℂ) * coeff j₀ := by
  classical
  rw [fourier_characterKernel s freq coeff ψ hψ]
  calc
    _ = if freq j₀ = freq j₀ then (Fintype.card F : ℂ) * coeff j₀ else 0 := by
      apply Finset.sum_eq_single_of_mem j₀ hj₀
      intro j hj hne
      have hh : freq j ≠ freq j₀ := by
        intro heq
        apply hne
        exact hfreq hj hj₀ heq
      simp [hh]
    _ = (Fintype.card F : ℂ) * coeff j₀ := by simp

/-- The zero Fourier mode vanishes when none of the chosen frequencies is zero. -/
theorem zero_frequency_vanishes (s : Finset J) (freq : J → F)
    (coeff : J → ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hzero : ∀ j ∈ s, freq j ≠ 0) :
    ∑ x : F, characterKernel s freq coeff ψ x = 0 := by
  classical
  have h := fourier_characterKernel s freq coeff ψ hψ 0
  have hs : (∑ j ∈ s, if freq j = 0 then (Fintype.card F : ℂ) * coeff j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [hzero j hj]
  simpa [hs] using h

/-- Inverse-frequency kernel.  With `s` the nonzero trace-zero plane,
    this is the finite-field kernel in the cubic Voronoi calculation. -/
noncomputable def reciprocalKernel (s : Finset F) (a : F)
    (ψ : AddChar F ℂ) (x : F) : ℂ :=
  characterKernel s (fun l => -l⁻¹) (fun l => ψ (a * l)) ψ x

/-- Each selected inverse frequency is an exact full-size Fourier mode. -/
theorem reciprocalKernel_selected (s : Finset F) (a : F)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) {l₀ : F} (hl₀ : l₀ ∈ s) :
    (∑ x : F, reciprocalKernel s a ψ x * ψ (x / l₀)) =
      (Fintype.card F : ℂ) * ψ (a * l₀) := by
  classical
  have hinj : Set.InjOn (fun l : F => -l⁻¹) (s : Set F) := by
    intro x hx y hy h
    apply inv_injective
    have hh := congrArg Neg.neg h
    simpa only [neg_neg] using hh
  have h := selected_frequency_full_multiplier s (fun l : F => -l⁻¹)
      (fun l => ψ (a * l)) ψ hψ hinj hl₀
  simpa only [reciprocalKernel, mul_neg, neg_neg, div_eq_mul_inv] using h

/-- After normalization, a selected reciprocal mode has norm one. -/
theorem reciprocalKernel_normalized_mode_norm (s : Finset F) (a : F)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) {l₀ : F} (hl₀ : l₀ ∈ s) :
    ‖(Fintype.card F : ℂ)⁻¹ *
      (∑ x : F, reciprocalKernel s a ψ x * ψ (x / l₀))‖ = 1 := by
  rw [reciprocalKernel_selected s a ψ hψ hl₀]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul, ψ.norm_apply]

/-- There is no zero mode when the reciprocal set excludes zero. -/
theorem reciprocalKernel_zero_mode (s : Finset F) (a : F)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hs : ∀ l ∈ s, l ≠ 0) :
    ∑ x : F, reciprocalKernel s a ψ x = 0 := by
  apply zero_frequency_vanishes s (fun l : F => -l⁻¹) (fun l => ψ (a * l)) ψ hψ
  intro l hl
  exact neg_ne_zero.mpr (inv_ne_zero (hs l hl))

omit [DecidableEq F] in
/-- Conjugating the kernel reverses every additive frequency. -/
theorem reciprocalKernel_conj (s : Finset F) (a : F) (ψ : AddChar F ℂ) (x : F) :
    (starRingEnd ℂ) (reciprocalKernel s a ψ x) =
      ∑ l ∈ s, ψ (-(a * l)) * ψ (x / l) := by
  classical
  simp only [reciprocalKernel, characterKernel, map_sum, map_mul,
    ← ψ.inv_apply_eq_conj, ← ψ.map_neg_eq_inv]
  apply Finset.sum_congr rfl
  intro l hl
  congr 2
  simp [div_eq_mul_inv]

/-- Exact Plancherel mass of every finite reciprocal kernel. -/
theorem reciprocalKernel_second_moment (s : Finset F) (a : F)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    (∑ x : F, reciprocalKernel s a ψ x * (starRingEnd ℂ) (reciprocalKernel s a ψ x)) =
      (Fintype.card F : ℂ) * (s.card : ℂ) := by
  classical
  calc
    _ = ∑ x : F, ∑ l ∈ s,
        ψ (-(a * l)) * (reciprocalKernel s a ψ x * ψ (x / l)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [reciprocalKernel_conj, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l hl
          ring
    _ = ∑ l ∈ s, ψ (-(a * l)) *
        (∑ x : F, reciprocalKernel s a ψ x * ψ (x / l)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l hl
          rw [Finset.mul_sum]
    _ = ∑ _l ∈ s, (Fintype.card F : ℂ) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [reciprocalKernel_selected s a ψ hψ hl]
          have hchar : ψ (-(a * l)) * ψ (a * l) = 1 := by
            rw [← ψ.map_add_eq_mul]
            simp
          calc
            _ = (Fintype.card F : ℂ) * (ψ (-(a * l)) * ψ (a * l)) := by ring
            _ = _ := by rw [hchar, mul_one]
    _ = _ := by simp [mul_comm]

/-- The corresponding real squared-norm identity. -/
theorem reciprocalKernel_second_moment_real (s : Finset F) (a : F)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    (∑ x : F, ‖reciprocalKernel s a ψ x‖ ^ 2) =
      (Fintype.card F : ℝ) * s.card := by
  simp only [Complex.sq_norm]
  apply Complex.ofReal_injective
  push_cast
  simpa only [← Complex.mul_conj] using
    reciprocalKernel_second_moment s a ψ hψ

#print axioms fourier_characterKernel
#print axioms selected_frequency_full_multiplier
#print axioms zero_frequency_vanishes
#print axioms reciprocalKernel_selected
#print axioms reciprocalKernel_normalized_mode_norm
#print axioms reciprocalKernel_zero_mode
#print axioms reciprocalKernel_conj
#print axioms reciprocalKernel_second_moment
#print axioms reciprocalKernel_second_moment_real

end Erdos975FiniteFourier975
