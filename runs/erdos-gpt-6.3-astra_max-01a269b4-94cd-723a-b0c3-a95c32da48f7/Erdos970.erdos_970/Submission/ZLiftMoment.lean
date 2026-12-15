import Submission.ZLiftBase

/-! # The size of one certificate

Normalize the sampled Fourier expansion by `T^(2*a+3)`. This absorbs both
the size of the test and the factor 2 in `FDisc`. A response of absolute
value at least `1/T^3` contributes at least `1/T^((2*a+6)*n)` to the moment
of the normalized expansion.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.Lift
open Finset

/-- Coefficients for one modulus. The zero case ensures that denominators
which are not units mod `p` never contribute to the moment. -/
private theorem coeff (hf : FDisc) (a : ℕ) {T P : ℝ} (hT : 2 ≤ T) (x : ℝ) (t : ℤ)
    {p m : ℕ} (hp : p ∈ block P) (hm : 0 < m) {v w : ℝ} (hv : 0 ≤ v)
    (hw : |w| ≤ T^(2*a+2) ∧ (p ∣ m → w = 0)) :
    ∃ z : ℤ → ℂ, (∀ h : ℤ, ‖z h‖ ≤ v / (h.natAbs:ℝ) ∧ (p ∣ m → z h = 0)) ∧
      ∀ b ∈ range p,
        (∑ h ∈ (Icc (-(⌊2*P⌋₊:ℤ)) (⌊2*P⌋₊:ℤ)).erase 0, z h * ph p b (m,h)) =
          ((v * (w * disc x t m p b) / T^(2*a+3) : ℝ) : ℂ) := by
  have hT0 : 0 < T := by linarith
  by_cases hpm : p ∣ m
  · refine ⟨fun _ ↦ 0, fun h ↦ ⟨?_, fun _ ↦ rfl⟩, ?_⟩
    · rw [norm_zero]
      exact div_nonneg hv (Nat.cast_nonneg _)
    · simp [hw.2 hpm]
  obtain ⟨e, he, heq⟩ := (hf x t m p (mem_pr.mp hp).1 hm hpm).2 P hp
  let f := v * w / T^(2*a+3)
  have hfsize : |f| * 2 ≤ v := by
    dsimp only [f]
    rw [abs_div, abs_mul, abs_of_nonneg hv, abs_of_pos (show 0 < T^(2*a+3) by positivity),
      div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hv
    calc
      |w| * 2 ≤ T^(2*a+2) * T := mul_le_mul hw.1 hT (by norm_num) (by positivity)
      _ = T^(2*a+3) := (pow_succ T (2*a+2)).symm
  refine ⟨fun h ↦ (f:ℂ) * e h, ?_, ?_⟩
  · intro h
    refine ⟨?_, fun hdiv ↦ (hpm hdiv).elim⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |f| * (2 / (h.natAbs:ℝ)) := mul_le_mul_of_nonneg_left (he h) (abs_nonneg _)
      _ = |f| * 2 / (h.natAbs:ℝ) := (mul_div_assoc ..).symm
      _ ≤ _ := div_le_div_of_nonneg_right hfsize (Nat.cast_nonneg _)
  · intro b hb
    have hfac : v * (w * disc x t m p b) / T^(2*a+3) = f * disc x t m p b := by
      rw [← mul_assoc, mul_div_right_comm]
    rw [hfac, Complex.ofReal_mul, heq b (mem_range.mp hb), mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Choose the coefficients independently of `b` and gather the expansions
into a single sum over the product of the moduli and the frequencies. -/
private theorem expansion (hf : FDisc) {a : ℕ} {T P : ℝ} (hT : 2 ≤ T)
    {S : Finset ℕ} (hS : ∀ m ∈ S, 0 < m) {w : ℕ → ℕ → ℝ} (hw : HTest a T P S w)
    {v : ℕ → ℝ} (hv : Sparse T S v) (x : ℝ) (t : ℤ) :
    ∃ z : ℕ → (ℕ × ℤ) → ℂ,
      (∀ p ∈ block P, ∀ i ∈ terms S P, ‖z p i‖ ≤ wt v i ∧ (p ∣ i.1 → z p i = 0)) ∧
      ∀ p ∈ block P, ∀ b ∈ range p, (∑ i ∈ terms S P, z p i * ph p b i) =
        ((resp x t S w v p b / T^(2*a+3) : ℝ) : ℂ) := by
  classical
  have aux := fun p (hp : p ∈ block P) m (hm : m ∈ S) ↦
    coeff hf a hT x t hp (hS m hm) (hv.1 m hm) (hw p hp m hm)
  choose! z hz heq using aux
  refine ⟨fun p i ↦ z p i.1 i.2, ?_, ?_⟩
  · intro p hp i hi
    exact hz p hp i.1 (mem_product.mp hi).1 i.2
  · intro p hp b hb
    rw [terms, sum_product, resp, sum_div, Complex.ofReal_sum]
    exact sum_congr rfl fun m hm ↦ heq p hp m hm b hb

/-- Count qualifying pairs using a majorant `M * G` of the indicator on
the tested classes. -/
private theorem cert_count {T P x : ℝ} {S : Finset ℕ} {w : ℕ → ℕ → ℝ}
    {v : ℕ → ℝ} {t : ℤ} {G : ℕ → ℕ → ℝ} {M : ℝ}
    (hG : ∀ p b, 0 ≤ G p b) (hM : 0 ≤ M)
    (hlarge : ∀ p ∈ block P, ∀ b ∈ range p, 1/T^3 ≤ |resp x t S w v p b| →
      1 ≤ G p b * M) :
    ((cert T P x S w v t).card:ℝ) ≤ (∑ p ∈ block P, ∑ b ∈ range p, G p b) * M := by
  unfold cert
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum, sum_mul]
  refine sum_le_sum fun p hp ↦ (Nat.cast_le.mpr card_image_le).trans ?_
  let B := (range p).filter fun b ↦ 1/T^3 ≤ |resp x t S w v p b|
  calc
    (B.card:ℝ) = ∑ _ ∈ B, (1:ℝ) := by simp
    _ ≤ (∑ b ∈ B, G p b) * M := by
      rw [sum_mul]
      exact sum_le_sum fun b hb ↦ hlarge p hp b (mem_filter.mp hb).1 (mem_filter.mp hb).2
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun b _ _ ↦ hG p b)) hM

/-- Apply the moment bound at a fixed translation. Its reality hypothesis
holds because the normalized sum is exactly a real response. -/
theorem card_cert (hf : FDisc) (n : ℕ) {a : ℕ} {T P : ℝ} (hT : 2 ≤ T) (hP : 1 < P)
    {S : Finset ℕ} (hS : ∀ m ∈ S, 0 < m) {w : ℕ → ℕ → ℝ} (hw : HTest a T P S w)
    {v : ℕ → ℝ} (hv : Sparse T S v)
    (hm : ∀ z : ℕ → (ℕ × ℤ) → ℂ,
      (∀ p ∈ block P, ∀ i ∈ terms S P, ‖z p i‖ ≤ wt v i ∧ (p ∣ i.1 → z p i = 0)) →
      (∀ p ∈ block P, ∀ b ∈ range p, (∑ i ∈ terms S P, z p i * ph p b i).im = 0) →
        ∑ p ∈ block P, ∑ b ∈ range p, ‖∑ i ∈ terms S P, z p i * ph p b i‖^n ≤
          P * T^(8*n))
    (x : ℝ) (t : ℤ) :
    ((cert T P x S w v t).card:ℝ) ≤ P * T^((2*a+16)*n) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨z, hz, heq⟩ := expansion hf hT hS hw hv x t
  let G := fun p b ↦ ‖∑ i ∈ terms S P, z p i * ph p b i‖^n
  have hmoment : ∑ p ∈ block P, ∑ b ∈ range p, G p b ≤ P * T^(8*n) := by
    refine hm z hz ?_
    intro p hp b hb
    rw [heq p hp b hb, Complex.ofReal_im]
  have hG : ∀ p b, 0 ≤ G p b := fun _ _ ↦ pow_nonneg (norm_nonneg _) _
  have hM : 0 ≤ T^((2*a+6)*n) := by positivity
  have hlarge : ∀ p ∈ block P, ∀ b ∈ range p, 1/T^3 ≤ |resp x t S w v p b| →
      1 ≤ G p b * T^((2*a+6)*n) := by
    intro p hp b hb h
    dsimp only [G]
    rw [heq p hp b hb, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < T^(2*a+3) by positivity), pow_mul T (2*a+6) n, ← mul_pow]
    apply one_le_pow₀
    rw [pow_add T (2*a+3) 3, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    exact (div_le_iff₀ (by positivity)).mp h
  calc
    _ ≤ (∑ p ∈ block P, ∑ b ∈ range p, G p b) * T^((2*a+6)*n) := cert_count hG hM hlarge
    _ ≤ P * T^(8*n) * T^((2*a+6)*n) := mul_le_mul_of_nonneg_right hmoment hM
    _ = P * T^((2*a+14)*n) := by
      rw [mul_assoc, ← pow_add, ← Nat.add_mul, show 8 + (2*a+6) = 2*a+14 by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (by omega))) (by linarith)

end E970.Zip.Lift
