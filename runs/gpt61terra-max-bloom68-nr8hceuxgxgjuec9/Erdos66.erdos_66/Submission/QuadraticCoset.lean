import FormalConjecturesUtil

/-!
# A quadratic graph meets a nontrivial subfield coset in at most two points

This is the algebraic slice lemma used in `CoherentOddFieldTower.md`.  It is
independent of character sums, carry estimates, and Erdős Problem 66.
-/

namespace Erdos66

open scoped BigOperators

/-- Three distinct abscissas of a quadratic graph in one affine `F × F`
coset force that coset, and the denominator, to belong to `F`. -/
theorem quadratic_coset_three_points {K : Type*} [Field K] (F : Subfield K)
    (htwo : (2 : K) ≠ 0) {d e f x₁ x₂ x₃ y₁ y₂ y₃ : K}
    (hd : d ≠ 0)
    (hx₁ : x₁ - e ∈ F) (hx₂ : x₂ - e ∈ F) (hx₃ : x₃ - e ∈ F)
    (hy₁ : y₁ - f ∈ F) (hy₂ : y₂ - f ∈ F) (hy₃ : y₃ - f ∈ F)
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (heq₁ : x₁ ^ 2 = d * y₁) (heq₂ : x₂ ^ 2 = d * y₂)
    (heq₃ : x₃ ^ 2 = d * y₃) : d ∈ F ∧ e ∈ F ∧ f ∈ F := by
  have hdx₁₂ : x₁ - x₂ ∈ F := by
    convert F.sub_mem hx₁ hx₂ using 1; ring
  have hdx₁₃ : x₁ - x₃ ∈ F := by
    convert F.sub_mem hx₁ hx₃ using 1; ring
  have hdx₂₃ : x₂ - x₃ ∈ F := by
    convert F.sub_mem hx₂ hx₃ using 1; ring
  have hdy₁₂ : y₁ - y₂ ∈ F := by
    convert F.sub_mem hy₁ hy₂ using 1; ring
  have hdy₁₃ : y₁ - y₃ ∈ F := by
    convert F.sub_mem hy₁ hy₃ using 1; ring
  have hratio₁₂ : (x₁ + x₂) / d ∈ F := by
    have hr := F.div_mem hdy₁₂ hdx₁₂
    have hid : (y₁ - y₂) / (x₁ - x₂) = (x₁ + x₂) / d := by
      apply (div_eq_div_iff (sub_ne_zero.mpr h₁₂) hd).2
      calc
        (y₁ - y₂) * d = x₁ ^ 2 - x₂ ^ 2 := by rw [heq₁, heq₂]; ring
        _ = (x₁ + x₂) * (x₁ - x₂) := by ring
    rwa [hid] at hr
  have hratio₁₃ : (x₁ + x₃) / d ∈ F := by
    have hr := F.div_mem hdy₁₃ hdx₁₃
    have hid : (y₁ - y₃) / (x₁ - x₃) = (x₁ + x₃) / d := by
      apply (div_eq_div_iff (sub_ne_zero.mpr h₁₃) hd).2
      calc
        (y₁ - y₃) * d = x₁ ^ 2 - x₃ ^ 2 := by rw [heq₁, heq₃]; ring
        _ = (x₁ + x₃) * (x₁ - x₃) := by ring
    rwa [hid] at hr
  have hquot : (x₂ - x₃) / d ∈ F := by
    have hdiff := F.sub_mem hratio₁₂ hratio₁₃
    convert hdiff using 1; ring
  have hinv : 1 / d ∈ F := by
    have hdiv := F.div_mem hquot hdx₂₃
    have hid : ((x₂ - x₃) / d) / (x₂ - x₃) = 1 / d := by
      field_simp [hd, sub_ne_zero.mpr h₂₃]
    rwa [hid] at hdiv
  have hdF : d ∈ F := by
    have h := F.inv_mem hinv
    simpa only [one_div, inv_inv] using h
  have hsum : x₁ + x₂ ∈ F := by
    have h := F.mul_mem hdF hratio₁₂
    rwa [mul_div_cancel₀ _ hd] at h
  have hx₁F : x₁ ∈ F := by
    have htwoF : (2 : K) ∈ F := by norm_num
    have h := F.div_mem (F.add_mem hsum hdx₁₂) htwoF
    have hid : (x₁ + x₂ + (x₁ - x₂)) / 2 = x₁ := by
      field_simp [htwo]; ring
    rwa [hid] at h
  have hy₁F : y₁ ∈ F := by
    have h := F.div_mem (F.pow_mem hx₁F 2) hdF
    have hid : x₁ ^ 2 / d = y₁ := by rw [heq₁]; exact mul_div_cancel_left₀ y₁ hd
    rwa [hid] at h
  refine ⟨hdF, ?_, ?_⟩
  · convert F.sub_mem hx₁F hx₁ using 1; ring
  · convert F.sub_mem hy₁F hy₁ using 1; ring

/-- The finite set of abscissas whose graph points lie in one affine
`F × F` coset. -/
noncomputable def quadraticCosetAbscissas {K : Type*} [Field K] [Fintype K]
    (F : Subfield K) (d e f : K) : Finset K := by
  classical
  exact Finset.univ.filter (fun x ↦ x - e ∈ F ∧ x ^ 2 / d - f ∈ F)

@[simp] theorem mem_quadraticCosetAbscissas {K : Type*} [Field K] [Fintype K]
    (F : Subfield K) (d e f x : K) :
    x ∈ quadraticCosetAbscissas F d e f ↔ x - e ∈ F ∧ x ^ 2 / d - f ∈ F := by
  classical
  simp [quadraticCosetAbscissas]

/-- A quadratic graph meets a coset in at most two points unless its
  denominator and both coordinates of the coset lie in the subfield. -/
theorem quadraticCosetAbscissas_card_le_two {K : Type*} [Field K] [Fintype K]
    (F : Subfield K) (htwo : (2 : K) ≠ 0) (d e f : K) (hd : d ≠ 0)
    (hnew : d ∉ F ∨ e ∉ F ∨ f ∉ F) : (quadraticCosetAbscissas F d e f).card ≤ 2 := by
  classical
  by_contra hbad
  have hlarge : 2 < (quadraticCosetAbscissas F d e f).card := by omega
  obtain ⟨x₁, x₂, x₃, hx₁, hx₂, hx₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card_iff.mp hlarge
  rw [mem_quadraticCosetAbscissas] at hx₁ hx₂ hx₃
  have h₁ : x₁ ^ 2 = d * (x₁ ^ 2 / d) := by
    symm
    exact mul_div_cancel₀ _ hd
  have h₂ : x₂ ^ 2 = d * (x₂ ^ 2 / d) := by
    symm
    exact mul_div_cancel₀ _ hd
  have h₃ : x₃ ^ 2 = d * (x₃ ^ 2 / d) := by
    symm
    exact mul_div_cancel₀ _ hd
  have hold := quadratic_coset_three_points F htwo hd hx₁.1 hx₂.1 hx₃.1
    hx₁.2 hx₂.2 hx₃.2 h₁₂ h₁₃ h₂₃ h₁ h₂ h₃
  rcases hnew with hdenom | he | hf
  · exact hdenom hold.1
  · exact he hold.2.1
  · exact hf hold.2.2

/-- Graph points in one affine `F × F` coset. -/
noncomputable def quadraticCosetPoints {K : Type*} [Field K] [Fintype K]
    (F : Subfield K) (d e f : K) : Finset (K × K) := by
  classical
  exact (quadraticCosetAbscissas F d e f).image (fun x ↦ (x, x ^ 2 / d))

@[simp] theorem mem_quadraticCosetPoints {K : Type*} [Field K] [Fintype K]
    (F : Subfield K) (d e f x y : K) (hd : d ≠ 0) :
    (x, y) ∈ quadraticCosetPoints F d e f ↔
      x - e ∈ F ∧ y - f ∈ F ∧ x ^ 2 = d * y := by
  classical
  simp only [quadraticCosetPoints, Finset.mem_image, mem_quadraticCosetAbscissas,
    Prod.mk.injEq]
  constructor
  · rintro ⟨z, ⟨hze, hzf⟩, rfl, rfl⟩
    exact ⟨hze, hzf, (mul_div_cancel₀ _ hd).symm⟩
  · rintro ⟨hxe, hyf, hxy⟩
    have hid : x ^ 2 / d = y := by rw [hxy]; exact mul_div_cancel_left₀ y hd
    refine ⟨x, ⟨hxe, ?_⟩, rfl, hid⟩
    simpa [hid] using hyf

/-- Kernel-checked form of the two-point affine-coset bound. -/
theorem quadraticCosetPoints_card_le_two {K : Type*} [Field K] [Fintype K]
    (F : Subfield K) (htwo : (2 : K) ≠ 0) (d e f : K) (hd : d ≠ 0)
    (hnew : d ∉ F ∨ e ∉ F ∨ f ∉ F) : (quadraticCosetPoints F d e f).card ≤ 2 := by
  classical
  exact Finset.card_image_le.trans (quadraticCosetAbscissas_card_le_two F htwo d e f hd hnew)

/-- All selected graph points in a finite family of affine cosets. -/
noncomputable def quadraticCosetFamily {K : Type*} [Field K] [Fintype K]
    (F : Subfield K) (denoms : Finset K) (centers : Finset (K × K)) : Finset (K × K) := by
  classical
  exact centers.biUnion (fun z ↦ denoms.biUnion (fun d ↦ quadraticCosetPoints F d z.1 z.2))

/-- No disjointness is needed: `D` non-old cosets and `s` graph labels
contain at most `2Ds` graph points. -/
theorem quadraticCosetFamily_card_le {K : Type*} [Field K] [Fintype K]
    (F : Subfield K) (htwo : (2 : K) ≠ 0) (denoms : Finset K)
    (centers : Finset (K × K)) (hd : ∀ d ∈ denoms, d ≠ 0)
    (hnew : ∀ z ∈ centers, z.1 ∉ F ∨ z.2 ∉ F) :
    (quadraticCosetFamily F denoms centers).card ≤ 2 * centers.card * denoms.card := by
  classical
  have hinner (z : K × K) (hz : z ∈ centers) :
      (denoms.biUnion (fun d ↦ quadraticCosetPoints F d z.1 z.2)).card ≤
        2 * denoms.card := by
    calc
      _ ≤ ∑ d ∈ denoms, (quadraticCosetPoints F d z.1 z.2).card := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ denoms, 2 := by
        apply Finset.sum_le_sum
        intro d hdmem
        exact quadraticCosetPoints_card_le_two F htwo d z.1 z.2 (hd d hdmem) (Or.inr (hnew z hz))
      _ = 2 * denoms.card := by simp [Nat.mul_comm]
  calc
    (quadraticCosetFamily F denoms centers).card ≤
        ∑ z ∈ centers, (denoms.biUnion (fun d ↦ quadraticCosetPoints F d z.1 z.2)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ centers, 2 * denoms.card := by
      apply Finset.sum_le_sum
      intro z hz
      exact hinner z hz
    _ = 2 * centers.card * denoms.card := by simp [Nat.mul_comm, Nat.mul_left_comm]

end Erdos66
