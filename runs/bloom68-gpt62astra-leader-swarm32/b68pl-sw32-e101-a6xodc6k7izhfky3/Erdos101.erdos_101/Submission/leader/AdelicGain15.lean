import Mathlib

/-! AdelicGain15 -/

namespace Erdos101.AdelicGain15

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Function MeasureTheory
open scoped NumberField

noncomputable section

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

def localExponent (v : HeightOneSpectrum R) (x : Kˣ) : ℤ :=
  (v.valuationOfNeZero x).toAdd

@[simp] theorem localExponent_mul (v : HeightOneSpectrum R) (x y : Kˣ) :
    localExponent v (x*y) = localExponent v x + localExponent v y := by
  unfold localExponent
  rw [map_mul]; rfl

@[simp] theorem localExponent_div (v : HeightOneSpectrum R) (x y : Kˣ) :
    localExponent v (x/y) = localExponent v x - localExponent v y := by
  unfold localExponent
  rw [map_div]; rfl

theorem localExponent_eq_zero_iff (v : HeightOneSpectrum R) (x : Kˣ) :
    localExponent v x = 0 ↔ v.valuation K (x : K) = 1 := by
  change v.valuationOfNeZero x = 1 ↔ _
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]
  rfl

theorem localExponent_finite (x : Kˣ) :
    HasFiniteSupport (fun v : HeightOneSpectrum R => localExponent v x) := by
  apply ((Support.finite R (x : K)).union (Support.finite R ((↑x : K)⁻¹))).subset
  intro v hv
  change localExponent v x ≠ 0 at hv
  have hn : v.valuation K (x : K) ≠ 1 := fun hh => hv ((localExponent_eq_zero_iff v x).2 hh)
  change 1 < v.valuation K (↑x : K) ∨ 1 < v.valuation K (↑x : K)⁻¹
  rw [map_inv₀, one_lt_inv₀ ((v.valuation K).pos_iff.2 x.ne_zero)]
  exact hn.lt_or_gt.symm

theorem localWeight_finite {ι : Type*} [Finite ι] (q : ι → K)
    (w : HeightOneSpectrum R → ℤ)
    (hstd : ∀ᶠ v in Filter.cofinite,
      (∀ i, q i ≠ 0 → v.valuation K (q i) = 1) → w v = 0) :
    HasFiniteSupport w := by
  have hc (i : ι) : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite,
      q i ≠ 0 → v.valuation K (q i) = 1 := by
    by_cases hi : q i = 0
    · simp [hi]
    have hm : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite,
        localExponent v (Units.mk0 _ hi) = 0 := by
      simpa [Filter.eventually_cofinite, HasFiniteSupport, Function.support] using
        (localExponent_finite (R := R) (Units.mk0 _ hi))
    filter_upwards [hm] with v hv _
    exact (localExponent_eq_zero_iff v (Units.mk0 _ hi)).1 hv
  have hd : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, ∀ i, q i ≠ 0 → v.valuation K (q i) = 1 :=
    Filter.eventually_all.mpr hc
  have hf : ∀ᶠ v in Filter.cofinite, w v = 0 := hd.mp hstd
  simpa [Filter.eventually_cofinite, HasFiniteSupport, Function.support] using hf

theorem countable_places (R : Type*) [CommRing R] [IsDedekindDomain R] [Countable R] :
    Countable (HeightOneSpectrum R) := by
  have h : Function.Surjective (fun A : Finset R => Ideal.span (A : Set R)) := by
    intro I; exact IsNoetherian.noetherian I
  let : Countable (Ideal R) := h.countable
  apply Function.Injective.countable (f := fun v : HeightOneSpectrum R => v.asIdeal)
  intro u v h; change u.asIdeal = v.asIdeal at h; ext; rw [h]

theorem countable_numberField_places (K : Type*) [Field K] [NumberField K] :
    Countable (HeightOneSpectrum (𝓞 K)) := by
  let : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let : Countable (𝓞 K) := Function.Injective.countable (f := fun x : 𝓞 K => (x : K)) (fun x y h => by ext; exact h)
  exact countable_places (𝓞 K)

variable (S : Set (HeightOneSpectrum R))

def outside (x : Kˣ) : {v // v ∉ S} →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v => localExponent v.1 x)
    ((Set.Finite.preimage Subtype.val_injective.injOn (localExponent_finite (R := R) x)))

@[simp] theorem outside_apply (x : Kˣ) (v : {v // v ∉ S}) :
    outside S x v = localExponent v.1 x := rfl

def primitiveGain (g : Kˣ) (fU fW : {v // v ∉ S} →₀ ℤ) : {v // v ∉ S} →₀ ℤ :=
  outside S g + fU - fW

@[simp] theorem primitiveGain_apply (g : Kˣ) (fU fW : {v // v ∉ S} →₀ ℤ)
    (v : {v // v ∉ S}) : primitiveGain S g fU fW v = localExponent v.1 g + fU v - fW v := rfl

theorem primitiveGain_rescale (g s t : Kˣ) (fU fW h : {v // v ∉ S} →₀ ℤ) :
    primitiveGain S (g*t/s) (fU + outside S s + h) (fW + outside S t + h) =
    primitiveGain S g fU fW := by
  ext v; simp; abel

theorem rect_unit (g₁₁ g₁₂ g₂₁ g₂₂ : Kˣ)
    (a₁ a₂ b₁ b₂ C : {v // v ∉ S} →₀ ℤ)
    (h₁₁ : primitiveGain S g₁₁ a₁ b₁ = C) (h₁₂ : primitiveGain S g₁₂ a₁ b₂ = C)
    (h₂₁ : primitiveGain S g₂₁ a₂ b₁ = C) (h₂₂ : primitiveGain S g₂₂ a₂ b₂ = C) :
    g₁₁ * g₂₂ / (g₁₂ * g₂₁) ∈ S.unit K := by
  intro v hv
  apply (localExponent_eq_zero_iff v _).1
  let q : {v // v ∉ S} := ⟨v,hv⟩
  have h₁ := DFunLike.congr_fun h₁₁ q
  have h₂ := DFunLike.congr_fun h₁₂ q
  have h₃ := DFunLike.congr_fun h₂₁ q
  have h₄ := DFunLike.congr_fun h₂₂ q
  simp only [primitiveGain_apply] at h₁ h₂ h₃ h₄
  simp only [localExponent_div, localExponent_mul]
  dsimp only [q] at h₁ h₂ h₃ h₄
  omega

theorem localExponent_prod {ι : Type*} (v : HeightOneSpectrum R) (I : Finset ι)
    (x : ι → Kˣ) : localExponent v (∏ i ∈ I, x i) = ∑ i ∈ I, localExponent v (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [localExponent]
  | insert a I h ih => simp [h, ih]

theorem walk_unit {ι : Type*} [Fintype ι] (gPos gNeg : ι → Kˣ)
    (a b : ι → ({v // v ∉ S} →₀ ℤ)) (C : {v // v ∉ S} →₀ ℤ) (θ : Equiv.Perm ι)
    (hP : ∀ i, primitiveGain S (gPos i) (a i) (b i) = C)
    (hN : ∀ i, primitiveGain S (gNeg i) (a i) (b (θ i)) = C) :
    (∏ i, gPos i) / (∏ i, gNeg i) ∈ S.unit K := by
  classical
  intro v hv
  let q : {v // v ∉ S} := ⟨v, hv⟩
  apply (localExponent_eq_zero_iff v _).1
  simp only [localExponent_div, localExponent_prod, sub_eq_zero]
  have hp (i : ι) : localExponent v (gPos i) = C q - a i q + b i q := by
    have hh := DFunLike.congr_fun (hP i) q
    simp only [primitiveGain_apply] at hh
    dsimp only [q] at hh ⊢
    omega
  have hn (i : ι) : localExponent v (gNeg i) = C q - a i q + b (θ i) q := by
    have hh := DFunLike.congr_fun (hN i) q
    simp only [primitiveGain_apply] at hh
    dsimp only [q] at hh ⊢
    omega
  simp only [hp, hn, Finset.sum_add_distrib, add_right_inj]
  exact (Equiv.sum_comp θ (fun i => b i q)).symm

omit [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] in
theorem pin_shape_gain [Countable (HeightOneSpectrum R)] [Countable K]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) (hE : μ E ≠ 0)
    (shape : Ω → K) (tag : Ω → ({v // v ∉ S} →₀ ℤ)) :
    ∃ c d, 0 < μ {x ∈ E | shape x = c ∧ tag x = d} := by
  let A : (K × ({v // v ∉ S} →₀ ℤ)) → Set Ω := fun z =>
    {x ∈ E | shape x = z.1 ∧ tag x = z.2}
  have heq : (⋃ z, A z) = E := by
    ext x; simp [A]
  have h := exists_measure_pos_of_not_measure_iUnion_null (s := A) (heq ▸ hE)
  obtain ⟨⟨c,d⟩,hd⟩ := h
  exact ⟨c,d,hd⟩


theorem positive_rect_subcollection {F : Type*} [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F)))
    {Ω A B : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : Set Ω) (hE : μ E ≠ 0)
    (shape : Ω → F) (gain : Ω → Fˣ) (u : Ω → A) (w : Ω → B)
    (wu : A → ({v // v ∉ S} →₀ ℤ)) (ww : B → ({v // v ∉ S} →₀ ℤ)) :
    ∃ c E', E' ⊆ E ∧ 0 < μ E' ∧ (∀ e ∈ E', shape e = c) ∧
      (∀ e₁₁ ∈ E', ∀ e₁₂ ∈ E', ∀ e₂₁ ∈ E', ∀ e₂₂ ∈ E',
        u e₁₁ = u e₁₂ → u e₂₁ = u e₂₂ → w e₁₁ = w e₂₁ → w e₁₂ = w e₂₂ →
          gain e₁₁ * gain e₂₂ / (gain e₁₂ * gain e₂₁) ∈ S.unit F) := by
  let : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let : Countable (HeightOneSpectrum (𝓞 F)) := countable_numberField_places F
  let tag : Ω → ({v // v ∉ S} →₀ ℤ) := fun e =>
    primitiveGain S (gain e) (wu (u e)) (ww (w e))
  obtain ⟨c, d, hM⟩ := pin_shape_gain S μ E hE shape tag
  let E' := {e ∈ E | shape e = c ∧ tag e = d}
  refine ⟨c,E',fun _ h => h.1,hM,fun _ h => h.2.1,?_⟩
  intro i hi j hj k hk l hl hij hkl hik hjl
  apply rect_unit S _ _ _ _ (wu (u i)) (wu (u k)) (ww (w i)) (ww (w j)) d
  · exact hi.2.2
  · rw [hij]; exact hj.2.2
  · rw [hik]; exact hk.2.2
  · rw [hkl, hjl]; exact hl.2.2

end

end Erdos101.AdelicGain15
