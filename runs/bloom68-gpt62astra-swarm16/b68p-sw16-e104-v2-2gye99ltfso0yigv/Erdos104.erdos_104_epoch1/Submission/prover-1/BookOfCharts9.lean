import Submission.SlowPins

namespace Erdos104.SlowPins

open Finset WithZero
open scoped WithZero LaurentSeries BigOperators

variable {F K V : Type*} [Field F] [CharZero F] [Field K]

noncomputable def chartVal (ψ : K →+* LaurentSeries F) : Valuation K ℤᵐ⁰ :=
  Valuation.comap ψ (Valued.v : Valuation (LaurentSeries F) ℤᵐ⁰)

omit [CharZero F] in
lemma log_chartVal (ψ : K →+* LaurentSeries F) (x : K) :
    log (chartVal ψ x) = -(ψ x).order := by
  change log (Valued.v (ψ x)) = _
  by_cases h : ψ x = 0
  · simp [h]
  let s := ψ x
  have h' : s ≠ 0 := h
  have hu : Valued.v s ≠ 0 := (map_ne_zero _).mpr h'
  have hle : Valued.v s ≤ exp (-s.order) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F).mpr fun _ => HahnSeries.coeff_eq_zero_of_lt_order
  have hgt : ¬Valued.v s ≤ exp (-(s.order+1)) := by
    rw [LaurentSeries.valuation_le_iff_coeff_lt_eq_zero F]; push Not
    exact ⟨s.order,by omega,HahnSeries.coeff_order_eq_zero.not.mpr h'⟩
  have hle' := (log_le_iff_le_exp hu).mpr hle
  have hgt' := mt (log_le_iff_le_exp hu).mp hgt
  change log (Valued.v s) = -s.order; omega

lemma chart_four (ψ : K →+* LaurentSeries F) : chartVal ψ (4:K) = 1 := by
  have h := log_chartVal ψ (4 : K)
  have he : ψ (4:K) = HahnSeries.single (0:ℤ) (4:F) := by
    rw [map_ofNat ψ]; rfl
  rw [he,HahnSeries.order_single (by norm_num),neg_zero] at h
  have hn : (4:K) ≠ 0 := fun h0 => HahnSeries.single_ne_zero (by norm_num : (4:F) ≠ 0)
    (a := (0:ℤ)) (by rw [← he,h0,map_zero])
  rw [← exp_log ((map_ne_zero (chartVal ψ)).mpr hn),h,exp_zero]

variable (ψ : V → K →+* LaurentSeries F)

/-- A degree-one place atlas, represented by compatible Laurent expansions, gives
the product-formula book used by the slow pin argument. -/
noncomputable def ofLaurentCharts
    (finite : ∀ x : K, {p | (ψ p x).order ≠ 0}.Finite)
    (formula : ∀ x : K, (∑ᶠ p, (ψ p x).order.toNat) = ∑ᶠ p, (-(ψ p x).order).toNat) : Book K V where
  val p := chartVal (ψ p)
  suppt x := (finite x).toFinset
  four p := chart_four _
  away := by
    intro x hx p hp
    have h0 : (ψ p x).order = 0 := by simpa using hp
    rw [← exp_log ((map_ne_zero (chartVal (ψ p))).mpr hx),log_chartVal,h0,neg_zero,exp_zero]
  formula := by
    intro x _
    have hz : ∀ p, zm (chartVal (ψ p)) x = (ψ p x).order.toNat := by simp [zm,log_chartVal]
    have hp : ∀ p, pol (chartVal (ψ p)) x = (-(ψ p x).order).toNat := by simp [pol,log_chartVal]
    simp_rw [hz,hp]
    have hZ : Function.support (fun p => (ψ p x).order.toNat) ⊆ (finite x).toFinset := by
      intro p h
      simp only [Function.mem_support] at h
      simpa using (fun h0 : (ψ p x).order = 0 => h (by rw [h0]; rfl))
    have hP : Function.support (fun p => (-(ψ p x).order).toNat) ⊆ (finite x).toFinset := by
      intro p h
      simp only [Function.mem_support] at h
      simpa using (fun h0 : (ψ p x).order = 0 => h (by simp [h0]))
    simpa only [finsum_eq_sum_of_support_subset _ hZ, finsum_eq_sum_of_support_subset _ hP] using formula x

lemma ofLaurentCharts_height (finite formula) (x : K) :
    (ofLaurentCharts ψ finite formula).height x = ∑ᶠ p, (-(ψ p x).order).toNat := by
  unfold Book.height
  change (∑ p ∈ (finite x).toFinset, pol (chartVal (ψ p)) x) = _
  simp only [pol,log_chartVal]
  apply (finsum_eq_sum_of_support_subset _ _).symm
  intro p h
  simp only [Function.mem_support] at h
  simpa using (fun h0 : (ψ p x).order = 0 => h (by simp [h0]))

/-- The constant `2304` pins and degree-48 square interpolation give
`48 + 2*48 = 144 ≤ 2304/16` and `2304 < (48+1)^2`. -/
theorem charts_truncated_cline
    (finite : ∀ x : K, {p | (ψ p x).order ≠ 0}.Finite)
    (formula : ∀ x : K, (∑ᶠ p, (ψ p x).order.toNat) = ∑ᶠ p, (-(ψ p x).order).toNat)
    (pins : Fin 2304 → K × K) (hinj : Function.Injective (Prod.fst ∘ pins))
    (htrunc : ∃ C : ℕ, ∀ (s : K) (T : Finset V),
      ∑ p ∈ T, ∑ i, ((ψ p (s-(pins i).1)).order.toNat-1) ≤
      (48+2*48) * (∑ᶠ p, (-(ψ p s).order).toNat) + C) :
    ∃ B : ℕ, ∀ s r : K,
      (∑ᶠ p, (-(ψ p r).order).toNat) ≤ (∑ᶠ p, (-(ψ p s).order).toNat) →
      (∀ i, let D := (s-(pins i).1)*(r-(pins i).2); IsSquare (D*(D-4))) →
      (∑ᶠ p, (-(ψ p s).order).toNat) ≤ B ∨
      ∃ i j k : Fin 2304, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ (cline (pins i) (pins j) (pins k)).eval s r = 0 := by
  classical
  obtain ⟨C,hC⟩ := htrunc
  let b := ofLaurentCharts ψ finite formula
  have h := b.slow_pin_height_or_cline (C := C) (e := 48+2*48) pins hinj (by decide) (by decide)
  obtain ⟨B,hB⟩ := h; refine ⟨B,?_⟩
  intro s r hr hs
  have hh (x : K) : b.height x = ∑ᶠ p, (-(ψ p x).order).toNat := ofLaurentCharts_height ..
  rw [← hh]
  apply hB s r (by simpa only [hh] using hr) _ hs
  have hZ (p : V) (i : Fin 2304) : zm (b.val p) (s-(pins i).1) = (ψ p (s-(pins i).1)).order.toNat := by
    change zm (chartVal (ψ p)) _ = _
    simp only [zm, log_chartVal, neg_neg]
  unfold Book.contactExcess VisitCounting.excess
  simp_rw [hZ]; rw [sum_comm,hh]
  exact hC s (b.visits pins s)

end Erdos104.SlowPins
