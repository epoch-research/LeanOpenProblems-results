import Submission.RawLiftDust21

/-! Only the *test* chart used to derive proper-flat rarity needs a strict
cocycle. The ordinary law, physical reads, selected kernel, NoFlat property,
location and the atlas sent to the window are all for the original one. -/
noncomputable section
namespace E101OrdinaryDust21
open Set Function Filter MeasureTheory Erdos101.Ordinary29 E101QuotChart24 E101Minimal24 E101Kernel24
open scoped Topology MatrixGroups E101Minimal24
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [AddAction Site X]
  {ν : Measure X} [IsProbabilityMeasure ν] (N : OrdinaryModel lattice ν)
variable {K : Type*} [Field K] [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] {r d : ℕ}
  (C : Site → X → PGL(r,K))

omit [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] in
include N in
theorem strict_cocycle (hC : ∀ g, Measurable (C g))
    (hm : ∀ g h, ∀ᵐ x ∂ν, C (g+h) x = C g (h +ᵥ x) * C h x) :
    ∃ J : Site → X → PGL(r,K), (∀ g, Measurable (J g)) ∧
      (∀ g h x, J (g+h) x = J g (h +ᵥ x) * J h x) ∧ ∀ᵐ x ∂ν, ∀ g, J g x = C g x := by
  classical
  have h₀ : ∀ᵐ x ∂ν, ∀ g h, C (g+h) x = C g (h +ᵥ x) * C h x :=
    ae_all_iff.mpr (fun g => ae_all_iff.mpr (hm g))
  obtain ⟨G,hG,hfull,inv,good⟩ := E101Strict24.strict_core N.preserving (ae_of_all _ (zero_vadd _))
    (fun g h => ae_of_all _ (fun x => (add_vadd g h x).symm)) h₀
  refine ⟨fun g x => if x ∈ G then C g x else 1, fun g => (hC g).ite hG measurable_const,?_,
    hfull.mono fun _ hx _ => if_pos hx⟩
  intro g h x
  by_cases hx : x ∈ G
  · simpa only [if_pos hx,if_pos (inv h hx)] using (good x hx).1 g h
  · have hn : h +ᵥ x ∉ G := fun hh => hx (by simpa only [neg_vadd_vadd] using inv (-h) hh)
    simp only [if_neg hx,if_neg hn,mul_one]

omit [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem noFlat_congr {J : Site → X → PGL(r,K)} (hC : ∀ g, Measurable (C g))
    (he : ∀ᵐ x ∂ν, ∀ g, J g x = C g x) (hN : NoFlat (source N).T C ν d) :
    NoFlat (source N).T J ν d := by
  intro ξ _ hπ hi
  have hproj : MeasurePreserving (fun z : (X × Flat K (Fin r) d) × Submodule K (Fin d → K) => z.1.1) ξ ν :=
    ⟨measurable_fst.comp measurable_fst,hπ⟩
  apply hN ξ hπ
  intro g
  refine ⟨testStep_measurable _ _ _ _ (N.preserving g).measurable (hC g), ?_⟩
  refine (Measure.map_congr ?_).trans (hi g).map_eq
  filter_upwards [hproj.quasiMeasurePreserving.ae he] with z hz
  simp only [testStep,qStep,quotientChange,hz g]

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)
  (u : X → ℕ → Fin r → K) (loc : Ω → X × Flat K (Fin r) d)

/-- Do not assume the ergodic factor is absolutely continuous with respect to
the selected extension. Only its original, fixed first marginal is used. -/
theorem dust_atLoc_ae (hC : ∀ g, Measurable (C g))
    (mulC : ∀ g h, ∀ᵐ x ∂ν, C (g+h) x = C g (h +ᵥ x) * C h x)
    (hu : ∀ i, Measurable (u · i)) (move : ∀ᵐ x ∂ν, MovesAt N C u x)
    (hd : 0 < d) (hN : NoFlat (source N).T C ν d) (hloc : Measurable loc)
    (hπ : MeasurePreserving (Prod.fst ∘ loc) μ ν)
    (ht : ∀ g, loc ∘ (fun y => g +ᵥ y) =ᵐ[μ] qStep (source N).T C d g ∘ loc)
    (hs : ∀ᵐ y ∂μ, ∀ R : ℝ, O.layout.slab y R = N.layout.slab (loc y).1 R) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun R : ℝ => μ.real (slabBad O (atLoc u loc) θ R)) atTop (𝓝 0) := by
  obtain ⟨J,mJ,mulJ,he⟩ := strict_cocycle N C hC mulC
  apply dust_atLoc N O J u loc mJ mulJ hu ?_ hd (noFlat_congr N C hC he hN) hloc hπ ?_ hs hθ
  · filter_upwards [he,move] with x hx hm g i hi
    simpa only [hx g] using hm g i hi
  · intro g; filter_upwards [ht g,hπ.quasiMeasurePreserving.ae he] with y hy he'
    have h : J g (loc y).1 = C g (loc y).1 := he' g
    simpa only [Function.comp_apply,qStep,h] using hy

omit [StandardBorelSpace Ω] [StandardBorelSpace X] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem quotient_mul_base_ae (mulC : ∀ g h, ∀ᵐ x ∂ν, C (g+h) x = C g (h +ᵥ x) * C h x)
    (hπ : MeasurePreserving (Prod.fst ∘ loc) μ ν)
    (ht : ∀ g, loc ∘ (fun y => g +ᵥ y) =ᵐ[μ] qStep (· +ᵥ ·) C d g ∘ loc) (g h : Site) :
    ∀ᵐ y ∂μ, quotientChange C (g+h) (loc y) = quotientChange C g (loc (h +ᵥ y)) * quotientChange C h (loc y) := by
  filter_upwards [ht h,hπ.quasiMeasurePreserving.ae (mulC g h)] with y ht' hm
  have hv : loc (h +ᵥ y) = qStep (· +ᵥ ·) C d h (loc y) := ht'
  have he : C (g+h) (loc y).1 = C g (h +ᵥ (loc y).1) * C h (loc y).1 := hm
  rw [hv]; simp only [quotientChange,qStep,he,pChange_mul]

end E101OrdinaryDust21
