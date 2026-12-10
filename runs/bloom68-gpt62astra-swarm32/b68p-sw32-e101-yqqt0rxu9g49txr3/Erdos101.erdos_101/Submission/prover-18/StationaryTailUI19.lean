import Submission.StationaryTail19
import Submission.CrossUI24

/-! Glue the stationary windows using the cost on their **one moving bad set**.
No lattice weight limit, total-mean limit, or global integrability hypothesis. -/
namespace E101StationaryTail
noncomputable section
open Set Filter MeasureTheory NumberField E101GoodReduction E101SuperRoot
open Erdos101.StripMix Erdos101.StripLattice
open scoped ENNReal Topology

variable {Ω α K ι V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem rare_real_union {E F : ℕ → Set Ω}
    (he : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 0))
    (hf : Tendsto (fun n ↦ μ.real (F n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ.real (E n ∪ F n)) atTop (𝓝 0) := by
  have h := he.add hf
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_union_le _ _)

variable [Field K] [Fintype ι] [AddCommGroup V] [Module K V]

private theorem density_ne_top [IsFiniteMeasure μ] {T : Site → Ω → Ω} (h0 : ∀ ω, T 0 ω = ω)
    {l : ℕ} {H δ a Λ : ℝ} (hΛ : 0 ≤ Λ) {B : Ω → Site → Module.Basis ι K V}
    {bad : Set Ω} (hb : MeasurableSet bad) {L : Ω → Finset (ι → K)} {w : Ω → ℝ≥0∞}
    (windows : ∀ᵐ ω ∂μ, Nonempty (Window α T ω l H δ a Λ (B ω) bad L w))
    (fin : (∫⁻ x in bad, 1 + w x ∂μ) ≠ ∞) : (∫⁻ x, 1 + w x ∂μ) ≠ ∞ := by
  rw [← lintegral_add_compl _ hb]
  refine ENNReal.add_ne_top.mpr ⟨fin, ?_⟩
  let C := ENNReal.ofReal ((Λ*l)*(Λ*l)/(l:ℝ)^2)
  apply ne_top_of_le_ne_top (b := (1+C)*μ badᶜ) (by dsimp [C]; finiteness)
  rw [← setLIntegral_const]
  apply setLIntegral_mono_ae' hb.compl
  filter_upwards [windows] with ω ⟨D⟩ hω
  have h := D.counts 0 (by simpa only [h0, mem_compl_iff] using hω)
  have hw := D.weight 0
  rw [h0] at hw
  rw [hw]
  exact add_le_add (le_refl (1 : ℝ≥0∞)) (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (mul_le_mul h.1.2 h.2.2 (Roster.count_nonneg ..) (mul_nonneg hΛ (Nat.cast_nonneg l)))
    (sq_nonneg _)))

variable [NumberField K] [MeasurableSpace (Module.Basis ι K V)]

abbrev ChartResult (μ : Measure Ω) (T : Site → Ω → Ω) (B : Ω → Site → Module.Basis ι K V)
    (A : Site → Ω → V ≃ₗ[K] V) (ε : ℝ≥0∞) : Prop :=
  ∃ (S : Finset (FinitePlace K)) (R X : Set Ω), MeasurableSet R ∧ MeasurableSet X ∧
    μ Rᶜ < ε ∧ R ⊆ X ∧ (∀ g ω, T g ω ∈ X ↔ ω ∈ X) ∧ ∃ chart : Ω → Module.Basis ι K V, Measurable chart ∧
    (∀ᵐ ω ∂μ, ∀ e, T e ω ∈ R → Away placeVal S (chart ω) (B ω e)) ∧
    (∀ g, ∀ᵐ ω ∂μ, ω ∈ X → Away placeVal S ((chart ω).map (A g ω)) (chart (T g ω)))

variable [Nonempty ι] [IsProbabilityMeasure μ]
    {T : Site → Ω → Ω} (h0 : ∀ ω, T 0 ω = ω) (act : ∀ e s ω, T e (T s ω) = T (e+s) ω)
    (hT : ∀ z, MeasurePreserving (T z) μ μ) {H δ a Λ : ℝ} (hδ : 0<δ) (ha : 0<a) (hΛ : 0≤Λ)
    (B : Ω → Site → Module.Basis ι K V) (hB : ∀ e, Measurable fun ω ↦ B ω e)
    (A : Site → Ω → V ≃ₗ[K] V)
    (move : ∀ g e, ∀ᵐ ω ∂μ, Away placeVal ∅ (B (T g ω) e) ((B ω (e+g)).map (A g ω)))
    (L : ℕ → Ω → Finset (ι → K)) (menu : ∀ n M, MeasurableSet {ω | L n ω ⊆ M})

include h0 act hT hδ ha hΛ hB move menu in
theorem exists_chart_of_cost (l : ℕ → ℕ) (hl : ∀ᶠ n in atTop, minWidth H ≤ l n)
    (w : ℕ → Ω → ℝ≥0∞) (hw : ∀ n, Measurable (w n))
    {bad : ℕ → Set Ω} (hb : ∀ n, MeasurableSet (bad n))
    (hcost : Tendsto (fun n ↦ ∫⁻ x in bad n, 1 + w n x ∂μ) atTop (𝓝 0))
    (windows : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, Nonempty (Window α T ω (l n) H δ a Λ (B ω) (bad n) (L n) (w n)))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ChartResult μ T B A ε := by
  let κ := min (1/100) (tolerance H δ (2*minWidth H) a Λ)
  have hk : 0 < κ := lt_min (by norm_num) (tolerance_pos _ _ _ _ _ ha hΛ)
  let η := ENNReal.ofReal κ
  have hη : 0 < η := ENNReal.ofReal_pos.mpr hk
  let ε' := η*ε/16
  have he : 0 < ε' := ENNReal.div_pos (mul_ne_zero hη.ne' hε.ne') (by norm_num)
  have hh := ENNReal.half_pos he.ne'
  obtain ⟨n, hn, hW, hc⟩ := (hl.and (windows.and (hcost.eventually_lt_const hh))).exists
  let ρ := fun x ↦ 1 + w n x
  let ν := μ.withDensity ρ
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity
    (density_ne_top h0 hΛ (hb n) hW (hc.trans_le le_top).ne)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨M, hM⟩ := high_menu ν (L n) (menu n) hh
  obtain ⟨S, tail⟩ := exists_good_tail placeVal cofinite_integral M
  let Bad := bad n ∪ {ω | ¬ L n ω ⊆ M}
  have hbad : MeasurableSet Bad := (hb n).union (menu n M).compl
  have hsum : (∫⁻ x in Bad, 1 + w n x ∂μ) < ε' := calc
    _ = ν Bad := (withDensity_apply ρ hbad).symm
    _ ≤ ν (bad n) + ν {ω | ¬ L n ω ⊆ M} := measure_union_le _ _
    _ < ε'/2 + ε'/2 := ENNReal.add_lt_add ((withDensity_apply ρ (hb n)).trans_lt hc) hM
    _ = ε' := ENNReal.add_halves _
  let R := roots T (cost (w n) Bad) κ
  have hR : MeasurableSet R := measurableSet_roots (fun g ↦ (hT g).measurable)
    ((measurable_const.add (hw n)).indicator hbad) _
  have rare : μ Rᶜ < ε := by
    apply (ENNReal.mul_lt_mul_iff_right hη.ne' ENNReal.ofReal_ne_top).mp
    have elim : 16*ε' = η*ε := by dsimp only [ε']; rw [mul_comm 16, ENNReal.div_mul_cancel] <;> norm_num
    rw [← elim]
    exact (maximal_failure act hT (hw n) hbad κ).trans_lt
      ((ENNReal.mul_lt_mul_iff_right (by norm_num : (16:ℝ≥0∞)≠0) (by norm_num)).mpr hsum)
  have hs : ∀ᵐ ω ∂μ, ∀ e d, T e ω ∈ R → T d ω ∈ R → Away placeVal S (B ω e) (B ω d) := by
    filter_upwards [hW] with ω ⟨D⟩
    exact agree_on_roots h0 act hδ ha hΛ hn D placeVal tail hk.le (min_le_left ..) (min_le_right ..)
  have hm (g e : Site) : ∀ᵐ ω ∂μ, Away placeVal S (B (T g ω) e) ((B ω (e+g)).map (A g ω)) := by
    filter_upwards [move g e] with ω hω p _ using hω p (by simp)
  obtain ⟨X,hX,sub,stable,b,mb,good,cov⟩ := E101OrbitGlue.orbit_glue placeVal S h0 act hT hR B hB A hm hs
  exact ⟨S,R,X,hR,hX,rare,sub,stable,b,mb,good,cov⟩

open E101CrossUI24

def crossBad (C D : ℕ → Ω → ℕ) (a Λ : ℝ) (flat : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  {ω | ¬ Good C D a Λ n ω} ∪ flat n

omit [MeasurableSpace Ω] in
@[simp] theorem notMem_crossBad {C D : ℕ → Ω → ℕ} {flat : ℕ → Set Ω} {n : ℕ} {ω : Ω} :
    ω ∉ crossBad C D a Λ flat n ↔ Good C D a Λ n ω ∧ ω ∉ flat n := by simp [crossBad]

include h0 act hT hδ ha hΛ hB move menu in
theorem exists_chart_of_crossUI (C D : ℕ → Ω → ℕ)
    (hC : ∀ n, Measurable (C n)) (hD : ∀ n, Measurable (D n))
    (goodRare : Tendsto (fun n ↦ μ.real {x | ¬ Good C D a Λ n x}) atTop (𝓝 0))
    (ui : ∀ E : ℕ → Set Ω, (∀ n, MeasurableSet (E n)) → Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ ∫⁻ x in E n, 1 + ENNReal.ofReal (normProduct C D (2*n+2) x) ∂μ) atTop (𝓝 0))
    {flat : ℕ → Set Ω} (hf : ∀ n, MeasurableSet (flat n))
    (flatRare : Tendsto (fun n ↦ μ.real (flat n)) atTop (𝓝 0))
    (windows : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, Nonempty (Window α T ω (2*n+2) H δ a Λ (B ω)
      (crossBad C D a Λ flat n) (L n) (fun x ↦ ENNReal.ofReal (normProduct C D (2*n+2) x))))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ChartResult μ T B A ε := by
  have hm n : MeasurableSet (crossBad C D a Λ flat n) :=
    (measurableSet_good hC hD a Λ n).compl.union (hf n)
  have width : ∀ᶠ n : ℕ in atTop, minWidth H ≤ 2*n+2 :=
    (eventually_ge_atTop (minWidth H)).mono fun n hn ↦ by omega
  exact exists_chart_of_cost h0 act hT hδ ha hΛ B hB A move L menu _ width _
    (fun n ↦ (normProduct_measurable hC hD (2*n+2)).ennreal_ofReal) hm
    (ui _ hm (rare_real_union goodRare flatRare)) windows hε

end
end E101StationaryTail
