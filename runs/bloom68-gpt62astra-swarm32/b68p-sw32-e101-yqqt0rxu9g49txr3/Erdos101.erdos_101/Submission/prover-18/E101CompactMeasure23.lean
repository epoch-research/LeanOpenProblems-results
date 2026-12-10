import Mathlib

/-!
# Relative compactness for stationary cocycles
-/
namespace Erdos101.CompactLift
open MeasureTheory Filter Set Function Topology
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction
noncomputable section

variable {I J E H : Type*}

def avgProb [MeasurableSpace E] (s : Finset I) (hs : s.Nonempty)
    (z : I → ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨((s.card : ℝ≥0∞)⁻¹) • ∑ i ∈ s, (z i : Measure E), ⟨by
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_ne_zero) (by simp)⟩⟩

@[simp] lemma avgProb_map [MeasurableSpace E] [MeasurableSpace H]
    (s : Finset I) (hs : s.Nonempty) (z : I → ProbabilityMeasure E) {f : E → H} (hf : Measurable f) :
    (avgProb s hs z).map hf.aemeasurable = avgProb s hs (fun i ↦ (z i).map hf.aemeasurable) := by
  ext1 A hA
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hA]
  simp [avgProb, Measure.map_apply hf hA, Measure.finsetSum_apply]

@[simp] lemma avgProb_const [MeasurableSpace E] (s : Finset I) (hs : s.Nonempty)
    (z : ProbabilityMeasure E) : avgProb s hs (fun _ ↦ z) = z := by
  ext1 A _
  simp [avgProb, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (show (s.card : ℝ≥0∞) ≠ 0 by exact_mod_cast hs.card_ne_zero) (by simp)]

lemma avgProb_integral [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    (s : Finset I) (hs : s.Nonempty) (z : I → ProbabilityMeasure E) (f : E →ᵇ ℝ) :
    (∫ x, f x ∂(avgProb s hs z : Measure E)) = (∑ i ∈ s, ∫ x, f x ∂(z i : Measure E)) / s.card := by
  simp [avgProb, integral_smul_measure, integral_finsetSum_measure (fun i _ ↦ f.integrable (z i : Measure E)),
    div_eq_inv_mul]

private lemma abs_avgProb_integral_shift [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] (z : ℕ → ProbabilityMeasure E) (n : ℕ) (f : E →ᵇ ℝ) :
    |(∫ x, f x ∂(avgProb (Finset.range (n+1)) (by simp) (fun i ↦ z (i+1)) : Measure E))
      - ∫ x, f x ∂(avgProb (Finset.range (n+1)) (by simp) z : Measure E)| ≤
        (2 * ‖f‖)/ (n+1) := by
  simp only [avgProb_integral, Finset.card_range, Nat.cast_add, Nat.cast_one, ← sub_div,
    ← Finset.sum_sub_distrib, abs_div, abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  rw [Finset.sum_range_sub (fun k ↦ ∫ x, f x ∂(z k : Measure E))]
  have h (j : ℕ) : |(∫ x, f x ∂(z j : Measure E))| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := (z j : Measure E))
      (Eventually.of_forall <| f.norm_coe_le_norm)
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [h (n+1), h 0])) (by positivity)

/-- Tightness of probability lifts with a given marginal and a compact fibre. -/
lemma isCompact_lifts [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
    [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [PolishSpace H] [CompactSpace H]
    (μ : ProbabilityMeasure E) : IsCompact {z : ProbabilityMeasure (E × H) |
       z.map measurable_fst.aemeasurable = μ} := by
  let S := {z : ProbabilityMeasure (E × H) | z.map measurable_fst.aemeasurable = μ}
  have hc : IsClosed S := isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  rw [show {z : ProbabilityMeasure (E × H) | z.map measurable_fst.aemeasurable = μ} = closure S by exact hc.closure_eq.symm]
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, _, hK, he⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (μ := (μ : Measure E))
    (by simp) hε.ne'
  refine ⟨K ×ˢ (univ : Set H), hK.prod isCompact_univ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  change z.map measurable_fst.aemeasurable = μ at hz
  have hmp : (z : Measure (E × H)).map Prod.fst = (μ : Measure E) := congrArg ProbabilityMeasure.toMeasure hz
  rw [show (K ×ˢ (univ : Set H))ᶜ = Prod.fst ⁻¹' Kᶜ by ext; simp,
    ← Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl, hmp]
  exact (show (μ : Measure E) Kᶜ < ε by simpa only [show (univ \ K : Set E) = Kᶜ by ext; simp] using he).le

def boxProb [MeasurableSpace E] (z : ℕ → ℕ → ProbabilityMeasure E) (n : ℕ) :
    ProbabilityMeasure E :=
  avgProb (Finset.range (n+1)) (by simp) (fun i ↦ avgProb (Finset.range (n+1)) (by simp) (z i))

lemma boxProb_swap [MeasurableSpace E] (z : ℕ → ℕ → ProbabilityMeasure E) (n : ℕ) :
    boxProb z n = boxProb (fun i j ↦ z j i) n := by
  ext1 A hA
  simp only [boxProb, avgProb, ProbabilityMeasure.coe_mk, Measure.smul_apply,
    Measure.finsetSum_apply, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma boxProb_map [MeasurableSpace E] [MeasurableSpace H]
    (z : ℕ → ℕ → ProbabilityMeasure E) (n : ℕ) {f : E → H} (hf : Measurable f) :
    (boxProb z n).map hf.aemeasurable = boxProb (fun i j ↦ (z i j).map hf.aemeasurable) n := by
  simp only [boxProb, avgProb_map _ _ _ hf]

private lemma inv_of_box_tendsto [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E] (z : ℕ → ℕ → ProbabilityMeasure E) {T : E → E} (hT : Continuous T)
    (hzT : ∀ i j, (z i j).map hT.measurable.aemeasurable = z (i+1) j)
    {μ : ProbabilityMeasure E} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hμ : Tendsto (fun k => boxProb z (ψ k)) atTop (𝓝 μ)) :
    μ.map hT.measurable.aemeasurable = μ := by
  apply tendsto_nhds_unique ((ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hμ)
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
  intro f
  let u (n : ℕ) := ∫ x, f x ∂(boxProb z n : Measure E)
  let w (n : ℕ) := ∫ x, f x ∂((boxProb z n).map hT.measurable.aemeasurable : Measure E)
  have he (n : ℕ) : |w n - u n| ≤ (2 * ‖f‖) / (n+1) := by
    dsimp only [w,u]
    rw [boxProb_map z n hT.measurable]
    simp only [hzT, boxProb]
    exact abs_avgProb_integral_shift (fun i => avgProb (Finset.range (n+1)) (by simp) (z i)) n f
  have hd : Tendsto (fun n => w n - u n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ ↦ abs_nonneg _) he
    simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * ‖f‖)
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  simpa only [Function.comp_apply, Pi.add_apply, zero_add, sub_add_cancel, u, w] using
    (hd.comp hψ.tendsto_atTop).add hu

theorem exists_invariant_box_limit [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E] (z : ℕ → ℕ → ProbabilityMeasure E) {T U : E → E}
    (hT : Continuous T) (hU : Continuous U)
    (hzT : ∀ i j, (z i j).map hT.measurable.aemeasurable = z (i+1) j)
    (hzU : ∀ i j, (z i j).map hU.measurable.aemeasurable = z i (j+1))
    (S : Set (ProbabilityMeasure E)) (hc : IsCompact S) (hS : ∀ n, boxProb z n ∈ S) :
    ∃ ν ∈ S, ν.map hT.measurable.aemeasurable = ν ∧ ν.map hU.measurable.aemeasurable = ν := by
  obtain ⟨ν,hν,ψ,hψ,hlim⟩ := hc.tendsto_subseq hS
  refine ⟨ν,hν,inv_of_box_tendsto z hT hzT hψ hlim, inv_of_box_tendsto (fun i j ↦ z j i) hU (fun i j ↦ hzU j i) hψ ?_⟩
  simp_rw [← boxProb_swap z]
  exact hlim

def skew {Ω A X : Type*} (T : Ω → Ω) (t : Ω → A) (act : A × X → X) : Ω × X → Ω × X :=
  fun z => (T z.1, act (t z.1, z.2))

private lemma map_push_twice [MeasurableSpace E] [MeasurableSpace H]
    {S : Type*} [MeasurableSpace S] (z : ProbabilityMeasure E) {f : E → H} {g : H → S}
    (hf : Measurable f) (hg : Measurable g) :
    (z.map hf.aemeasurable).map hg.aemeasurable = z.map (hg.comp hf).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map hg hf

private lemma push_semiconj [MeasurableSpace E] [MeasurableSpace H]
    {p : E → H} {T : E → E} {S : H → H} (hp : Measurable p) (hT : Measurable T)
    (hS : Measurable S) (h : Semiconj p T S) (z : ProbabilityMeasure E) :
    (z.map hp.aemeasurable).map hS.aemeasurable = (z.map hT.aemeasurable).map hp.aemeasurable := by
  simp only [map_push_twice _ hp hS, map_push_twice _ hT hp]
  congr 1
  exact funext (fun x ↦ (h x).symm)

/-- Pull invariance of a law through a map that semiconjugates on a conull set. -/
lemma map_preserving_ae_semiconj [MeasurableSpace E] [MeasurableSpace H]
    {p : E → H} {T : E → E} {S : H → H} (hp : Measurable p) (hT : Measurable T)
    (hS : Measurable S) (ν : ProbabilityMeasure E)
    (h : ∀ᵐ z ∂(ν : Measure E), p (T z) = S (p z)) (inv : ν.map hT.aemeasurable = ν) :
    MeasurePreserving S (ν.map hp.aemeasurable : Measure H) (ν.map hp.aemeasurable : Measure H) := by
  have hν : (ν : Measure E).map T = (ν : Measure E) := congrArg ProbabilityMeasure.toMeasure inv
  refine ⟨hS, ?_⟩
  change Measure.map S (Measure.map p ν) = Measure.map p ν
  rw [Measure.map_map hS hp, ← Measure.map_congr (show p ∘ T =ᵐ[(ν : Measure E)] S ∘ p from h),
    ← Measure.map_map hp hT, hν]

section Codes
variable {Ω X A : Type*}

private abbrev Tape (Ω A : Type*) := (ℕ × ℕ) → Ω × A × A

private def name (T U : Ω → Ω) (t u : Ω → A) (x : Ω) : Tape Ω A :=
  fun ij ↦ let y := T^[ij.1] (U^[ij.2] x); (y, t y, u y)
private def sh1 (w : Tape Ω A) : Tape Ω A := fun ij => w (ij.1+1,ij.2)
private def sh2 (w : Tape Ω A) : Tape Ω A := fun ij => w (ij.1,ij.2+1)
private def dec (w : Tape Ω A) : Ω := (w (0,0)).1
private def copyTape (T U : Ω → Ω) (t u : Ω → A) (z : Ω × X) : Tape Ω A × X :=
  (name T U t u z.1,z.2)
private def readTape (z : Tape Ω A × X) : Ω × X := (dec z.1,z.2)

private lemma measurable_name [MeasurableSpace Ω] [MeasurableSpace A] {T U : Ω → Ω} {t u : Ω → A}
    (hT : Measurable T) (hU : Measurable U) (ht : Measurable t) (hu : Measurable u) :
    Measurable (name T U t u) := by
  apply measurable_pi_lambda
  intro ij
  exact ((hT.iterate ij.1).comp (hU.iterate ij.2)).prodMk <|
    (ht.prodMk hu).comp ((hT.iterate ij.1).comp (hU.iterate ij.2))

private lemma sh1_name {T U : Ω → Ω} (t u : Ω → A) (hc : Function.Commute T U) :
    Semiconj (name T U t u) T sh1 := by
  intro x; funext ⟨i,j⟩
  simp [name, sh1, iterate_succ_apply, (hc.iterate_right j x).symm]

private lemma sh2_name (T U : Ω → Ω) (t u : Ω → A) :
    Semiconj (name T U t u) U sh2 := by
  intro x; funext ⟨i,j⟩; simp [name, sh2, iterate_succ_apply]

theorem exists_invariant_skew_lift [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [PolishSpace A]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [CompactSpace X]
    (x₀ : X) (μ : ProbabilityMeasure Ω) {T U : Ω → Ω}
    (hT : MeasurePreserving T (μ : Measure Ω) μ) (hU : MeasurePreserving U (μ : Measure Ω) μ)
    {t u : Ω → A} (ht : Measurable t) (hu : Measurable u)
    {act : A × X → X} (ha : Continuous act) (hc : Function.Commute (skew T t act) (skew U u act)) :
    ∃ ν : ProbabilityMeasure (Ω × X), ν.map measurable_fst.aemeasurable = μ ∧
      MeasurePreserving (skew T t act) (ν : Measure (Ω × X)) ν ∧
      MeasurePreserving (skew U u act) (ν : Measure (Ω × X)) ν := by
  classical
  obtain ⟨_, _, _⟩ := StandardBorelSpace.polish (α := Ω)
  let p : Ω × X → Tape Ω A × X := copyTape T U t u
  let q : Tape Ω A × X → Ω × X := readTape
  let name' := name T U t u
  let P : Tape Ω A × X → Tape Ω A × X := skew sh1 (fun w ↦ (w (0,0)).2.1) act
  let Q : Tape Ω A × X → Tape Ω A × X := skew sh2 (fun w ↦ (w (0,0)).2.2) act
  let F := skew T t act
  let G := skew U u act
  have hn : Measurable name' := measurable_name hT.measurable hU.measurable ht hu
  have hp : Measurable p := (hn.comp measurable_fst).prodMk measurable_snd
  have hq : Measurable q := by
    change Measurable fun z : Tape Ω A × X => ((z.1 (0,0)).1,z.2)
    fun_prop
  have hF : Measurable F := (hT.measurable.comp measurable_fst).prodMk <|
    ha.measurable.comp ((ht.comp measurable_fst).prodMk measurable_snd)
  have hG : Measurable G := (hU.measurable.comp measurable_fst).prodMk <|
    ha.measurable.comp ((hu.comp measurable_fst).prodMk measurable_snd)
  have hP : Continuous P := by
    change Continuous fun z : Tape Ω A × X => (fun ij : ℕ×ℕ => z.1 (ij.1+1,ij.2), act ((z.1 (0,0)).2.1,z.2))
    fun_prop
  have hQ : Continuous Q := by
    change Continuous fun z : Tape Ω A × X => (fun ij : ℕ×ℕ => z.1 (ij.1,ij.2+1), act ((z.1 (0,0)).2.2,z.2))
    fun_prop
  have hc0 : Function.Commute T U := fun x => congrArg Prod.fst (hc (x,x₀))
  have cP : Semiconj p F P := by
    rintro ⟨x,y⟩; exact Prod.ext (sh1_name t u hc0 x) rfl
  have cQ : Semiconj p G Q := by
    rintro ⟨x,y⟩; exact Prod.ext (sh2_name T U t u x) rfl
  let f₀ : Ω → Ω × X := fun x ↦ (x,x₀)
  have hf₀ : Measurable f₀ := measurable_id.prodMk measurable_const
  let z (i j : ℕ) : ProbabilityMeasure (Ω × X) := μ.map
    (((hF.iterate i).comp ((hG.iterate j).comp hf₀)).aemeasurable)
  let w (i j : ℕ) : ProbabilityMeasure (Tape Ω A × X) := (z i j).map hp.aemeasurable
  have zF (i j : ℕ) : (z i j).map hF.aemeasurable = z (i+1) j := by
    dsimp only [z]; rw [map_push_twice _ ((hF.iterate i).comp ((hG.iterate j).comp hf₀)) hF]; congr 1; ext v : 1
    exact (iterate_succ_apply' F i _).symm
  have zG (i j : ℕ) : (z i j).map hG.aemeasurable = z i (j+1) := by
    dsimp only [z]; rw [map_push_twice _ ((hF.iterate i).comp ((hG.iterate j).comp hf₀)) hG]; congr 1; ext v : 1
    exact ((hc.symm.iterate_right i) (G^[j] (f₀ v))).trans
      (congrArg F^[i] (iterate_succ_apply' G j _).symm)
  have wP (i j : ℕ) : (w i j).map hP.measurable.aemeasurable = w (i+1) j := by
    dsimp only [w]; rw [push_semiconj hp hF hP.measurable cP, zF]
  have wQ (i j : ℕ) : (w i j).map hQ.measurable.aemeasurable = w i (j+1) := by
    dsimp only [w]; rw [push_semiconj hp hG hQ.measurable cQ, zG]
  have zμ (i j : ℕ) : (z i j).map measurable_fst.aemeasurable = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    dsimp only [z, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst ((hF.iterate i).comp ((hG.iterate j).comp hf₀))]
    have cF : Semiconj Prod.fst F T := fun _ ↦ rfl
    have cG : Semiconj Prod.fst G U := fun _ ↦ rfl
    convert ((hT.iterate i).comp (hU.iterate j)).map_eq using 2
    ext x
    exact ((cF.iterate_right i) _).trans (congrArg T^[i] ((cG.iterate_right j) _))
  let μb := μ.map hn.aemeasurable
  have wμ (i j : ℕ) : (w i j).map measurable_fst.aemeasurable = μb := by
    dsimp only [μb,w]; rw [map_push_twice _ hp measurable_fst, ← zμ i j, map_push_twice _ measurable_fst hn]
    rfl
  let S := {η : ProbabilityMeasure (Tape Ω A × X) | η.map measurable_fst.aemeasurable = μb}
  obtain ⟨η, hη, hPη, hQη⟩ := exists_invariant_box_limit w hP hQ wP wQ S (isCompact_lifts μb) <| by
    intro n
    change (boxProb w n).map measurable_fst.aemeasurable = μb
    rw [boxProb_map w n measurable_fst]
    simp [boxProb, wμ]
  have hη0 : (η : Measure (Tape Ω A × X)).map Prod.fst = (μb : Measure (Tape Ω A)) :=
    congrArg ProbabilityMeasure.toMeasure hη
  have htruth : ∀ᵐ z ∂(η : Measure (Tape Ω A × X)), p (q z) = z := by
    have hs : MeasurableSet {b : Tape Ω A | name' (dec b) = b} :=
      measurableSet_eq_fun (hn.comp (measurable_fst.comp (measurable_pi_apply _))) measurable_id
    have ht' : ∀ᵐ b ∂(μb : Measure (Tape Ω A)), name' (dec b) = b :=
      (ae_map_iff hn.aemeasurable hs).2 (Eventually.of_forall (fun _ => rfl))
    rw [← hη0] at ht'
    filter_upwards [(ae_map_iff measurable_fst.aemeasurable hs).1 ht'] with z hz
    exact Prod.ext hz rfl
  refine ⟨η.map hq.aemeasurable, ?_, map_preserving_ae_semiconj hq hP.measurable hF η ?_ hPη,
    map_preserving_ae_semiconj hq hQ.measurable hG η ?_ hQη⟩
  · apply ProbabilityMeasure.toMeasure_injective
    dsimp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst hq]
    change Measure.map (dec ∘ Prod.fst) (η : Measure (Tape Ω A × X)) = _
    have hd : Measurable (dec (Ω := Ω) (A := A)) := measurable_fst.comp (measurable_pi_apply _)
    rw [← Measure.map_map hd measurable_fst, hη0]
    dsimp only [μb,ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hd hn]; exact Measure.map_id
  · filter_upwards [htruth] with z hz
    conv_lhs => rw [← hz, ← cP (q z)]
    rfl
  · filter_upwards [htruth] with z hz
    conv_lhs => rw [← hz, ← cQ (q z)]
    rfl

end Codes
end
end Erdos101.CompactLift

namespace Erdos101.CompactLift
open MeasureTheory
theorem exists_invariant_discrete_skew_lift {Ω A X : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [TopologicalSpace A] [DiscreteTopology A] [Countable A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [CompactSpace X]
    (x₀ : X) (μ : ProbabilityMeasure Ω) {T U : Ω → Ω}
    (hT : MeasurePreserving T (μ : Measure Ω) μ) (hU : MeasurePreserving U (μ : Measure Ω) μ)
    {t u : Ω → A} (ht : Measurable t) (hu : Measurable u)
    {act : A × X → X} (ha : ∀ a, Continuous (fun x ↦ act (a,x)))
    (hc : Function.Commute (skew T t act) (skew U u act)) :
    ∃ ν : ProbabilityMeasure (Ω × X), ν.map measurable_fst.aemeasurable = μ ∧
      MeasurePreserving (skew T t act) (ν : Measure (Ω × X)) ν ∧
      MeasurePreserving (skew U u act) (ν : Measure (Ω × X)) ν :=
  exists_invariant_skew_lift x₀ μ hT hU ht hu (continuous_prod_of_discrete_left.2 ha) hc

end Erdos101.CompactLift
