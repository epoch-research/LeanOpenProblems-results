import Submission.OrdinaryMacro1
import Submission.Scratch.PairOrdinary20
/-!
# Stable transfer for the actual ordinary all-name pair screen
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.StablePair20
section Relative
variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X]
  [MeasurableSpace K] [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [BorelSpace K]
  {p : ℕ → ProbabilityMeasure (X × K)} {μ : ProbabilityMeasure (X × K)} {P : ProbabilityMeasure X}
theorem tendsto_lintegral_bounded (hw : Tendsto p atTop (𝓝 μ))
    (hP : ∀ n, (p n).map measurable_fst.aemeasurable = P) {f : X × K → ℝ≥0}
    (hm : Measurable f) (hc : ∀ x, Continuous fun k => f (x,k)) {C : ℝ≥0} (hb : ∀ z, f z ≤ C) :
    Tendsto (fun n => ∫⁻ z, (f z : ℝ≥0∞) ∂(p n : Measure (X × K))) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂(μ : Measure (X × K)))) := by
  have hnr (z : X × K) : ‖(f z : ℝ)‖ ≤ (C : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (f z).coe_nonneg]; exact_mod_cast hb z
  have hi (ν : ProbabilityMeasure (X × K)) : Integrable (fun z => (f z : ℝ)) (ν : Measure (X × K)) :=
    Integrable.of_bound hm.coe_nnreal_real.aestronglyMeasurable C (ae_of_all _ hnr)
  have h := E101Relative.tendsto_integral_of_fiber_continuous hw hP (f := fun z => (f z : ℝ))
    (fun _ => (hm.coe_nnreal_real.comp measurable_prodMk_right).aemeasurable)
    (ae_of_all _ fun x => NNReal.continuous_coe.comp (hc x)) (integrable_const (C : ℝ))
    (ae_of_all _ fun x k => hnr (x,k))
  simpa only [Function.comp_def, ← lintegral_coe_eq_integral f (hi _)] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
theorem tendsto_counted_restrict {ι : Type*} [Countable ι] (hw : Tendsto p atTop (𝓝 μ))
    (hP : ∀ n, (p n).map measurable_fst.aemeasurable = P) (E : ι → Set X) (hE : ∀ q, MeasurableSet (E q))
    (hmean : ∑' q, (P : Measure X) (E q) ≠ ∞) {T : Set K} (hT : IsClopen T) (f : ι → X × K → ℝ≥0)
    (hm : ∀ q, Measurable (f q)) (hc : ∀ q x, Continuous fun k => f q (x,k))
    {C : ℝ≥0} (hb : ∀ q z, f q z ≤ C) :
    Tendsto (fun n => ∫⁻ z in Prod.snd ⁻¹' T, ∑' q, (Prod.fst ⁻¹' E q).indicator
      (fun w => (f q w : ℝ≥0∞)) z ∂(p n : Measure (X × K))) atTop
      (𝓝 (∫⁻ z in Prod.snd ⁻¹' T, ∑' q, (Prod.fst ⁻¹' E q).indicator
        (fun w => (f q w : ℝ≥0∞)) z ∂(μ : Measure (X × K)))) := by
  classical
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let G : Set (X × K) := Prod.snd ⁻¹' T
  have hG : MeasurableSet G := measurable_snd hT.isClosed.measurableSet
  let v (q : ι) := (Prod.fst ⁻¹' E q).indicator (f q)
  let u (q : ι) := G.indicator (v q)
  have hv q : Measurable (v q) := (hm q).indicator (measurable_fst (hE q))
  have hu q : Measurable (u q) := (hv q).indicator hG
  have huv q z : u q z ≤ v q z := indicator_le_self _ _ _
  have hvf q z : v q z ≤ f q z := indicator_le_self _ _ _
  have huc q x : Continuous fun k => u q (x,k) := by
    change Continuous (fun k => G.indicator (v q) (Prod.mk x k))
    simp_rw [← indicator_comp_right]
    apply hT.continuous_indicator
    by_cases hx : x ∈ E q
    · simpa [v,Function.comp_def,hx] using hc q x
    · simpa [v,Function.comp_def,hx] using (continuous_const : Continuous (fun _ : K => (0 : ℝ≥0)))
  let Y (ν : ProbabilityMeasure (X × K)) (q : ι) := ∫⁻ z, (u q z : ℝ≥0∞) ∂(ν : Measure (X × K))
  have ht q : Tendsto (fun n => Y (p n) q) atTop (𝓝 (Y μ q)) :=
    tendsto_lintegral_bounded hw hP (hu q) (huc q) fun z => (huv q z).trans ((hvf q z).trans (hb q z))
  have hdom n q : Y (p n) q ≤ (C : ℝ≥0∞) * (P : Measure X) (E q) := by
    calc Y (p n) q ≤ ∫⁻ z, (Prod.fst ⁻¹' E q).indicator (fun _ => (C : ℝ≥0∞)) z ∂(p n : Measure (X × K)) := by
           apply lintegral_mono; intro z
           apply le_trans (ENNReal.coe_le_coe.mpr (huv q z))
           by_cases hz : z.1 ∈ E q <;> simp [v,hz,hb q z]
         _ = _ := by
           rw [lintegral_indicator_const (measurable_fst (hE q))]
           have mp : MeasurePreserving Prod.fst (p n : Measure (X × K)) (P : Measure X) :=
             ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hP n)⟩
           rw [mp.measure_preimage (hE q).nullMeasurableSet]
  have hsum (ν : ProbabilityMeasure (X × K)) :
      (∫⁻ z in G, ∑' q, (Prod.fst ⁻¹' E q).indicator (fun w => (f q w : ℝ≥0∞)) z ∂(ν : Measure (X × K))) =
        ∑' q, Y ν q := by
    rw [lintegral_tsum (fun q => (((hm q).coe_nnreal_ennreal).indicator (measurable_fst (hE q))).aemeasurable)]
    congr 1; funext q
    simp only [Y,u,v,ENNReal.coe_indicator,lintegral_indicator hG]
  dsimp only [G] at hsum
  simp only [hsum]
  have hdct := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure ι))
    (F := fun n q => Y (p n) q) (f := Y μ) (fun q => (C : ℝ≥0∞) * (P : Measure X) (E q))
    (fun _ => measurable_of_countable _) (fun n => ae_of_all _ (hdom n))
    (by rw [lintegral_count,ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hmean)
    (ae_of_all _ ht)
  simpa only [lintegral_count] using hdct
end Relative
open PairAperture PairAperture.Ordinary
open SitePalm (Plane)
open E101MacroReroot1 (Window State Source law record law_fst measurable_record)
open E101OrdinaryMacro1 (skew IsRowLimit)
open E101RosterSelect1 (Cell Mark)
abbrev Vel (D : ℝ) := Cell D × Cell D
abbrev Root (W : Window) (Ω H : Type*) (D : ℝ) := State W Ω H (Mark ℕ D)
abbrev accepted {W : Window} {Ω H : Type*} {D : ℝ} (T : Set H) : Set (Root W Ω H D) :=
  {z | z.2.1 ∈ T}
variable {Ω H A B : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [PolishSpace Ω] [BorelSpace Ω]
  [AddAction Plane Ω] {P : ProbabilityMeasure Ω}
  {O : Ordinary29.OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)}
  [TopologicalSpace H] [MeasurableSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]
  [TopologicalSpace A] [MeasurableSpace A] [SecondCountableTopology A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [SecondCountableTopology B] [BorelSpace B]
  {j l : Fin 4} {m : C(A,ℝ)} {k : C(B,ℝ)} (L : Lane O j m) (J : Lane O l k)
  {D : ℝ} {W : Window} {S : ℕ → Source Ω H (Mark ℕ D)} {R : ℕ → ℝ} {φ : ℕ → ℕ}
  {μ : ProbabilityMeasure (Root W Ω H D)}
def hitSet (q : NamePair) : Set Ω :=
  {ω | q ∈ hits (L.names ω (fun _ => ())) (J.names ω (fun _ => ())) m k 0}
omit [SecondCountableTopology A] [SecondCountableTopology B] in
theorem measurableSet_hitSet (q : NamePair) : MeasurableSet (hitSet L J q) :=
  measurableSet_hit (names_borel L (fun _ => measurable_const)) (names_borel J (fun _ => measurable_const))
    m.continuous.measurable k.continuous.measurable q
omit [SecondCountableTopology A] [SecondCountableTopology B] in
theorem mean_unitCount : (∫⁻ ω, unitCount L J ω ∂(P : Measure Ω)) = ∑' q, (P : Measure Ω) (hitSet L J q) := by
  classical
  change (∫⁻ ω, ∑' q, (hitSet L J q).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(P : Measure Ω)) = _
  rw [lintegral_tsum (fun q => (measurable_const.indicator (measurableSet_hitSet L J q)).aemeasurable)]
  simp only [lintegral_indicator_const (measurableSet_hitSet L J _), one_mul]
omit [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]
  [SecondCountableTopology A] [SecondCountableTopology B] in
theorem uniform_pair_tail (hmean : (∫⁻ ω, unitCount L J ω ∂(P : Measure Ω)) ≠ ∞) (C : ℝ≥0)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ F : Finset NamePair in atTop,
    ∀ (ν : ProbabilityMeasure (Root W Ω H D)), ν.map measurable_fst.aemeasurable = P →
    ∀ (G : Set (Root W Ω H D)) (f : NamePair → Root W Ω H D → ℝ≥0∞), (∀ q z, f q z ≤ C) →
      (∫⁻ z in G, ∑' q : {p // p ∉ F}, (Prod.fst ⁻¹' hitSet L J q.1).indicator (f q.1) z ∂(ν : Measure _)) < ε := by
  classical
  let bill (q : NamePair) : ℝ≥0∞ := C * (P : Measure Ω) (hitSet L J q)
  have hf : ∑' q, bill q ≠ ∞ := by
    rw [show (∑' q, bill q) = (C : ℝ≥0∞) * ∑' q, (P : Measure Ω) (hitSet L J q) from ENNReal.tsum_mul_left,
      ← mean_unitCount L J]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hmean
  filter_upwards [(ENNReal.tendsto_tsum_compl_atTop_zero hf).eventually_lt_const hε] with F hF ν hν G f hb
  apply lt_of_le_of_lt _ hF
  let v (q : NamePair) : Root W Ω H D → ℝ≥0∞ := (Prod.fst ⁻¹' hitSet L J q).indicator (fun _ => (C : ℝ≥0∞))
  have hv (q : NamePair) : Measurable (v q) :=
    measurable_const.indicator (measurable_fst (measurableSet_hitSet L J q))
  have hmp : MeasurePreserving Prod.fst (ν : Measure (Root W Ω H D)) (P : Measure Ω) :=
    ⟨measurable_fst,congrArg ProbabilityMeasure.toMeasure hν⟩
  calc _ ≤ ∫⁻ z, ∑' q : {p // p ∉ F}, v q.1 z ∂(ν : Measure (Root W Ω H D)) := by
         apply lintegral_mono' Measure.restrict_le_self
         intro z; apply ENNReal.tsum_le_tsum; intro q
         by_cases hz : z.1 ∈ hitSet L J q.1 <;> simp [v,hz,hb]
       _ = _ := by
         rw [lintegral_tsum (fun q : {p // p ∉ F} => (hv q.1).aemeasurable)]
         congr 1; funext q
         dsimp only [v,bill]
         rw [lintegral_indicator_const (measurable_fst (measurableSet_hitSet L J q.1)),
           hmp.measure_preimage (measurableSet_hitSet L J q.1).nullMeasurableSet]
abbrev rootNames (z : Root W Ω H D) := L.names z.1 z.2.2.2
omit [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H]
  [SecondCountableTopology A] [BorelSpace A] in
theorem borel_rootNames : BorelNames (rootNames (W := W) (H := H) (D := D) L) := by
  have h := names_borel L (w := fun _ _ => ()) (fun _ => measurable_const)
  exact ⟨fun i => (h.active i).preimage measurable_fst,fun i => (L.meas i).comp measurable_fst,
    fun i => (O.layout.hb i).comp measurable_fst,fun i => (measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))⟩
abbrev Test (H A B : Type*) [TopologicalSpace H] [TopologicalSpace A] [TopologicalSpace B] (D : ℝ) :=
  (H × (Plane × Tag A B (Vel D) (Vel D))) →ᵇ ℝ≥0
abbrev readTest (g : Test H A B D) (z : Root W Ω H D) :=
  localRead (rootNames L z) (rootNames J z) m k (fun u => (g (z.2.1,W.decode z.2.2.1,u) : ℝ≥0∞))
omit [MetrizableSpace H] [CompactSpace H] in
theorem measurable_readTest (g : Test H A B D) : Measurable (readTest (W := W) L J g) := by
  apply measurable_localRead (borel_rootNames L) (borel_rootNames J) m.continuous.measurable k.continuous.measurable
  apply g.continuous.measurable.coe_nnreal_ennreal.comp
  exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
    ((W.continuous_decode.measurable.comp (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_fst)))).prodMk measurable_snd)
theorem stable_law (row : IsRowLimit O W S R φ μ) (T : Set H) (hT : IsClopen T)
    (hmean : (∫⁻ ω, unitCount L J ω ∂(P : Measure Ω)) ≠ ∞) (g : Test H A B D) :
    Tendsto (fun n => ∫⁻ z in accepted T, readTest L J g z
      ∂(law W (skew O D) P (S (φ n)) (R (φ n)) : Measure (Root W Ω H D))) atTop
      (𝓝 (∫⁻ z in accepted T, readTest L J g z ∂(μ : Measure (Root W Ω H D)))) := by
  obtain ⟨C,hC⟩ := g.isBounded_range.bddAbove
  let f (q : NamePair) (z : Root W Ω H D) : ℝ≥0 :=
    g (z.2.1,W.decode z.2.2.1,tag (rootNames L z) (rootNames J z) q)
  have hf q : Measurable (f q) := g.continuous.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
    ((W.continuous_decode.measurable.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
    (measurable_tag (borel_rootNames L) (borel_rootNames J) q)))
  have hc q (x : Ω) : Continuous (fun b => f q (x,b)) := by
    apply g.continuous.comp
    change Continuous (fun b : H × W.Site × Mark ℕ D =>
      (b.1,W.decode b.2.1,((L.lab x q.1,J.lab x q.2),b.2.2 q.1,b.2.2 q.2)))
    fun_prop
  exact tendsto_counted_restrict row.weak (fun n => law_fst W (skew O D) P (S (φ n)) O.preserving (R (φ n)))
    (hitSet L J) (measurableSet_hitSet L J) ((mean_unitCount L J) ▸ hmean)
    (T := Prod.fst ⁻¹' T) (hT.preimage continuous_fst) f hf hc (C := C) (fun _ _ => hC (mem_range_self _))
omit [TopologicalSpace H] [MetrizableSpace H] [CompactSpace H] [BorelSpace H] in
theorem law_restrict_accepted (s : Source Ω H (Mark ℕ D)) (r : ℝ) {T : Set H} (hT : MeasurableSet T) :
    (law W (skew O D) P s r : Measure (Root W Ω H D)).restrict (accepted T) =
      (((P : Measure Ω).restrict (s.h ⁻¹' T)).prod (W.siteLaw : Measure Plane)).map
        (record W (skew O D) s r) := by
  let recordMap := record W (skew O D) s r
  have hrec := measurable_record W (skew O D) s r
  have hg : MeasurableSet (accepted (W := W) (Ω := Ω) (D := D) T) :=
    hT.preimage (measurable_fst.comp measurable_snd)
  have he : recordMap ⁻¹' accepted T = (s.h ⁻¹' T) ×ˢ (univ : Set Plane) := by
    ext z; change _ ↔ _ ∧ _ ∈ univ; simp only [mem_univ, and_true]; rfl
  change (Measure.map recordMap ((P : Measure Ω).prod (W.siteLaw : Measure Plane))).restrict _ = _
  rw [Measure.restrict_map hrec hg, he, ← Measure.restrict_prod_eq_prod_univ]
omit [MetrizableSpace H] [CompactSpace H] in
theorem finite_read (s : Source Ω H (Mark ℕ D)) (r : ℝ) (keep : Ω → Finset ℕ)
    {T : Set H} (hT : MeasurableSet T) (g : Test H A B D) :
    (∫⁻ z in accepted T, readTest L J g z ∂(law W (skew O D) P s r : Measure (Root W Ω H D))) =
      mean ((P : Measure Ω).restrict (s.h ⁻¹' T)) W.domain (fun ω x =>
        live (L.cut r ω (keep ω) (s.w ω)) (J.cut r ω (keep ω) (s.w ω)) x
          (fun u => (g (s.h ω,x,u) : ℝ≥0∞))) := by
  have hf := measurable_readTest (W := W) L J g
  have hr := measurable_record W (skew O D) s r
  rw [law_restrict_accepted s r hT, lintegral_map hf hr, lintegral_prod (fun z => readTest L J g (record W (skew O D) s r z)) (hf.comp hr).aemeasurable]
  apply lintegral_congr; intro ω
  apply lintegral_congr_ae
  filter_upwards [W.ae_mem_domain] with x hx
  change localRead _ _ _ _ (fun u => (g (s.h ω,W.decode (W.encode x),u) : ℝ≥0∞)) = _
  rw [W.decode_encode_of_mem hx]; rfl
abbrev counted (μ : ProbabilityMeasure (Root W Ω H D)) (T : Set H) :=
  actual ((μ : Measure (Root W Ω H D)).restrict (accepted T)) (fun z => z.2.1)
    (fun z => W.decode z.2.2.1) (rootNames L) (rootNames J) m k
section Gate
variable [PseudoMetrizableSpace A] [PseudoMetrizableSpace B] [Nonempty A] [Nonempty B] [Nonempty (Vel D)]
variable {T : Set H} (hT : IsClopen T) (hmean : (∫⁻ ω, unitCount L J ω ∂(P : Measure Ω)) ≠ ∞)
  {keep : ℕ → Ω → Finset ℕ} {C : ℝ} {hC : 0 ≤ C} {hR : ∀ n, 0 < R (φ n)}
  {hkeep : ∀ n, Measurable (keep n)}
variable {hcap : ∀ n, ∀ᵐ ω ∂(P : Measure Ω), ω ∈ ((S (φ n)).h ⁻¹' T) →
    (slotSlab O j (R (φ n)) ω).card / R (φ n) ≤ C ∧ (slotSlab O l (R (φ n)) ω).card / R (φ n) ≤ C}
  {hbad : ∀ i ∈ ({j,l} : Finset (Fin 4)), ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun n =>
    (((S (φ n)).h ⁻¹' T)).indicator (fun a => ((slotSlab O i (R (φ n)) a \ keep n a).card : ℝ)/R (φ n)) ω) atTop (𝓝 0)}
  {sep : ∀ a b, m a ≠ k b}
variable (sc : PairAperture.Screen H (gatedInput L J (r := fun n => R (φ n)) hR W.domain
    (E := fun n => (S (φ n)).h ⁻¹' T) (fun n => hT.isClosed.measurableSet.preimage (S (φ n)).measurable_h)
    hmean keep hkeep (fun n => (S (φ n)).w) (fun n => (S (φ n)).w) hC hcap hbad) sep)
theorem stable_eval (row : IsRowLimit O W S R φ μ)
    (hv : ∀ n, sc.v n =ᵐ[(P : Measure Ω).restrict (((S (φ n)).h ⁻¹' T))] (S (φ n)).h)
    (g : Test H A B D) : Tendsto (fun n => sc.eval n (fun z => g z)) atTop
      (𝓝 (∫⁻ z in accepted T, readTest L J g z ∂(μ : Measure (Root W Ω H D)))) := by
  apply (stable_law L J row T hT hmean g).congr
  intro n
  rw [finite_read L J (S (φ n)) (R (φ n)) (keep n) hT.isClosed.measurableSet]
  apply lintegral_congr_ae
  filter_upwards [hv n] with x hx
  rw [hx]; rfl
theorem identified_rowLimit [Nonempty H] (row : IsRowLimit O W S R φ μ)
    (hv : ∀ n, sc.v n =ᵐ[(P : Measure Ω).restrict (((S (φ n)).h ⁻¹' T))] (S (φ n)).h)
    (hr : Tendsto R atTop atTop) (hi : W.domain ⊆ FrozenPair.diamond O.M) :
    counted L J μ T = (sc.target : Measure _) :=
  identified_actual sc (hr.comp row.strict.tendsto_atTop) W.measurable hi W.pos.ne' W.finite_volume _
    (measurable_fst.comp measurable_snd) (W.continuous_decode.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))) (borel_rootNames L) (borel_rootNames J)
    (stable_eval L J hT hmean sc row hv)
theorem screen_law (row : IsRowLimit O W S R φ μ)
    (hv : ∀ n, sc.v n =ᵐ[(P : Measure Ω).restrict ((S (φ n)).h ⁻¹' T)] (S (φ n)).h) :
    sc.τ = (μ.map (measurable_fst.comp measurable_snd).aemeasurable).toFiniteMeasure.restrict T := by
  let η := μ.map (measurable_fst.comp measurable_snd).aemeasurable
  have ht : Tendsto (fun n => P.map (S (φ n)).measurable_h.aemeasurable) atTop (𝓝 η) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ row.weak
      (continuous_fst.comp continuous_snd : Continuous (fun z : Root W Ω H D => z.2.1))
    simpa only [E101MacroReroot1.law_spectator] using h
  apply tendsto_nhds_unique sc.limit
  apply (FrozenPair.tendsto_restrict (S := T) ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto η).comp ht)
    hT.isClosed.measurableSet (by rw [hT.frontier_eq]; exact measure_empty)).congr
  intro n
  apply FiniteMeasure.toMeasure_injective
  change ((P : Measure Ω).map (S (φ n)).h).restrict T = ((P : Measure Ω).restrict ((S (φ n)).h ⁻¹' T)).map (sc.v n)
  rw [Measure.restrict_map (S (φ n)).measurable_h hT.isClosed.measurableSet]
  exact Measure.map_congr (hv n).symm
theorem success_passive (row : IsRowLimit O W S R φ μ)
    (hv : ∀ n, sc.v n =ᵐ[(P : Measure Ω).restrict ((S (φ n)).h ⁻¹' T)] (S (φ n)).h) :
    MeasurePreserving (fun z : Root W Ω H D => (z.2.1, W.decode z.2.2.1))
      ((μ : Measure (Root W Ω H D)).restrict (accepted T)) ((sc.τ : Measure H).prod W.siteLaw) := by
  let η := μ.map (measurable_fst.comp measurable_snd).aemeasurable
  have h₁ : MeasurePreserving (E101MacroReroot1.passive W) (μ : Measure (Root W Ω H D))
      ((η : Measure H).prod (W.compactSiteLaw : Measure W.Site)) :=
    ⟨E101MacroReroot1.measurable_passive W,congrArg ProbabilityMeasure.toMeasure row.passiveLaw⟩
  have dec : MeasurePreserving W.decode (W.compactSiteLaw : Measure W.Site) (W.siteLaw : Measure Plane) :=
    ⟨W.continuous_decode.measurable,congrArg ProbabilityMeasure.toMeasure W.decode_compactSiteLaw⟩
  have h₂ := ((MeasurePreserving.id (η : Measure H)).prod dec).comp h₁
  have h₃ := h₂.restrict_preimage ((hT.isClosed.measurableSet).preimage (measurable_fst (β := Plane)))
  rw [screen_law L J hT hmean sc row hv]
  change MeasurePreserving _ _ (((η : Measure H).restrict T).prod (W.siteLaw : Measure Plane))
  rw [Measure.restrict_prod_eq_prod_univ, Set.prod_univ]; exact h₃
end Gate
end Erdos101.StablePair20
