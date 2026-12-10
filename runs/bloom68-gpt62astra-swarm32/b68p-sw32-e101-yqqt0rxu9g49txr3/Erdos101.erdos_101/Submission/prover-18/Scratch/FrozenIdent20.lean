import Submission.Scratch.FrozenRoster20
/-! Stability of random gated unary marginals and simultaneous normalized identities on a
frozen spectator. The law of the spectator converges, not the spectator itself. -/
noncomputable section
open MeasureTheory Filter Set Topology TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.FrozenIdent
open FrozenPair SitePalm
section Clusters
variable {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H]
  [MetrizableSpace H] [CompactSpace H]
theorem ae_mem_closed_of_clusters (P : ProbabilityMeasure Ω) {v : ℕ → Ω → H}
    (hv : ∀ n, Measurable (v n)) {τ : ProbabilityMeasure H}
    (hτ : Tendsto (fun n ↦ P.map (hv n).aemeasurable) atTop (𝓝 τ))
    {s : Set H} (hs : IsClosed s)
    (h : ∀ᵐ ω ∂(P : Measure Ω), ∀ (p : ℕ → ℕ), Tendsto p atTop atTop → ∀ y,
      Tendsto (fun j ↦ v (p j) ω) atTop (𝓝 y) → y ∈ s) :
    ∀ᵐ y ∂(τ : Measure H), y ∈ s := by
  let := TopologicalSpace.metrizableSpaceMetric H
  have hs' : s.Nonempty := by
    obtain ⟨ω,hω⟩ := h.exists
    obtain ⟨y,_,p,hp,hy⟩ := isCompact_univ.tendsto_subseq (x:=fun n ↦ v n ω) (fun _ ↦ mem_univ _)
    exact ⟨y,hω p hp.tendsto_atTop y hy⟩
  let d : H →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨(Metric.infDist · s),Metric.continuous_infDist_pt s⟩
  have hd (y : H) : d y = Metric.infDist y s := rfl
  have h0 : ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun n ↦ d (v n ω)) atTop (𝓝 0) := by
    filter_upwards [h] with ω hω
    apply Filter.tendsto_of_subseq_tendsto; intro p hp
    obtain ⟨y,_,q,hq,hy⟩ := isCompact_univ.tendsto_subseq (x:=fun n ↦ v (p n) ω) (fun _ ↦ mem_univ _)
    have hdy := Metric.infDist_zero_of_mem <| hω (p ∘ q) (hp.comp hq.tendsto_atTop) _ hy
    refine ⟨q,?_⟩
    rw [← (show d y = 0 from hdy)]
    exact (d.continuous.tendsto y).comp hy
  have hlim := tendsto_integral_of_dominated_convergence (μ:=(P : Measure Ω)) (f:=fun _ ↦ (0:ℝ))
    (fun _ ↦ ‖d‖) (fun n ↦ (d.continuous.measurable.comp (hv n)).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall fun ω ↦ d.norm_coe_le_norm (v n ω)) h0
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hτ d
  have heq (n : ℕ) : (∫ y, d y ∂(P.map (hv n).aemeasurable)) = ∫ ω, d (v n ω) ∂P :=
    integral_map (hv n).aemeasurable d.continuous.aestronglyMeasurable
  simp only [heq] at hweak
  have hzero : (∫ y, d y ∂τ) = 0 := by simpa using tendsto_nhds_unique hweak hlim
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ Metric.infDist_nonneg) (d.integrable _)).mp hzero).mono
    (fun y hy ↦ (hs.mem_iff_infDist_zero hs').mpr hy)
theorem ae_forall_on_flag (P : ProbabilityMeasure Ω) {v : ℕ → Ω → H}
    (hv : ∀ n, Measurable (v n)) {τ : ProbabilityMeasure H}
    (hτ : Tendsto (fun n ↦ P.map (hv n).aemeasurable) atTop (𝓝 τ))
    (flag : C(H,Bool)) {s : Set H} (hs : IsClosed s)
    (h : ∀ᵐ ω ∂(P : Measure Ω), ∀ (p : ℕ → ℕ), Tendsto p atTop atTop → ∀ y,
      Tendsto (fun j ↦ v (p j) ω) atTop (𝓝 y) →
      (∀ᶠ j in atTop, flag (v (p j) ω) = true) → y ∈ s) :
    ∀ᵐ y ∂(τ : Measure H), flag y = true → y ∈ s := by
  have hcl : IsClosed {y | flag y ≠ true} := by
    change IsClosed (flag ⁻¹' ({true} : Set Bool)ᶜ)
    exact (isOpen_discrete _).isClosed_compl.preimage flag.continuous
  have hh := ae_mem_closed_of_clusters P hv hτ (hcl.union hs) ?_
  · exact hh.mono fun y hy hY ↦ hy.resolve_left (by simp [hY])
  filter_upwards [h] with ω hω
  intro p hp y hy
  by_cases hY : flag y = true
  · right; apply hω p hp y hy
    exact ((flag.continuous.tendsto y).comp hy).eventually ((isOpen_discrete ({true} : Set Bool)).mem_nhds hY)
  · exact Or.inl hY
end Clusters
section Roster
variable {I E : Type*} [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
theorem pointLaw_sub_bound [DecidableEq I] (s t : Finset I) (ht : t ⊆ s)
    (a : ℝ≥0) (z : I → E) (f : E →ᵇ ℝ) :
    |(∫ x, f x ∂(pointLaw s a z)) - ∫ x, f x ∂(pointLaw t a z)| ≤
      ‖f‖ * ((a : ℝ) * (s \ t).card) := by
  rw [integral_pointLaw _ _ _ f.continuous.measurable, integral_pointLaw _ _ _ f.continuous.measurable,
    ← mul_sub, ← Finset.sum_sdiff_eq_sub ht, abs_mul, abs_of_nonneg a.coe_nonneg]
  calc
    _ ≤ a * ∑ _i ∈ s \ t, ‖f‖ := by
      gcongr
      calc |∑ i ∈ s \ t, f (z i)| ≤ ∑ i ∈ s \ t, |f (z i)| := Finset.abs_sum_le_sum_abs _ _
           _ ≤ _ := Finset.sum_le_sum fun i _ ↦ f.norm_coe_le_norm (z i)
    _ = _ := by simp; ring
theorem tendsto_keep {ι : Type*} {F : Filter ι} {J : ι → Type*} [∀ j, DecidableEq (J j)]
    (s t : ∀ j, Finset (J j)) (a : ι → ℝ≥0) (z : ∀ j, J j → E)
    {lim₀ : FiniteMeasure E} (hS : Tendsto (fun j ↦ pointLaw (s j) (a j) (z j)) F (𝓝 lim₀))
    (hT : ∀ᶠ j in F, t j ⊆ s j) (hLost : Tendsto (fun j ↦ (a j : ℝ) * ((s j) \ (t j)).card) F (𝓝 0)) :
    Tendsto (fun j ↦ pointLaw (t j) (a j) (z j)) F (𝓝 lim₀) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto] at hS ⊢
  intro f
  have hz := (tendsto_const_nhds (x:=‖f‖) (f:=F)).mul hLost
  rw [mul_zero] at hz
  have hdiff : Tendsto (fun j ↦ (∫ x, f x ∂(pointLaw (s j) (a j) (z j))) -
      ∫ x, f x ∂(pointLaw (t j) (a j) (z j))) F (𝓝 0) :=
    squeeze_zero_norm' (hT.mono fun j hj ↦ pointLaw_sub_bound _ _ hj _ _ f) hz
  convert (hS f).sub hdiff using 1 <;> simp
end Roster
section Moment
variable {H J : Type*} [TopologicalSpace H] [Fintype J] {Z : J → Type*}
  [∀ j, TopologicalSpace (Z j)] [∀ j, MeasurableSpace (Z j)] [∀ j, OpensMeasurableSpace (Z j)]
def total (M : ∀ j, C(H,FiniteMeasure (Z j))) (f : ∀ j, Z j →ᵇ ℝ) : C(H,ℝ) where
  toFun h := ∑ j, ∫ z, f j z ∂(M j h)
  continuous_toFun := by
    apply continuous_finsetSum; intro j _
    exact (FiniteMeasure.continuous_integral_boundedContinuousFunction (f j)).comp (M j).continuous
theorem total_pointLaw {L : J → Type*} (t : ∀ j, Finset (L j)) (a : ℝ≥0) (z : ∀ j, L j → Z j)
    (M : ∀ j, C(H,FiniteMeasure (Z j))) (f : ∀ j, Z j →ᵇ ℝ) (h : H)
    (hm : ∀ j, M j h = pointLaw (t j) a (z j)) :
    total M f h = a * ∑ j, ∑ i ∈ t j, f j (z j i) := by
  dsimp [total]; simp_rw [hm, integral_pointLaw _ _ _ (f _).continuous.measurable]; rw [Finset.mul_sum]
end Moment
section Random
variable {Ω H J Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H]
  [MetrizableSpace H] [CompactSpace H] [Fintype J]
  {Z Y : J → Type*} [∀ j, TopologicalSpace (Z j)] [∀ j, MeasurableSpace (Z j)] [∀ j, OpensMeasurableSpace (Z j)]
  [∀ j, TopologicalSpace (Y j)] [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)] [∀ j, HasOuterApproxClosed (Y j)]
theorem frozen_gate (P : ProbabilityMeasure Ω) {v : ℕ → Ω → H} (hv : ∀ n, Measurable (v n))
    {τ : ProbabilityMeasure H} (hτ : Tendsto (fun n ↦ P.map (hv n).aemeasurable) atTop (𝓝 τ))
    (flag : C(H,Bool)) (M : ∀ j, C(H,FiniteMeasure (Z j))) (π : ∀ j, C(Z j,Y j)) (target : ∀ j, FiniteMeasure (Y j))
    {L : ℕ → Ω → J → Type*} [∀ n ω j, DecidableEq (L n ω j)] (full keep : ∀ n ω j, Finset (L n ω j))
    (a : ℕ → ℝ≥0) (z : ∀ n ω j, L n ω j → Z j) (energy : ∀ j, Z j →ᵇ ℝ) (test : Θ → ∀ j, Z j →ᵇ ℝ)
    (hfull : ∀ᵐ ω ∂(P : Measure Ω), ∀ j,
      Tendsto (fun n ↦ pointLaw (full n ω j) (a n) (fun i ↦ π j (z n ω j i))) atTop (𝓝 (target j)))
    (hlost : ∀ᵐ ω ∂(P : Measure Ω), ∀ j,
      Tendsto (fun n ↦ if flag (v n ω) = true then (a n : ℝ)*((full n ω j) \ (keep n ω j)).card else 0) atTop (𝓝 0))
    (hfit : ∀ n, ∀ᵐ ω ∂(P : Measure Ω), flag (v n ω) = true →
      (∀ j, keep n ω j ⊆ full n ω j ∧ M j (v n ω) = pointLaw (keep n ω j) (a n) (z n ω j)) ∧
      (a n : ℝ) * (∑ j, ∑ i ∈ keep n ω j, energy j (z n ω j i)) = 1 ∧
      (∀ θ, (a n : ℝ) * (∑ j, ∑ i ∈ keep n ω j, test θ j (z n ω j i)) = 0)) :
    ∀ᵐ h ∂(τ : Measure H), flag h = true → (∀ j, (M j h).map (π j) = target j) ∧
      total M energy h = 1 ∧ (∀ θ, total M (test θ) h = 0) := by
  let s := {h : H | (∀ j, (M j h).map (π j) = target j) ∧
    total M energy h = 1 ∧ ∀ θ, total M (test θ) h = 0}
  have hclosed : IsClosed s := by
    dsimp [s]
    apply IsClosed.inter
    · change IsClosed {h : H | ∀ j, (M j h).map (π j) = target j}
      rw [show {h : H | ∀ j, (M j h).map (π j) = target j} = (⋂ j, {h | (M j h).map (π j) = target j}) by ext x; simp]
      exact isClosed_iInter fun j ↦ isClosed_eq ((FiniteMeasure.continuous_map (π j).continuous).comp (M j).continuous) continuous_const
    apply IsClosed.inter (isClosed_eq (total M energy).continuous continuous_const)
    change IsClosed {h : H | ∀ θ, total M (test θ) h = 0}
    rw [show {h : H | ∀ θ, total M (test θ) h = 0} = (⋂ θ, {h | total M (test θ) h = 0}) by ext x; simp]
    exact isClosed_iInter fun θ ↦ isClosed_eq (total M (test θ)).continuous continuous_const
  apply ae_forall_on_flag P hv hτ flag hclosed
  filter_upwards [hfull,hlost,ae_all_iff.mpr hfit] with ω hF hL hQ
  intro p hp h hh hf
  have hq := hf.mono fun n hn ↦ hQ (p n) hn
  refine ⟨?_,?_,?_⟩
  · intro j
    have hsub := hq.mono fun n hn ↦ (hn.1 j).1
    have hLost' : Tendsto (fun n ↦ (a (p n) : ℝ)*((full (p n) ω j) \ (keep (p n) ω j)).card) atTop (𝓝 0) :=
      ((hL j).comp hp).congr' (hf.mono fun n hn ↦ by simp [hn])
    have ht := tendsto_keep (fun n ↦ full (p n) ω j) (fun n ↦ keep (p n) ω j) (a ∘ p)
      (fun n i ↦ π j (z (p n) ω j i)) ((hF j).comp hp) hsub hLost'
    have hj := ((FiniteMeasure.continuous_map (π j).continuous).comp (M j).continuous).tendsto h |>.comp hh
    exact tendsto_nhds_unique hj (ht.congr' (hq.mono fun n hn ↦ by
      simp only [Function.comp_apply, (hn.1 j).2, PairCross.map_pointLaw _ _ _ _ (π j).continuous.measurable]))
  · apply tendsto_nhds_unique ((total M energy).continuous.tendsto h |>.comp hh)
    exact tendsto_const_nhds.congr' (hq.mono fun n hn ↦ (hn.2.1 ▸ (total_pointLaw _ _ _ _ _ _
      (fun j ↦ (hn.1 j).2)).symm))
  · intro θ
    apply tendsto_nhds_unique ((total M (test θ)).continuous.tendsto h |>.comp hh)
    exact tendsto_const_nhds.congr' (hq.mono fun n hn ↦ (hn.2.2 θ ▸ (total_pointLaw _ _ _ _ _ _
      (fun j ↦ (hn.1 j).2)).symm))
end Random
section Success
variable {Ω H : Type*} [MeasurableSpace Ω] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [MetrizableSpace H]
theorem mass_flag (P : ProbabilityMeasure Ω) (v : ℕ → Ω → H) (hv : ∀ n, Measurable (v n))
    {τ : ProbabilityMeasure H} (hτ : Tendsto (fun n ↦ P.map (hv n).aemeasurable) atTop (𝓝 τ))
    (flag : C(H,Bool)) :
    Tendsto (fun n ↦ P {ω | flag (v n ω) = true}) atTop (𝓝 (τ {h | flag h = true})) := by
  let S : Set H := flag ⁻¹' {true}
  have hc : IsClopen S := (isClopen_discrete _).preimage flag.continuous
  have h := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hτ hc
  exact h.congr fun n ↦ ProbabilityMeasure.map_apply P (hv n).aemeasurable hc.isClosed.measurableSet
theorem restrict_flag (P : ProbabilityMeasure Ω) (v : ℕ → Ω → H) (hv : ∀ n, Measurable (v n))
    {τ : ProbabilityMeasure H} (hτ : Tendsto (fun n ↦ P.map (hv n).aemeasurable) atTop (𝓝 τ))
    (flag : C(H,Bool)) :
    Tendsto (fun n ↦ (P.toFiniteMeasure.restrict {ω | flag (v n ω) = true}).map (v n)) atTop
      (𝓝 (τ.toFiniteMeasure.restrict {h | flag h = true})) := by
  let S : Set H := flag ⁻¹' {true}
  have hc : IsClopen S := (isClopen_discrete _).preimage flag.continuous
  apply (FrozenPair.tendsto_restrict (S:=S) ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto τ).comp hτ)
    hc.isClosed.measurableSet (by rw [hc.frontier_eq]; exact measure_empty)).congr
  intro n
  apply FiniteMeasure.toMeasure_injective
  exact (Measure.restrict_map (μ:=(P : Measure Ω)) (hv n) hc.isClosed.measurableSet)
end Success
section Screen
variable {Ω J : Type*} [MeasurableSpace Ω] {Z : J → Type*}
  [∀ j, MeasurableSpace (Z j)]
abbrev Screen (Z : J → Type*) [∀ j, MeasurableSpace (Z j)] (C : ℝ≥0) := Bool × (∀ j, FrozenPair.Capped (Z j) C)
def screen {I : J → Type*} (ok : Bool) (t : ∀ j, Finset (I j)) (z : ∀ j, I j → Z j) (a C : ℝ≥0)
    (hC : ok = true → ∀ j, a * (t j).card ≤ C) : Screen Z C :=
  (ok,fun j ↦ Capped.mk (pointLaw (if ok then t j else ∅) a (z j))
    (by rw [pointLaw_mass]; cases ok <;> simp_all))
@[simp] theorem screen_flag {I : J → Type*} (ok : Bool) (t : ∀ j, Finset (I j)) (z : ∀ j, I j → Z j)
    (a C : ℝ≥0) (hC : ok = true → ∀ j, a * (t j).card ≤ C) : (screen ok t z a C hC).1 = ok := rfl
@[simp] theorem screen_unary {I : J → Type*} (t : ∀ j, Finset (I j)) (z : ∀ j, I j → Z j)
    (a C : ℝ≥0) (hC : true = true → ∀ j, a * (t j).card ≤ C) (j : J) :
    ((screen true t z a C hC).2 j).val = pointLaw (t j) a (z j) := rfl
variable [∀ j, TopologicalSpace (Z j)] [∀ j,BorelSpace (Z j)]
  [∀ j,CompactSpace (Z j)] [∀ j,MetrizableSpace (Z j)] [∀ j,Nonempty (Z j)]
theorem measurable_screen {I : J → Type*} [∀ j, Countable (I j)] {C : ℝ≥0} {a : Ω → ℝ≥0}
    {ok : Ω → Bool} {t : Ω → (j : J) → Finset (I j)} {z : Ω → (j : J) → I j → Z j}
    (hC : ∀ ω, ok ω = true → ∀ j, a ω * (t ω j).card ≤ C) (hok : Measurable ok) (ha : Measurable a)
    (ht : ∀ j, Measurable (fun ω ↦ t ω j)) (hz : ∀ j i, Measurable fun ω ↦ z ω j i) :
    Measurable (fun ω ↦ screen (ok ω) (t ω) (z ω) (a ω) C (hC ω)) := by
  apply hok.prodMk
  refine measurable_pi_lambda _ fun j ↦ Capped.measurable_of_toMeasure ?_
  exact measurable_pointLaw ((ht j).ite (hok (measurableSet_singleton true)) measurable_const) ha (hz j)
end Screen
section Scores
variable {H J Θ : Type*} [TopologicalSpace H] [Fintype J] {Z : J → Type*}
  [∀ j, TopologicalSpace (Z j)] [∀ j, CompactSpace (Z j)] [∀ j, MeasurableSpace (Z j)]
  [∀ j, OpensMeasurableSpace (Z j)]
def scoreNorm (u v : ∀ j, C(Z j,ℝ)) (j : J) : Z j →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
  ⟨fun z ↦ u j z ^ 2 + v j z ^ 2, by fun_prop⟩
def scoreDot (u v : ∀ j, C(Z j,ℝ)) (U V : Θ → ∀ j, C(Z j,ℝ)) (θ : Θ) (j : J) : Z j →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ u j z * U θ j z + v j z * V θ j z,by fun_prop⟩
theorem no_fit_of_frozen (M : ∀ j, C(H,FiniteMeasure (Z j))) (u v : ∀ j, C(Z j,ℝ))
    (U V : Θ → ∀ j, C(Z j,ℝ)) (h : H) (he : total M (scoreNorm u v) h = 1)
    (ht : ∀ θ, total M (scoreDot u v U V θ) h = 0) :
    ¬ ∃ θ, ∀ j, ∀ᵐ z ∂(M j h : Measure (Z j)), u j z = U θ j z ∧ v j z = V θ j z := by
  rintro ⟨θ,hθ⟩
  have heq : total M (scoreNorm u v) h = total M (scoreDot u v U V θ) h := by
    apply Finset.sum_congr rfl; intro j _
    exact integral_congr_ae <| (hθ j).mono fun z hz ↦ by
      change u j z ^ 2 + v j z ^ 2 = u j z * U θ j z + v j z * V θ j z
      rw [← hz.1, ← hz.2]; ring
  linarith [ht θ]
end Scores
end Erdos101.FrozenIdent
