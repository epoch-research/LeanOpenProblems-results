import Submission.HN.OpenNormalizeLists
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Density representatives and completion with closed lists

All null statements are for ordinary Lebesgue measure. The density representatives used here
are Borel subsets of full measure in the corresponding classes. Small common translations of
exact finite charts complete an almost-everywhere palette without changing those representatives.
-/

namespace HN.OpenNormalize

open Set Filter Metric Topology MeasureTheory
open scoped ENNReal

/-- The only spectral input to open normalization: feasible closed lists admit a proper
Lebesgue-measurable palette, with the lists and exact edges respected at every site. -/
def ClosedTransfer : Prop :=
  ∀ F : Label → Set ℂ, (∀ i, IsClosed (F i)) → (Palettes F).Nonempty →
    ∃ c ∈ Palettes F, AEMeasurable c volume

/-- An actual label class (as opposed to a list of allowable labels). -/
def colorClass (c : ℂ → Label) (i : Label) : Set ℂ := {x | c x = i}

theorem measurableSet_colorClass {c : ℂ → Label} (hc : Measurable c) (i : Label) :
    MeasurableSet (colorClass c i) := hc (measurableSet_singleton i)

/-- Density one, in small-ball deficit form (with the planar area scaling exposed). -/
def DensityAt (B : Set ℂ) (x : ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    volume (closedBall x r \ B) < ENNReal.ofReal (ε * r ^ 2)

theorem volume_closedBall_complex (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_pow hr, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal, mul_comm]

theorem tendsto_mul_scale {C : ℝ} (hC : 0 < C) :
    Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous (fun r : ℝ => C * r) := continuous_const.mul continuous_id
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    exact mul_pos hC hr

theorem ae_densityAt {B : Set ℂ} (hB : MeasurableSet B) :
    ∀ᵐ x ∂volume.restrict B, DensityAt B x := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℂ) B 1]
    with x hx
  have hlim := hx (fun _ : ℝ => x) (fun r => r) Filter.tendsto_id (by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    exact mem_closedBall_self (by simpa using (le_of_lt hr)))
  have hlim' : Tendsto (fun r => volume (closedBall x r \ B) / volume (closedBall x r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsub := ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl ENNReal.one_ne_top)
    simp only [tsub_self] at hsub
    apply hsub.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
    have hb := (measure_closedBall_pos (volume : Measure ℂ) x hr).ne'
    have htop : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
    have heq : closedBall x r \ B = closedBall x r \ (B ∩ closedBall x r) := by
      ext; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
    rw [heq, measure_sdiff inter_subset_right (hB.inter measurableSet_closedBall).nullMeasurableSet
      (ne_top_of_le_ne_top htop (measure_mono inter_subset_right)),
      ENNReal.sub_div (fun _ _ => hb), ENNReal.div_self hb htop]
  intro ε hε
  have hε' : 0 < ENNReal.ofReal (ε / Real.pi) := ENNReal.ofReal_pos.mpr (div_pos hε Real.pi_pos)
  filter_upwards [hlim'.eventually (gt_mem_nhds hε'),
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hlt hr
  have hb := (measure_closedBall_pos (volume : Measure ℂ) x hr).ne'
  have htop : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hlt' := (ENNReal.div_lt_iff (Or.inl hb) (Or.inl htop)).1 hlt
  rw [volume_closedBall_complex x (le_of_lt hr), ← ENNReal.ofReal_mul (by positivity),
    show ε / Real.pi * (Real.pi * r ^ 2) = ε * r ^ 2 by field_simp] at hlt'
  exact hlt'

theorem DensityAt.congr {B D : Set ℂ} {x : ℂ} (h : DensityAt B x) (he : B =ᵐ[volume] D) :
    DensityAt D x := by
  intro ε hε
  exact (h ε hε).mono fun r hr => by
    rwa [← measure_congr (Filter.EventuallyEq.rfl.diff he)]

/-- A Borel subset of the density-one sites that is still the full class modulo null sets. -/
theorem exists_density_rep {B : Set ℂ} (hB : MeasurableSet B) :
    ∃ D : Set ℂ, MeasurableSet D ∧ D ⊆ B ∧ D =ᵐ[volume] B ∧ ∀ x ∈ D, DensityAt D x := by
  have hz : volume {x | x ∈ B ∧ ¬ DensityAt B x} = 0 := by
    have h := (ae_restrict_iff' hB).mp (ae_densityAt hB)
    simpa only [Classical.not_imp] using (ae_iff.mp h)
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null hz
  have he : B \ N =ᵐ[volume] B := by
    have ha : ∀ᵐ x ∂volume, x ∉ N := ae_iff.mpr (by simpa using hN)
    filter_upwards [ha] with x hx
    change (x ∈ B \ N) = (x ∈ B)
    apply propext
    simp [hx]
  refine ⟨B \ N, hB.diff hNm, sdiff_subset, he, fun x hx => ?_⟩
  apply DensityAt.congr _ he.symm
  by_contra h
  exact hx.2 (hNsub ⟨hx.1, h⟩)

/-- A density-one point respects any closed list that contains its class almost everywhere. -/
theorem DensityAt.mem_closed {B F : Set ℂ} {x : ℂ} (hx : DensityAt B x)
    (hF : IsClosed F) (hBF : B ≤ᵐ[volume] F) : x ∈ F := by
  by_contra hxF
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hF.isOpen_compl.mem_nhds hxF)
  obtain ⟨r, hr, hrs, hlt⟩ : ∃ r : ℝ, 0 < r ∧ r < s ∧
      volume (closedBall x r \ B) < ENNReal.ofReal (Real.pi * r ^ 2) :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < s ∧
        volume (closedBall x r \ B) < ENNReal.ofReal (Real.pi * r ^ 2) by
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs), hx Real.pi Real.pi_pos] with r h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩).exists
  have hfull : volume (closedBall x r) ≤ volume (closedBall x r \ B) := by
    apply measure_mono_ae
    filter_upwards [hBF] with y hy hyb
    exact ⟨hyb, fun hyB => hsub (closedBall_subset_closedBall hrs.le hyb) (hy hyB)⟩
  rw [volume_closedBall_complex x hr.le] at hfull
  exact (not_lt_of_ge hfull) hlt

/-- Common-parameter small-deficit union bound, allowing an additional conull test. -/
theorem exists_good_of_small_defects {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Set X) (S : Finset I) (A : I → Set X) (d : ℝ≥0∞) {Good : X → Prop}
    (hGood : ∀ᵐ x ∂μ, Good x) (hsmall : ∀ i ∈ S, μ (Q \ A i) ≤ d)
    (hQ : (S.card : ℝ≥0∞) * d < μ Q) : ∃ x ∈ Q, Good x ∧ ∀ i ∈ S, x ∈ A i := by
  classical
  by_contra! h
  have hsub : Q ≤ᵐ[μ] ⋃ i ∈ S, Q \ A i := by
    filter_upwards [hGood] with x hx hxQ
    obtain ⟨i, hi, hi'⟩ := h x hxQ hx
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hxQ, hi'⟩⟩
  apply (not_le_of_gt hQ)
  calc
    μ Q ≤ μ (⋃ i ∈ S, Q \ A i) := measure_mono_ae hsub
    _ ≤ ∑ i ∈ S, μ (Q \ A i) := measure_biUnion_finset_le S _
    _ ≤ ∑ _i ∈ S, d := Finset.sum_le_sum hsmall
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_mul_small {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (n : ℝ≥0∞) * ENNReal.ofReal (a / ((n : ℝ) + 1)) < ENNReal.ofReal a := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply (ENNReal.ofReal_lt_ofReal_iff ha).2
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  nlinarith

theorem ae_add_const {G : Type*} [MeasurableSpace G] [Add G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddRightInvariant] {p : G → Prop} (h : ∀ᵐ x ∂μ, p x) (a : G) :
    ∀ᵐ x ∂μ, p (x + a) := (measurePreserving_add_right μ a).quasiMeasurePreserving.ae h

theorem exists_in_open_of_ae {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {V : Set X} (hV : IsOpen V) (hne : V.Nonempty)
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∃ x ∈ V, p x := by
  by_contra! h
  exact (hV.measure_pos μ hne).ne' (measure_mono_null h (ae_iff.mp hp))

/-- Exact completion of a Borel palette on a conull family of density representatives.
The completed palette retains **every** point of the prescribed representatives. -/
theorem extend_density_palette {F : Label → Set ℂ} (hF : ∀ i, IsClosed (F i))
    {c : ℂ → Label} (hc : Measurable c) {D : Label → Set ℂ}
    (hsub : ∀ i, D i ⊆ colorClass c i) (hlist : ∀ i, D i ⊆ F i)
    (hcon : ∀ᵐ x ∂volume, x ∈ D (c x)) (hden : ∀ i x, x ∈ D i → DensityAt (D i) x)
    (hind : ∀ i, UnitIndependent (D i)) :
    ∃ d ∈ Palettes F, AEMeasurable d volume ∧ ∀ i x, x ∈ D i → d x = i := by
  classical
  let R (i : Label) := F i \ (⋃ j : {j : Label // j ≠ i}, D j.1)
  have hfin (S : Finset ℂ) : ∃ d : ℂ → Label,
      (∀ x ∈ S, x ∈ R (d x)) ∧ ∀ x ∈ S, ∀ y ∈ S, unitEdge x y → d x ≠ d y := by
    let A (x : ℂ) : Set ℂ := if x ∈ D (c x) then (fun t => t + x) ⁻¹' D (c x) else univ
    let ε : ℝ := Real.pi / ((S.card : ℝ) + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hdef : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ S,
        volume (closedBall (0 : ℂ) r \ A x) ≤ ENNReal.ofReal (ε * r ^ 2) := by
      apply (eventually_all_finset S).2
      intro x _
      by_cases hx : x ∈ D (c x)
      · refine (hden (c x) x hx ε hε).mono fun r hr => ?_
        have he : closedBall (0 : ℂ) r \ A x =
            (fun t => t + x) ⁻¹' (closedBall x r \ D (c x)) := by
          ext t
          simp [A, hx, ← dist_add_right t 0 x]
        rw [he, measure_preimage_add_right]
        exact hr.le
      · simp [A, hx]
    have hnear : ∀ᶠ t : ℂ in 𝓝 0, ∀ x ∈ S, ∀ i, x ∉ F i → t + x ∉ F i := by
      refine (eventually_all_finset S).2 fun x _ => eventually_all.2 fun i => ?_
      by_cases hx : x ∈ F i
      · exact Eventually.of_forall fun _ h => (h hx).elim
      · have h : ContinuousAt (fun t : ℂ => t + x) 0 :=
          (continuous_id.add continuous_const).continuousAt
        have ht : ∀ᶠ t : ℂ in 𝓝 0, t + x ∈ (F i)ᶜ :=
          h.eventually_mem ((hF i).isOpen_compl.mem_nhds (by simpa using hx))
        exact ht.mono fun _ ht _ => ht
    obtain ⟨s, hs, hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
    obtain ⟨r, hr, hrs, hdefr⟩ : ∃ r : ℝ, 0 < r ∧ r < s ∧ ∀ x ∈ S,
        volume (closedBall (0 : ℂ) r \ A x) ≤ ENNReal.ofReal (ε * r ^ 2) :=
      (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < s ∧ ∀ x ∈ S,
          volume (closedBall (0 : ℂ) r \ A x) ≤ ENNReal.ofReal (ε * r ^ 2) by
        filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs), hdef] with r hr hs hd
        exact ⟨hr, hs, hd⟩).exists
    have hQ : (S.card : ℝ≥0∞) * ENNReal.ofReal (ε * r ^ 2) < volume (closedBall (0 : ℂ) r) := by
      rw [volume_closedBall_complex 0 hr.le]
      simpa [ε, div_mul_eq_mul_div] using card_mul_small (n := S.card)
        (show 0 < Real.pi * r ^ 2 by positivity)
    obtain ⟨t, ht, htcon, htA⟩ := exists_good_of_small_defects volume (closedBall (0 : ℂ) r) S A
      (ENNReal.ofReal (ε * r ^ 2)) ((eventually_all_finset S).2 fun x _ => ae_add_const volume hcon x)
      hdefr hQ
    refine ⟨fun x => c (t + x), ?_, ?_⟩
    · intro x hx
      refine ⟨?_, ?_⟩
      · by_contra hout
        exact hsmall (closedBall_subset_closedBall hrs.le ht) x hx _ hout (hlist _ (htcon x hx))
      · intro hnot
        obtain ⟨j, hj⟩ := mem_iUnion.mp hnot
        have heq : c x = j.1 := hsub _ hj
        have hx' : x ∈ D (c x) := heq.symm ▸ hj
        have ht' := htA x hx
        simp only [A, hx', if_true, mem_preimage] at ht'
        exact j.2 (heq.symm.trans (hsub _ ht').symm)
    · intro x hx y hy hxy heq
      have hy' := htcon y hy
      change c (t + x) = c (t + y) at heq
      rw [← heq] at hy'
      exact hind _ (htcon x hx) hy' (by simpa [unitEdge, dist_add_left] using hxy)
  obtain ⟨d, hd⟩ := HNOpenAudit.palette_of_finite unitEdge R hfin
  have hkeep (i : Label) (x : ℂ) (hx : x ∈ D i) : d x = i := by
    by_contra h
    exact (hd.1 x).2 (mem_iUnion.mpr ⟨⟨i, Ne.symm h⟩, hx⟩)
  have heq : c =ᵐ[volume] d := hcon.mono fun x hx => (hkeep _ x hx).symm
  exact ⟨d, ⟨fun x => (hd.1 x).1, hd.2⟩, hc.aemeasurable.congr heq, hkeep⟩

end HN.OpenNormalize
