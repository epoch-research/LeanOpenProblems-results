import Submission.Up.UpMean
import Submission.Up.UpExtract
import Submission.Up.UpGram

/-!
# Measurable finite-mesh rounding of an agreement kernel

On each bounded window we round positions to a finite net, using a Borel
selector. The weighted finite test for a coloring applies directly to the
joint law of the two cell labels. The test word need not be measurable on the
plane, since only its values at the finitely many representatives are used.
-/

namespace UpMesh

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace
noncomputable section

/-- Greedy finite selection from balls (with `0` as default). -/
private lemma select_balls (s : Finset ℂ) (δ : ℝ) :
    ∃ q : ℂ → ℂ, Measurable q ∧ (∀ x, q x = 0 ∨ q x ∈ s) ∧
      ∀ x, (∃ y ∈ s, dist x y < δ) → dist x (q x) < δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, measurable_const, by simp, by simp⟩
  | insert a s _ ih =>
    obtain ⟨q, hq, hr, hc⟩ := ih
    let q' (x : ℂ) := if dist x a < δ then a else q x
    refine ⟨q', Measurable.ite Metric.isOpen_ball.measurableSet measurable_const hq, ?_, ?_⟩
    · intro x
      by_cases h : dist x a < δ
      · simp [q', h]
      · simpa [q', h] using (hr x).imp_right (Finset.mem_insert_of_mem ·)
    · rintro x ⟨y, hy, hxy⟩
      by_cases h : dist x a < δ
      · simp [q', h]
      · simp only [q', if_neg h]
        rcases Finset.mem_insert.mp hy with rfl | hy
        · contradiction
        · exact hc x ⟨_, hy, hxy⟩

/-- A measurable selector with finite codomain for a mesh on a closed ball. -/
theorem finite_mesh (R δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (rep : Fin m → ℂ) (q : ℂ → Fin m), Measurable q ∧
      ∀ x ∈ Metric.closedBall (0 : ℂ) R, dist x (rep (q x)) < δ := by
  classical
  obtain ⟨s, _, hs, hcover⟩ := (isCompact_closedBall (0 : ℂ) R).finite_cover_balls hδ
  obtain ⟨q, hq, hqr, hqo⟩ := select_balls hs.toFinset δ
  let S := insert 0 hs.toFinset
  have hS (x : ℂ) : q x ∈ S := (Finset.mem_insert).2 (hqr x)
  let Q (x : ℂ) : S := ⟨q x, hS x⟩
  let e := S.equivFin
  refine ⟨S.card, fun i ↦ e.symm i, fun x ↦ e (Q x), (measurable_of_countable e).comp hq.subtype_mk, ?_⟩
  intro x hx
  simp only [Equiv.symm_apply_apply]
  apply hqo
  simpa using hcover hx

/-- Marginal of any finite-valued measurable statistic, tested by arbitrary
real functions on the finite type. -/
private theorem sum_masses {A J : Type*} [MeasurableSpace A] [MeasurableSpace J]
    [Fintype J] [MeasurableSingletonClass J] (D : Measure A) [IsFiniteMeasure D]
    (q : A → J) (hq : Measurable q) (g : J → ℝ) :
    ∑ i, (D.map q).real {i} * g i = ∫ a, g (q a) ∂D := by
  simpa only [smul_eq_mul] using (integral_fintype (Integrable.of_finite : Integrable g (D.map q))).symm.trans
    (integral_map hq.aemeasurable (measurable_of_countable g).aestronglyMeasurable)

/-- Finite weighted test without the irrelevant global properties of the word. -/
def Testable (p : ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (x y : Fin m → ℂ) (W : Fin m → ℝ), (∀ i, 0 ≤ W i) →
    ∀ ε : ℝ, 0 < ε → ∃ t : ℂ → Fin 5,
      (∑ i, W i * (if t (x i) = t (y i) then (1 : ℝ) else 0)) ≤
        (∑ i, W i * p (dist (x i) (y i))) + ε

private theorem test_general {p : ℝ → ℝ} (h : Testable p) {J : Type*} [Fintype J]
    (x y : J → ℂ) (W : J → ℝ) (hW : ∀ i, 0 ≤ W i) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℂ → Fin 5, (∑ i, W i * (if t (x i) = t (y i) then (1 : ℝ) else 0)) ≤
      (∑ i, W i * p (dist (x i) (y i))) + ε := by
  classical
  let e := (Fintype.equivFin J).symm
  obtain ⟨t, ht⟩ := h _ (x ∘ e) (y ∘ e) (W ∘ e) (fun i ↦ hW _) ε hε
  refine ⟨t, ?_⟩
  convert ht using 1
  · exact (e.sum_comp _).symm
  · congr 1
    exact (e.sum_comp _).symm

private theorem window_ae (σ : Measure ℂ) (R : ℕ) (hu : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    ∀ᵐ a ∂UpExtract.window σ R, ‖a.1‖ < (R : ℝ) ∧ ‖a.2‖ = 1 := by
  unfold UpExtract.window
  have h := ae_restrict_mem (μ := (volume : Measure ℂ)) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := (R : ℝ))).measurableSet
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually h,
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hu] with a ha hb
  exact ⟨by simpa using ha, hb⟩

/-- Arbitrarily small unnormalized collision mass in any prescribed window. -/
theorem small_collision {p : ℝ → ℝ} (hp0 : p 1 = 0) (hp : ContinuousAt p 1)
    (hpnon : ∀ r : ℝ, 0 ≤ r → 0 ≤ p r) (hT : Testable p)
    (σ : Measure ℂ) [IsFiniteMeasure σ] (hu : ∀ᵐ u ∂σ, ‖u‖ = 1) (R : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ b : ℂ → Fin 5, Measurable b ∧ UpExtract.collision σ R b ≤ ε := by
  classical
  let D := UpExtract.window σ R
  let M := D.real univ
  have hM : 0 ≤ M := measureReal_nonneg
  let γ := ε / (2*(M+1))
  have hγ : 0 < γ := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hp γ hγ
  obtain ⟨m, rep, q, hq, hmesh⟩ := finite_mesh ((R : ℝ)+2) (δ/2) (by positivity)
  let key (a : ℂ × ℂ) := (q a.1, q (a.1+a.2))
  have hmkey : Measurable key := hq.comp measurable_fst |>.prodMk (hq.comp (measurable_fst.add measurable_snd))
  let x (j : Fin m × Fin m) := rep j.1
  let y (j : Fin m × Fin m) := rep j.2
  let W (j : Fin m × Fin m) := (D.map key).real {j}
  have hW (j) : 0 ≤ W j := measureReal_nonneg
  obtain ⟨t, ht⟩ := test_general hT x y W hW (ε := ε/2) (by positivity)
  let b (z : ℂ) := t (rep (q z))
  refine ⟨b, (measurable_of_countable (fun i ↦ t (rep i))).comp hq, ?_⟩
  have hcoll := sum_masses D key hmkey (fun j ↦ if t (x j) = t (y j) then (1 : ℝ) else 0)
  have hpdist := sum_masses D key hmkey (fun j ↦ p (dist (x j) (y j)))
  change (∑ j, W j * _) = UpExtract.collision σ R b at hcoll
  change (∑ j, W j * _) = _ at hpdist
  rw [hcoll, hpdist] at ht
  apply ht.trans
  have hnear : ∀ᵐ a ∂D, p (dist (x (key a)) (y (key a))) ≤ γ := by
    filter_upwards [window_ae σ R hu] with a ha
    obtain ⟨hx, hu⟩ := ha
    have hx' : a.1 ∈ Metric.closedBall (0 : ℂ) ((R : ℝ)+2) := by simpa using (show ‖a.1‖ ≤ (R:ℝ)+2 by linarith)
    have hy' : a.1+a.2 ∈ Metric.closedBall (0 : ℂ) ((R : ℝ)+2) := by
      simpa using (show ‖a.1+a.2‖ ≤ (R:ℝ)+2 by linarith [norm_add_le a.1 a.2])
    have hdiff := dist_dist_dist_le a.1 (a.1+a.2) (rep (q a.1)) (rep (q (a.1+a.2)))
    rw [dist_self_add_right, hu, dist_comm (1 : ℝ)] at hdiff
    have hd := hcont (hdiff.trans_lt (by linarith [hmesh _ hx', hmesh _ hy']))
    rw [hp0, dist_zero_right, Real.norm_eq_abs] at hd
    exact (le_abs_self _).trans hd.le
  have hi := integral_mono_of_nonneg (ae_of_all D fun a ↦ hpnon _ dist_nonneg) (integrable_const γ) hnear
  rw [integral_const, smul_eq_mul] at hi
  change (∫ a, p (dist (x (key a)) (y (key a))) ∂D) ≤ M * γ at hi
  have hg : M*γ ≤ ε/2 := by
    dsimp only [γ]
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < 2*(M+1) by positivity)]
    linarith
  linarith

/-- Expanding-window mesh sequence. -/
theorem exists_approximants {p : ℝ → ℝ} (hp0 : p 1 = 0) (hp : ContinuousAt p 1)
    (hpnon : ∀ r : ℝ, 0 ≤ r → 0 ≤ p r) (hT : Testable p)
    (σ : Measure ℂ) [IsFiniteMeasure σ] (hu : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    ∃ b : ℕ → ℂ → Fin 5, (∀ n, Measurable (b n)) ∧
      Tendsto (fun n ↦ UpExtract.collision σ n (b n)) atTop (𝓝 0) := by
  have h (n : ℕ) := small_collision hp0 hp hpnon hT σ hu n (ε := 1/((n:ℝ)+1)) (by positivity)
  choose b hb he using h
  refine ⟨b, hb, squeeze_zero (fun n ↦ ?_) he tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [UpExtract.collision_eq_mass n (hb n)]
  exact measureReal_nonneg

/-- The regularity-to-regularization interface for any symmetric spread-out
unit-step law. Only continuity at the single radius `1` is used. -/
theorem regularize_from_radial
    (reg : ∀ (p : ℝ → ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : ℂ → H), (∀ x y : ℂ, ⟪f x, f y⟫_ℝ = p (dist x y)) → ContinuousAt p 1)
    (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y)
    {σ : Measure ℂ} (hprob : IsProbabilityMeasure σ) (hunit : ∀ᵐ u ∂σ, ‖u‖ = 1)
    (hneg : MeasurePreserving (fun z : ℂ ↦ -z) σ σ)
    (hac : (σ.prod σ).map (fun p : ℂ × ℂ ↦ p.1+p.2) ≪ volume) :
    ∃ d : ℂ → Fin 5, Measurable d ∧ ∀ᵐ x : ℂ, ∀ᵐ u ∂σ, d x ≠ d (x+u) := by
  obtain ⟨p, hp0, hpb, hg, h⟩ := UpMean.exists_upMean c hc
  have hT : Testable p := by
    intro m x y w hw ε hε
    obtain ⟨t, _, _, ht⟩ := h m x y w hw ε hε
    exact ⟨t, ht⟩
  obtain ⟨b, hb, he⟩ := exists_approximants hp0 (UpGram.continuous_of_gram (reg p) hg)
    (fun r hr ↦ (hpb r hr).1) hT σ hunit
  exact UpExtract.exists_borel_zero_collision_of_step_data hprob hneg hac b hb
    (UpExtract.collision_tendsto_of_growing σ b hb he)

end
end UpMesh
