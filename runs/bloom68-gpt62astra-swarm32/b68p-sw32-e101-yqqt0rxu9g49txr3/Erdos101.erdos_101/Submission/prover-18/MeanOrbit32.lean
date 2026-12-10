import Mathlib

/-!
# Convex orbit averages for measure-preserving group actions

A real `L²` orbit has a unique point of minimum norm in its closed convex hull. Pullback
by any group element preserves this hull and the norm, so fixes the minimum. Finite
convex combinations approximate it in `L²`; a subsequence converges almost everywhere.
The weights may depend on the observable. No amenability hypothesis is needed.
-/

namespace Erdos101.MeanOrbit

open Set MeasureTheory Filter
open scoped Topology

noncomputable section

/-- Finite convex weights, extended by zero off the listed finite set. The listed set
may contain indices of weight zero. -/
structure Weights (G : Type*) where
  s : Finset G
  w : G → ℝ
  nonneg : ∀ g, 0 ≤ w g
  zero_off : ∀ g, g ∉ s → w g = 0
  sum_one : ∑ g ∈ s, w g = 1

namespace Weights

variable {G Ω : Type*} [SMul G Ω]

/-- The pointwise finite orbit average of a real function. -/
def avg (a : Weights G) (u : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ g ∈ a.s, a.w g * u (g • x)

/-- The pointwise orbit average of the `0,1`-indicator of `A`. -/
def indicatorAvg (a : Weights G) (A : Set Ω) : Ω → ℝ :=
  a.avg (A.indicator fun _ => (1 : ℝ))

open scoped Classical in
theorem indicatorAvg_apply (a : Weights G) (A : Set Ω) (x : Ω) :
    a.indicatorAvg A x = ∑ g ∈ a.s, a.w g * (if g • x ∈ A then 1 else 0) := by
  simp only [indicatorAvg, avg, Set.indicator_apply]

theorem indicatorAvg_mem_Icc (a : Weights G) (A : Set Ω) (x : Ω) :
    a.indicatorAvg A x ∈ Icc 0 1 := by
  rw [indicatorAvg_apply]
  constructor
  · exact Finset.sum_nonneg fun g _ => mul_nonneg (a.nonneg g) (by split <;> norm_num)
  · refine le_trans (Finset.sum_le_sum (g := a.w) fun g _ => ?_) a.sum_one.le
    exact mul_le_of_le_one_right (a.nonneg g) (by split <;> norm_num)

theorem measurable_avg [MeasurableSpace Ω] (a : Weights G)
    (hT : ∀ g : G, Measurable (g • · : Ω → Ω)) {u : Ω → ℝ} (hu : Measurable u) :
    Measurable (a.avg u) :=
  a.s.measurable_sum fun g _ => measurable_const.mul (hu.comp (hT g))

theorem measurable_indicatorAvg [MeasurableSpace Ω] (a : Weights G)
    (hT : ∀ g : G, Measurable (g • · : Ω → Ω)) {A : Set Ω} (hA : MeasurableSet A) :
    Measurable (a.indicatorAvg A) :=
  a.measurable_avg hT (measurable_const.indicator hA)

/-- Enlarge the listed support, keeping exactly the same weights. -/
def enlarge (a : Weights G) (s : Finset G) (h : a.s ⊆ s) : Weights G where
  s := s
  w := a.w
  nonneg := a.nonneg
  zero_off g hg := a.zero_off g fun h' => hg (h h')
  sum_one := (Finset.sum_subset h fun g _ hg => a.zero_off g hg).symm.trans a.sum_one

theorem avg_enlarge (a : Weights G) {s : Finset G} (h : a.s ⊆ s) (u : Ω → ℝ) (x : Ω) :
    (a.enlarge s h).avg u x = a.avg u x := by
  exact (Finset.sum_subset h (f := fun g => a.w g * u (g • x))
    fun g _ hg => by rw [a.zero_off g hg, zero_mul]).symm

end Weights

section Hilbert

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A convex combination of a family is indexed by the original indices, even when
the family has repeated values. -/
theorem exists_weights_of_mem_convexHull {v : G → E} {y : E}
    (hy : y ∈ convexHull ℝ (range v)) :
    ∃ a : Weights G, ∑ g ∈ a.s, a.w g • v g = y := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hy
  obtain ⟨s, w, hw, hs, h⟩ := hy
  rw [s.affineCombination_eq_linear_combination _ _ hs] at h
  let w' (g : G) := if g ∈ s then w g else 0
  have hon (g : G) (hg : g ∈ s) : w' g = w g := if_pos hg
  refine ⟨⟨s, w', fun g => ?_, fun g hg => if_neg hg, (Finset.sum_congr rfl hon).trans hs⟩, ?_⟩
  · by_cases hg : g ∈ s
    · exact (hon g hg).symm ▸ hw g hg
    · simp [w', hg]
  · exact (Finset.sum_congr rfl fun g hg => congrArg (· • v g) (hon g hg)).trans h

/-- Existence and uniqueness of the least-norm point of a nonempty closed convex set. -/
theorem exists_minNorm [CompleteSpace E] {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    ∃ p ∈ K, (∀ y ∈ K, ‖p‖ ≤ ‖y‖) ∧ (∀ y ∈ K, ‖y‖ = ‖p‖ → y = p) := by
  obtain ⟨p, hp, heq⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  simp only [zero_sub, norm_neg] at heq
  have hmin (y : E) (hy : y ∈ K) : ‖p‖ ≤ ‖y‖ := by
    rw [heq]
    exact ciInf_le (f := fun z : K => ‖(z : E)‖)
      ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨y, hy⟩
  refine ⟨p, hp, hmin, fun y hy hyn => eq_of_norm_eq_of_norm_add_eq hyn ?_⟩
  refine le_antisymm (norm_add_le _ _) ?_
  have hm : (1 / 2 : ℝ) • (y + p) ∈ K := by
    rw [smul_add]
    exact hconv hy hp (by norm_num) (by norm_num) (by norm_num)
  have h := hmin _ hm
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))] at h
  linarith

end Hilbert

section Action

variable {G Ω : Type*} [Group G] [MeasurableSpace Ω] [MulAction G Ω] {μ : Measure Ω}

/-- Pullback on real `L²`. The group acts on the **argument**, without an inverse. -/
def pull (hT : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) μ μ) (g : G) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (hT g)

variable (hT : ∀ g : G, MeasurePreserving (g • · : Ω → Ω) μ μ)

lemma pull_pull (g k : G) (v : Lp ℝ 2 μ) :
    pull hT g (pull hT k v) = pull hT (k * g) v := by
  change Lp.compMeasurePreserving _ (hT g) (Lp.compMeasurePreserving _ (hT k) v) =
    Lp.compMeasurePreserving _ (hT (k * g)) v
  rw [← Lp.compMeasurePreserving_comp_apply]
  simp only [Function.comp_def, mul_smul]

/-- Closed convex hull of the pullbacks of `v`. -/
def orbitHull (v : Lp ℝ 2 μ) : Set (Lp ℝ 2 μ) :=
  closure (convexHull ℝ (range fun g : G => pull hT g v))

lemma mapsTo_orbitHull (g : G) (v : Lp ℝ 2 μ) :
    MapsTo (pull hT g) (orbitHull hT v) (orbitHull hT v) := by
  let O := range fun k : G => pull hT k v
  have ho : MapsTo (pull hT g) O O := by
    rintro _ ⟨k, rfl⟩
    exact ⟨k * g, (pull_pull hT g k v).symm⟩
  have hc : MapsTo (pull hT g) (convexHull ℝ O) (convexHull ℝ O) := by
    exact convexHull_min (fun x hx => subset_convexHull ℝ O (ho hx))
      ((convex_convexHull ℝ O).linear_preimage (pull hT g).toLinearMap)
  exact hc.closure (pull hT g).continuous

/-- The unique minimum-norm element of the closed convex orbit hull is fixed by every
pullback, not merely by a selected generator. -/
theorem exists_l2_orbit_minimum (v : Lp ℝ 2 μ) :
    ∃ p ∈ orbitHull hT v, (∀ y ∈ orbitHull hT v, ‖p‖ ≤ ‖y‖) ∧
      (∀ y ∈ orbitHull hT v, ‖y‖ = ‖p‖ → y = p) ∧ ∀ g : G, pull hT g p = p := by
  have hne : (orbitHull hT v).Nonempty :=
    ⟨_, subset_closure (subset_convexHull ℝ _ (mem_range_self (1 : G)))⟩
  obtain ⟨p, hp, hmin, hu⟩ := exists_minNorm hne isClosed_closure (convex_convexHull ℝ _).closure
  exact ⟨p, hp, hmin, hu, fun g => hu _ (mapsTo_orbitHull hT g v hp) ((pull hT g).norm_map _)⟩

/-- Finite convex orbit sums converging in `L²` to a fixed point. -/
theorem exists_l2_orbit_averages (v : Lp ℝ 2 μ) :
    ∃ (a : ℕ → Weights G) (p : Lp ℝ 2 μ), (∀ g : G, pull hT g p = p) ∧
      Tendsto (fun n => ∑ g ∈ (a n).s, (a n).w g • pull hT g v) atTop (𝓝 p) := by
  obtain ⟨p, hp, -, -, hfix⟩ := exists_l2_orbit_minimum hT v
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  choose a ha using fun n => exists_weights_of_mem_convexHull (hz n)
  exact ⟨a, p, hfix, by simpa only [ha] using hlim⟩

/-- Evaluation of the `L²` pullback agrees almost everywhere with the actual pullback. -/
lemma coeFn_pull (g : G) (v : Lp ℝ 2 μ) :
    ⇑(pull hT g v) =ᵐ[μ] ⇑v ∘ (g • · : Ω → Ω) :=
  Lp.coeFn_compMeasurePreserving v (hT g)

/-- Identify the representative of a finite `L²` sum with the specified pointwise sum. -/
lemma coeFn_orbit_sum (a : Weights G) {u : Ω → ℝ} (hu : MemLp u 2 μ) :
    ⇑(∑ g ∈ a.s, a.w g • pull hT g (hu.toLp u)) =ᵐ[μ] a.avg u := by
  let v := hu.toLp u
  have hterm (g : G) : ⇑(a.w g • pull hT g v) =ᵐ[μ] fun x => a.w g * u (g • x) := by
    have hg := (coeFn_pull hT g v).trans ((hT g).quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp)
    exact (Lp.coeFn_smul _ _).trans (hg.mono fun x hx => congrArg (a.w g * ·) hx)
  filter_upwards [Lp.coeFn_fun_finsetSum a.s (fun g => a.w g • pull hT g v),
    a.s.eventually_all.mpr fun g _ => hterm g] with x hsum hx
  exact hsum.trans (Finset.sum_congr rfl hx)

include hT

/-- For any real `L²` observable, some sequence of finite convex orbit averages tends
a.e. to a measurable, a.e.-invariant function. The group need not be countable here. -/
theorem exists_orbit_averages_ae {u : Ω → ℝ} (hu : MemLp u 2 μ) :
    ∃ (a : ℕ → Weights G) (f : Ω → ℝ), Measurable f ∧
      (∀ g : G, f ∘ (g • · : Ω → Ω) =ᵐ[μ] f) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => (a n).avg u x) atTop (𝓝 (f x)) := by
  obtain ⟨a, p, hfix, hlim⟩ := exists_l2_orbit_averages hT (hu.toLp u)
  obtain ⟨b, -, hb⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨a ∘ b, ⇑p, (Lp.stronglyMeasurable p).measurable, ?_, ?_⟩
  · intro g
    simpa only [hfix g] using (coeFn_pull hT g p).symm
  · filter_upwards [hb, ae_all_iff.mpr (fun n => coeFn_orbit_sum hT (a (b n)) hu)] with x h hx
    exact h.congr hx

variable [Countable G]

/-- An a.e. conclusion (e.g. convergence for every `j`) holds on every translate
of almost every point, with just one exceptional set for the whole group. -/
theorem ae_all_smul_of_ae {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ g : G, P (g • x) :=
  ae_all_iff.mpr fun g => (hT g).quasiMeasurePreserving.tendsto_ae hP

/-- Strictify a.e. invariance for a countable group. On the conull measurable union
of orbits on which `f` is constant we keep `f`; on its invariant complement we use zero. -/
theorem exists_invariant_version {f : Ω → ℝ} (hf : Measurable f)
    (hinv : ∀ g : G, f ∘ (g • · : Ω → Ω) =ᵐ[μ] f) :
    ∃ F : Ω → ℝ, Measurable F ∧ (∀ (g : G) x, F (g • x) = F x) ∧ F =ᵐ[μ] f := by
  let B := {x : Ω | ∀ k : G, f (k • x) = f x}
  have hm : MeasurableSet B := by
    dsimp only [B]
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun (hf.comp (hT k).measurable) hf
  have ht {x : Ω} (hx : x ∈ B) (g : G) : g • x ∈ B := by
    intro k
    rw [← mul_smul, hx (k * g), hx g]
  have hB : ∀ᵐ x ∂μ, x ∈ B := ae_all_iff.mpr hinv
  refine ⟨B.indicator f, hf.indicator hm, ?_, hB.mono fun x hx => indicator_of_mem hx f⟩
  intro g x
  by_cases hx : x ∈ B
  · rw [indicator_of_mem (ht hx g), indicator_of_mem hx, hx g]
  · have h' : g • x ∉ B := fun h => hx (by simpa using ht h g⁻¹)
    rw [indicator_of_notMem h', indicator_of_notMem hx]

variable [IsFiniteMeasure μ]

/-- Single measurable set: finite convex indicator averages converge a.e. to a
measurable `[0,1]`-valued function which is invariant **everywhere**. -/
theorem exists_indicator_averages {A : Set Ω} (hA : MeasurableSet A) :
    ∃ (a : ℕ → Weights G) (f : Ω → ℝ), Measurable f ∧
      (∀ (g : G) x, f (g • x) = f x) ∧ (∀ x, f x ∈ Icc 0 1) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => (a n).indicatorAvg A x) atTop (𝓝 (f x)) := by
  obtain ⟨a, f, hf, hinv, hlim⟩ := exists_orbit_averages_ae hT
    (memLp_indicator_const 2 hA (1 : ℝ) (Or.inr (measure_ne_top μ A)))
  obtain ⟨F, hF, hFfix, hFf⟩ := exists_invariant_version hT hf hinv
  -- Clamp only to ensure the range bound even on exceptional orbits.
  refine ⟨a, fun x => max 0 (min 1 (F x)), measurable_const.max (measurable_const.min hF),
    fun g x => congrArg (fun t : ℝ => max 0 (min 1 t)) (hFfix g x),
    fun _ => ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩, ?_⟩
  filter_upwards [hlim, hFf] with x h hx
  have h01 : f x ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto h
    (.of_forall fun n => (a n).indicatorAvg_mem_Icc A x)
  rwa [hx, min_eq_right h01.2, max_eq_right h01.1]

/-- Simultaneous pointwise convergence for an arbitrary countable family of measurable
sets. Both indices of `a j n` matter. The listed finite supports can be taken increasing
in `n` by zero-padding; there is just one exceptional null set for all `j`. -/
theorem exists_indicator_averages_family {ι : Type*} [Countable ι]
    (A : ι → Set Ω) (hA : ∀ j, MeasurableSet (A j)) :
    ∃ (a : ι → ℕ → Weights G) (f : ι → Ω → ℝ),
      (∀ j, Monotone (fun n => (a j n).s)) ∧ (∀ j, Measurable (f j)) ∧
      (∀ j (g : G) x, f j (g • x) = f j x) ∧ (∀ j x, f j x ∈ Icc 0 1) ∧
      ∀ᵐ x ∂μ, ∀ j, Tendsto (fun n => (a j n).indicatorAvg (A j) x) atTop (𝓝 (f j x)) := by
  classical
  choose a f hmeas hinv h01 hlim using fun j => exists_indicator_averages hT (hA j)
  let s (j : ι) (n : ℕ) := (Finset.range (n + 1)).biUnion fun k => (a j k).s
  have hs (j : ι) (n : ℕ) : (a j n).s ⊆ s j n :=
    Finset.subset_biUnion_of_mem (fun k => (a j k).s) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  refine ⟨fun j n => (a j n).enlarge (s j n) (hs j n), f, ?_, hmeas, hinv, h01, ?_⟩
  · intro j n m hnm
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ hnm))
  · refine ae_all_iff.mpr fun j => (hlim j).mono fun x hx => ?_
    exact hx.congr fun n => ((a j n).avg_enlarge (hs j n) _ x).symm

open scoped Classical in
/-- Unbundled interface for a list indexed by `ℕ`: exact supports, weights, indicator
formula and joint a.e. convergence. In particular it applies to any probability measure. -/
theorem exists_indicator_weights (A : ℕ → Set Ω) (hA : ∀ j, MeasurableSet (A j)) :
    ∃ (s : ℕ → ℕ → Finset G) (w : ℕ → ℕ → G → ℝ) (f : ℕ → Ω → ℝ),
      (∀ j, Monotone (s j)) ∧ (∀ j n g, 0 ≤ w j n g) ∧
      (∀ j n g, g ∉ s j n → w j n g = 0) ∧ (∀ j n, ∑ g ∈ s j n, w j n g = 1) ∧
      (∀ j, Measurable (f j)) ∧ (∀ j (g : G) x, f j (g • x) = f j x) ∧
      (∀ j x, f j x ∈ Icc 0 1) ∧ ∀ᵐ x ∂μ, ∀ j,
        Tendsto (fun n => ∑ g ∈ s j n, w j n g * (if g • x ∈ A j then 1 else 0))
          atTop (𝓝 (f j x)) := by
  obtain ⟨a, f, hmono, hmeas, hinv, h01, hlim⟩ := exists_indicator_averages_family hT A hA
  exact ⟨fun j n => (a j n).s, fun j n => (a j n).w, f, hmono, fun j n => (a j n).nonneg,
    fun j n => (a j n).zero_off, fun j n => (a j n).sum_one, hmeas, hinv, h01,
    by simpa only [Weights.indicatorAvg_apply] using hlim⟩

end Action

end

end Erdos101.MeanOrbit
