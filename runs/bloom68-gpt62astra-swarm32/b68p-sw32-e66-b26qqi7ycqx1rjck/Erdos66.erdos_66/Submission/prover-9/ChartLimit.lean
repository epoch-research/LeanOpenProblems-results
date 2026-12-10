import Submission.Chart
import Submission.KeyedAssembly

/-! # Probability interface of a physical rolling chart -/

namespace Erdos66.Roll.Chart

open Finset Filter AdditiveCombinatorics MeasureTheory ProbabilityTheory
open scoped Topology

variable (c : Roll.Chart)

/-- Physical set induced by activating a mask of keys. -/
def pick (ω : Key → Bool) : Set ℕ := {a | ∃ k, c.key a = some k ∧ ω k = true}

/-- Contribution of one ordered pair to a physical row. -/
noncomputable def hit (ω : Key → Bool) (n a : ℕ) : ℝ := by
  classical exact if a ∈ c.pick ω ∧ n-a ∈ c.pick ω then 1 else 0

/-- A row restricted to a source interval or arbitrary finite set of first summands. -/
noncomputable def slice (ω : Key → Bool) (n : ℕ) (s : Finset ℕ) : ℝ := ∑ a ∈ s, c.hit ω n a

theorem slice_nonneg (ω n s) : 0 ≤ c.slice ω n s := by
  unfold slice hit
  exact sum_nonneg fun a _ => by split <;> norm_num

/-- Physical rows in stage `k` can split at `m = P_{k−1}` into a central part and two equal fringes. -/
noncomputable def near (k n : ℕ) (ω : Key → Bool) : ℝ :=
  c.slice ω n (Ico (c.place (k-1)) (n+1-c.place (k-1)))

/-- One orientation of the far tail. -/
noncomputable def fringe (k n : ℕ) (ω : Key → Bool) : ℝ := c.slice ω n (range (c.place (k-1)))

/-- Targets at stage `k` (excludes zero even in stage zero). -/
def window (k : ℕ) : Finset ℕ := Ico (c.place k) (c.place (k+1))

noncomputable def scale (k : ℕ) : ℝ := Real.log (c.place k)

theorem scale_nonneg (k) : 0 ≤ c.scale k := Real.log_nonneg (by
  exact_mod_cast c.place_pos k)

theorem scale_le {k n : ℕ} (hn : n ∈ c.window k) : c.scale k ≤ Real.log n :=
  Real.log_le_log (by exact_mod_cast c.place_pos k) (by exact_mod_cast (mem_Ico.mp hn).1)

theorem mem_stage {n : ℕ} (hn : 0 < n) : n ∈ c.window (c.stage n) :=
  mem_Ico.mpr ⟨c.place_stage_le hn, c.lt_place_succ_stage _⟩

theorem rep_eq_slice (ω : Key → Bool) (n : ℕ) :
    (sumRep (c.pick ω) n : ℝ) = c.slice ω n (range (n+1)) := by
  classical
  rw [sumRep_def, card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem slice_split (ω : Key → Bool) {n m : ℕ} (hm : 2*m ≤ n+1) :
    c.slice ω n (range (n+1)) = c.slice ω n (Ico m (n+1-m)) + 2*c.slice ω n (range m) := by
  let f := c.hit ω n
  have hw (a : ℕ) (ha : a ≤ n) : f (n-a) = f a := by
    unfold f hit
    rw [show n - (n - a) = a by omega]
    split <;> rename_i h <;> split <;> tauto
  have h₁ := sum_Ico_consecutive f (m:=0) (show 0 ≤ m by omega) (show m ≤ n+1-m by omega)
  have h₂ := sum_Ico_consecutive f (m:=0) (show 0 ≤ n+1-m by omega) (show n+1-m ≤ n+1 by omega)
  have h₃ : ∑ a ∈ Ico (n+1-m) (n+1), f a = ∑ a ∈ Ico 0 m, f a := by
    apply sum_bij' (fun a _ => n-a) (fun a _ => n-a)
      <;> intro a ha <;> simp only [mem_Ico] at ha ⊢
    all_goals first | omega | exact (hw a (by omega)).symm
  change ∑ a ∈ range (n+1), f a = ∑ a ∈ Ico m (n+1-m), f a + 2*∑ a ∈ range m, f a
  simp only [Nat.Ico_zero_eq_range] at *; linarith

theorem rep_eq_near_add_fringe (ω : Key → Bool) {k n : ℕ} (hk : 1 ≤ k) (hn : n ∈ c.window k) :
    (sumRep (c.pick ω) n : ℝ) = c.near k n ω + 2*c.fringe k n ω := by
  apply (c.rep_eq_slice ω n).trans (c.slice_split ω ?_)
  have h₁ := Nat.mul_le_mul_left (c.place (k-1)) (c.slot (k-1)).hr
  rw [← c.place_succ, Nat.sub_add_cancel hk] at h₁
  have h₂ := (mem_Ico.mp hn).1
  omega

/-- Global Bernoulli key law for this physical chart. -/
noncomputable abbrev maskLaw (q : Key → unitInterval) : Measure (Key → Bool) :=
  Measure.infinitePi (fun i => bernoulliMeasure true false (q i))

/-- Activation event of one Bernoulli key. -/
def bitEvent (k : Key) : Set (Key → Bool) := {ω | ω k = true}

theorem measurable_bitEvent (k : Key) : MeasurableSet (bitEvent k) := by
  change MeasurableSet ((fun (ω : Key → Bool) => ω k) ⁻¹' {true})
  exact measurable_pi_apply _ (measurableSet_singleton _)

theorem maskLaw_bits_indep (q : Key → unitInterval) : iIndepSet bitEvent (maskLaw q) := by
  apply (iIndepSet_iff_meas_biInter measurable_bitEvent).mpr
  intro s
  have hi : iIndepFun (fun i (ω : Key → Bool) => ω i) (maskLaw q) :=
    iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)
  exact hi.measure_inter_preimage_eq_mul s (sets := fun _ => {true}) (fun _ _ => measurableSet_singleton _)

@[simp] theorem measureReal_bitEvent (q : Key → unitInterval) (k : Key) :
    (maskLaw q).real (bitEvent k) = q k := by
  change ((maskLaw q) ((fun ω => ω k) ⁻¹' {true})).toReal = _
  rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true),
    Measure.infinitePi_map_eval]
  exact KeyedAssembly.bernoulli_mass (q k) true

/-- Extend a finite mask by switching every unmentioned key off. -/
def completeMask (s : Finset Key) (b : s → Bool) (k : Key) : Bool :=
  if hk : k ∈ s then b ⟨k,hk⟩ else false

/-- This is the finite product-law expression to which any finite graph tail bound can be applied. -/
noncomputable def probTest (q : Key → unitInterval) (s : Finset Key) (B : (Key→Bool) → Prop) : ℝ := by
  classical exact ∑ b : s → Bool, if B (completeMask s b) then
    ∏ i : s, if b i then (q i : ℝ) else 1 - q i else 0

/-- Finite tests may use any convenient finite superset of their true graph keys. -/
theorem maskLaw_test (q : Key → unitInterval) (s : Finset Key) (B : (Key→Bool)→Prop)
    (dep : ∀ ω ω', (∀ k ∈ s, ω k = ω' k) → (B ω ↔ B ω')) :
    (maskLaw q).real {ω | B ω} = probTest q s B := by
  classical
  let P : KeyedAssembly.Pattern (fun _ : Key => Bool) :=
    ⟨s,univ.filter fun b => B (completeMask s b)⟩
  have hset : {ω | B ω} = P.event := by
    ext ω
    change B ω ↔ s.restrict ω ∈ univ.filter fun b => B (completeMask s b)
    simp only [mem_filter, mem_univ, true_and]
    apply dep
    intro k hk; simp [completeMask,hk,restrict]
  rw [hset, KeyedAssembly.Pattern.measureReal_event
    (fun i => bernoulliMeasure true false (q i))
    (fun i b => if b then (q i : ℝ) else 1-q i) (fun i b => KeyedAssembly.bernoulli_mass (q i) b)]
  simp [KeyedAssembly.Pattern.mass,P,probTest,sum_filter]

/-- All possible endpoint keys of the given finite slice. -/
noncomputable def scope (n : ℕ) (s : Finset ℕ) : Finset Key :=
  s.biUnion fun a => (c.key a).toFinset ∪ (c.key (n-a)).toFinset

theorem dependsOn_slice (n : ℕ) (s : Finset ℕ) :
    DependsOn (fun ω => c.slice ω n s) (c.scope n s) := by
  intro ω ω' heq
  apply sum_congr rfl
  intro a ha
  have keymem (b k) (hb : b = a ∨ b = n-a) (hk : c.key b = some k) : k ∈ c.scope n s := by
    apply mem_biUnion.mpr; use a,ha
    rcases hb with rfl|rfl <;> simp [hk]
  have mem_iff (b) (hb : b=a ∨ b=n-a) : b ∈ c.pick ω ↔ b ∈ c.pick ω' := by
    change (∃ k, c.key b = some k ∧ ω k = true) ↔ ∃ k, c.key b = some k ∧ ω' k = true
    constructor <;> rintro ⟨k,hk,hv⟩ <;>
      exact ⟨k,hk,by simpa only [← heq k (keymem b k hb hk)] using hv⟩
  unfold hit
  rw [propext (mem_iff _ (Or.inl rfl)), propext (mem_iff _ (Or.inr rfl))]

/-- Compress a finite union by equal events sharing the same signature. -/
theorem measure_union_by_sig {Ω β : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {α : Type*} [DecidableEq β] (T : Finset α) (sig : α → β) (E : α → Set Ω) (r : ℝ)
    (he : ∀ a ∈ T, ∀ b ∈ T, sig a = sig b → E a = E b)
    (hp : ∀ a ∈ T, μ.real (E a) ≤ r) :
    μ.real (⋃ a ∈ T, E a) ≤ ((T.image sig).card : ℝ) * r := by
  classical
  let U := T.image sig
  have pickRep (d : U) : ∃ a ∈ T, sig a = d := mem_image.mp d.2
  choose repr hr hs using pickRep
  have hsub : (⋃ a ∈ T, E a) ⊆ ⋃ d : U, E (repr d) := by
    intro ω hω
    obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp hω
    let d : U := ⟨sig a,mem_image_of_mem _ ha⟩
    refine Set.mem_iUnion.mpr ⟨d, ?_⟩
    rw [he _ (hr d) _ ha (hs d)]; exact h
  calc
    _ ≤ _ := measureReal_mono hsub
    _ ≤ ∑ d : U, μ.real (E (repr d)) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _d : U, r := sum_le_sum fun d _ => hp _ (hr d)
    _ = _ := by simp [U]

/-- Almost surely all row estimates hold in every sufficiently late stage. A single nuisance
event per stage is not charged multiple times to the possibly numerous fine signatures. -/
theorem ae_rows_of_compression {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {α : Type*} {β : ℕ → Type*} [∀ k, DecidableEq (β k)] (T : ℕ → Finset α)
    (sig : ∀ k, α → β k) (E : ℕ → α → Set Ω) (N : ℕ → Set Ω) (r : ℕ → ℝ)
    (he : ∀ᶠ k in atTop, ∀ a ∈ T k, ∀ b ∈ T k, sig k a = sig k b → E k a = E k b)
    (hs : Summable fun k => (((T k).image (sig k)).card : ℝ) * r k)
    (hn : Summable fun k => μ.real (N k))
    (hp : ∀ᶠ k in atTop, ∀ a ∈ T k, μ.real (E k a \ N k) ≤ r k) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∀ a ∈ T k, ω ∉ E k a := by
  let B (k) := N k ∪ (⋃ a ∈ T k, E k a \ N k)
  have hb : Summable fun k => μ.real (B k) := by
    apply (hn.add hs).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [he,hp] with k he' hp'
    have hh := measure_union_by_sig μ (T k) (sig k) (fun a => E k a \ N k) (r k)
      (fun a ha b hb h => by rw [he' a ha b hb h]) hp'
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_union_le ..).trans (add_le_add_right hh _)
  have hsum : ∑' k, μ (B k) ≠ ⊤ := by simpa [measureReal_def] using hb.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  refine hω.mono fun k hk a ha h => hk ?_
  by_cases hN : ω ∈ N k
  · exact Or.inl hN
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a,ha,h,hN⟩)

/-- A centered near-phase failure, with the threshold constant within the entire stage. -/
noncomputable def nearBad (z : ℕ → ℝ) (η : ℝ) (k n : ℕ) : Set (Key → Bool) :=
  {ω | η * c.scale k ≤ |c.near k n ω - z n|}

/-- Excess contribution from distant stages, in the small-first orientation. -/
noncomputable def farBad (η : ℝ) (k n : ℕ) : Set (Key → Bool) := {ω | η * c.scale k ≤ c.fringe k n ω}

/-- Pointwise assembly, with the data-oriented event conditions expressed almost surely. -/
theorem exists_of_ae_bounds (q : Key → unitInterval) (z : ℕ → ℝ) {d : ℝ}
    (hz : Tendsto (fun n : ℕ => z n / Real.log n) atTop (𝓝 d))
    (near_ae : ∀ η : ℝ, 0 < η → ∀ᵐ ω ∂maskLaw q, ∀ᶠ k in atTop, ∀ n ∈ c.window k,
      ω ∉ c.nearBad z η k n)
    (far_ae : ∀ η : ℝ, 0 < η → ∀ᵐ ω ∂maskLaw q, ∀ᶠ k in atTop, ∀ n ∈ c.window k,
      ω ∉ c.farBad η k n) :
    ∃ A : Set ℕ, Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 d) := by
  have good (j : ℕ) := (near_ae (1/(j+1)) (by positivity)).and (far_ae (1/(j+1)) (by positivity))
  obtain ⟨ω,hω⟩ := (ae_all_iff.mpr good).exists
  refine ⟨c.pick ω, Metric.tendsto_nhds.mpr fun η hη => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < η/8 by linarith)
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [c.tendsto_stage.eventually (hω j).1, c.tendsto_stage.eventually (hω j).2,
    eventually_gt_atTop 0, c.tendsto_stage.eventually_ge_atTop 1, hlog.eventually_gt_atTop 0,
    Metric.tendsto_nhds.mp hz _ (show 0 < η/2 by linarith)] with n hN hF hpos hk hl hm
  have hin := c.mem_stage hpos
  have hNear : |c.near (c.stage n) n ω - z n| < (1/((j:ℝ)+1))*c.scale (c.stage n) :=
    lt_of_not_ge (hN n hin)
  have hFar : c.fringe (c.stage n) n ω < (1/((j:ℝ)+1))*c.scale (c.stage n) :=
    lt_of_not_ge (hF n hin)
  have hScale := c.scale_le hin
  change 0 < Real.log n at hl
  have hM : (1/((j:ℝ)+1))*c.scale (c.stage n) ≤ (1/((j:ℝ)+1))*Real.log n :=
    mul_le_mul_of_nonneg_left hScale (by positivity)
  have hb : dist ((sumRep (c.pick ω) n : ℝ)/Real.log n) (z n/Real.log n) < η/2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hl, div_lt_iff₀ hl,
      c.rep_eq_near_add_fringe ω hk hin, abs_lt]
    have hZ : 0 ≤ c.fringe (c.stage n) n ω := c.slice_nonneg ..
    have hη' := mul_lt_mul_of_pos_right hj hl
    obtain ⟨hm₁,hm₂⟩ := abs_lt.mp hNear
    constructor <;> linarith
  exact (dist_triangle _ (z n/Real.log n) d).trans_lt (by linarith)

/-- Master chart conclusion from central mean, compressed near estimates, and uncompressed
far estimates. Concentration statements are permitted to depend on each fixed tolerance η. -/
theorem exists_of_tail_estimates (q : Key → unitInterval) {β : ℕ → Type*}
    [∀ k, DecidableEq (β k)] (sig : ∀ k : ℕ, ℕ → β k) (z : ℕ → ℝ) {d : ℝ}
    (hz : Tendsto (fun n : ℕ => z n / Real.log n) atTop (𝓝 d))
    (he : ∀ᶠ k in atTop, ∀ n ∈ c.window k, ∀ m ∈ c.window k, sig k n = sig k m →
      ∀ ω, c.near k n ω - z n = c.near k m ω - z m)
    (hn : ∀ η : ℝ, 0 < η → ∃ (r : ℕ → ℝ) (N : ℕ → Set (Key → Bool)),
      Summable (fun k => (((c.window k).image (sig k)).card : ℝ) * r k) ∧
      Summable (fun k => (maskLaw q).real (N k)) ∧
      ∀ᶠ k in atTop, ∀ n ∈ c.window k, (maskLaw q).real (c.nearBad z η k n \ N k) ≤ r k)
    (hf : ∀ η : ℝ, 0 < η → ∃ r : ℕ → ℝ, Summable (fun k => ((c.window k).card : ℝ) * r k) ∧
      ∀ᶠ k in atTop, ∀ n ∈ c.window k, (maskLaw q).real (c.farBad η k n) ≤ r k) :
    ∃ A : Set ℕ, Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 d) := by
  have near_ae (η : ℝ) (hη : 0 < η) : ∀ᵐ ω ∂maskLaw q, ∀ᶠ k in atTop, ∀ n ∈ c.window k,
      ω ∉ c.nearBad z η k n := by
    obtain ⟨r,N,hr,hN,hP⟩ := hn η hη
    apply ae_rows_of_compression (maskLaw q) c.window sig (c.nearBad z η) N r _ hr hN hP
    filter_upwards [he] with k hk n hn m hm hnm
    exact Set.ext fun ω => by simp only [nearBad,Set.mem_ofPred_eq,hk n hn m hm hnm ω]
  have far_ae (η : ℝ) (hη : 0 < η) : ∀ᵐ ω ∂maskLaw q, ∀ᶠ k in atTop, ∀ n ∈ c.window k,
      ω ∉ c.farBad η k n := by
    obtain ⟨r,hr,hp⟩ := hf η hη
    apply ae_rows_of_compression (maskLaw q) c.window (fun _ => id) (c.farBad η) (fun _ => ∅) r
    · exact .of_forall (fun k a _ b _ h => congrArg _ h)
    · simpa using hr
    · simp
    · simpa using hp
  exact c.exists_of_ae_bounds q z hz near_ae far_ae

/-- Borel--Cantelli for stagewise estimates; no per-target summation is implicit. -/
theorem ae_rows_of_stage_bound {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : ℕ → Finset α) (E : ℕ → α → Set Ω)
    (hs : Summable fun k => μ.real (⋃ n ∈ T k, E k n)) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∀ n ∈ T k, ω ∉ E k n := by
  have hsum : ∑' k, μ (⋃ n ∈ T k, E k n) ≠ ⊤ := by simpa [measureReal_def] using hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  exact hω.mono fun k hk n hn h => hk (Set.mem_iUnion₂.mpr ⟨n,hn,h⟩)

/-- Master chart conclusion when branch integrators directly bound the stage bad events. -/
theorem exists_of_stage_bounds (q : Key → unitInterval) (z : ℕ → ℝ) {d : ℝ}
    (hz : Tendsto (fun n : ℕ => z n / Real.log n) atTop (𝓝 d))
    (hn : ∀ η : ℝ, 0 < η → Summable fun k => (maskLaw q).real (⋃ n ∈ c.window k, c.nearBad z η k n))
    (hf : ∀ η : ℝ, 0 < η → Summable fun k => (maskLaw q).real (⋃ n ∈ c.window k, c.farBad η k n)) :
    ∃ A : Set ℕ, Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n) atTop (𝓝 d) :=
  c.exists_of_ae_bounds q z hz
    (fun η hη => ae_rows_of_stage_bound _ _ _ (hn η hη))
    (fun η hη => ae_rows_of_stage_bound _ _ _ (hf η hη))

end Erdos66.Roll.Chart
