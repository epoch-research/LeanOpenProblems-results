import Submission.DiscretePalm104
import Submission.SquareMax104

/-! Palm integral to spatial window bounds for stationary rank-array mark costs. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
open Erdos104.SquareMax Erdos104.DiscretePalm
namespace Erdos104.AreaJoin

variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι] [Fintype ι]

/-- Active token costs at the origin, without any choice of a typical slot. -/
noncomputable def rootCost (A : ι → Set Ω) (f : Ω × ι → ℝ) (ω : Ω) : ℝ :=
  ∑ i, (A i).indicator (fun v => f (v,i)) ω

omit [MeasurableSpace Ω] [MeasurableSpace ι] in
lemma rootCost_nonneg {A : ι → Set Ω} {f : Ω × ι → ℝ} (h : ∀ u, 0 ≤ f u) (ω : Ω) :
    0 ≤ rootCost A f ω := Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => h _) _

lemma rootCost_measurable {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    {f : Ω × ι → ℝ} (hf : Measurable f) : Measurable (rootCost A f) :=
  Finset.measurable_fun_sum _ fun i _ => (hf.comp measurable_prodMk_right).indicator (hA i)

lemma lintegral_rootCost {μ : Measure Ω} {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    {f : Ω × ι → ℝ} (hf : Measurable f) (h0 : ∀ u, 0 ≤ f u) :
    ∫⁻ ω, ENNReal.ofReal (rootCost A f ω) ∂μ = ∫⁻ u, ENNReal.ofReal (f u) ∂palm μ A := by
  rw [lintegral_palm hA hf.ennreal_ofReal]
  apply lintegral_congr
  intro ω
  rw [rootCost, ENNReal.ofReal_sum_of_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => h0 _) _,
    tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω ∈ A i <;> simp [h]

/-- Actual (unnormalized, real-valued) sum of active costs in a centered integer rank box. -/
noncomputable def window (τ : Grid → Ω → Ω) (A : ι → Set Ω) (f : Ω × ι → ℝ) (r : ℕ) (ω : Ω) : ℝ :=
  ∑ z ∈ sq 0 r, rootCost A f (τ z ω)

omit [MeasurableSpace Ω] [MeasurableSpace ι] in
lemma ofReal_window {τ : Grid → Ω → Ω} {A : ι → Set Ω} {f : Ω × ι → ℝ}
    (h0 : ∀ u, 0 ≤ f u) (r : ℕ) (ω : Ω) : ENNReal.ofReal (window τ A f r ω) =
    ssum τ (fun v => ENNReal.ofReal (rootCost A f v)) r ω :=
  ENNReal.ofReal_sum_of_nonneg fun _ _ => rootCost_nonneg h0 _

/-- A convenient real-variable card bound for boxes of possibly rounded real radii. -/
lemma card_ceil_le {D R : ℝ} (hD : 0 ≤ D) (hR : 1 ≤ R) :
    (((sq 0 ⌈D*R⌉₊).card : ℕ) : ℝ) ≤ (2*D+3)^2 * R^2 := by
  rw [card_sq]; push_cast
  have h := Nat.ceil_lt_add_one (mul_nonneg hD (by linarith : 0 ≤ R))
  calc
    (2*(⌈D*R⌉₊ : ℝ) + 1)^2 ≤ ((2*D+3)*R)^2 := by gcongr; linarith
    _ = _ := by ring

variable {μ : Measure Ω} {τ : Grid → Ω → Ω} {A : ι → Set Ω}

/-- Almost surely each full-cost window of scale `D R` has mass `O_ω(R²)`, with no
constraint on the jumps other than a first Palm moment. -/
theorem ae_window_bound (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (ha : ∀ x y ω, τ y (τ x ω) = τ (x+y) ω) (hA : ∀ i, MeasurableSet (A i))
    {f : Ω × ι → ℝ} (hf : Measurable f) (h0 : ∀ u, 0 ≤ f u)
    (hint : ∫⁻ u, ENNReal.ofReal (f u) ∂palm μ A ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ D : ℝ, 0 ≤ D → ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
      window τ A f ⌈D*R⌉₊ ω ≤ K * R^2 := by
  have hf' : Measurable (fun v => ENNReal.ofReal (rootCost A f v)) :=
    (rootCost_measurable hA hf).ennreal_ofReal
  have h := ae_bounded hτ ha hf' (by rwa [lintegral_rootCost hA hf h0])
  refine h.mono fun ω ⟨n,hn⟩ D hD => ?_
  refine ⟨((n : ℝ)+1)*(2*D+3)^2, by positivity, ?_⟩
  intro R hR
  have hW : window τ A f ⌈D*R⌉₊ ω ≤ (n : ℝ)*(sq 0 ⌈D*R⌉₊).card := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    simpa only [ofReal_window h0, ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)),
      ENNReal.ofReal_natCast] using (hn ⌈D*R⌉₊).le
  calc
    _ ≤ _ := hW
    _ ≤ ((n:ℝ)+1) * ((2*D+3)^2 * R^2) := by
      gcongr <;> try linarith
      exact card_ceil_le hD hR
    _ = _ := by ring

/-- If a nested family of bad tokens has Palm weight tending to zero, then all scaled
windows have arbitrarily small quadratic bad-mass coefficient past one finite cutoff.
The cutoff may depend on the sample, scale factor and tolerance, not the window radius. -/
theorem ae_window_small (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (ha : ∀ x y ω, τ y (τ x ω) = τ (x+y) ω) (hA : ∀ i, MeasurableSet (A i))
    {w : ℕ → Ω × ι → ℝ} (hm : ∀ t, Measurable (w t)) (h0 : ∀ t u, 0 ≤ w t u)
    (hanti : Antitone w) (hvan : Tendsto (fun t => ∫⁻ u, ENNReal.ofReal (w t u) ∂palm μ A)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∀ D : ℝ, 0 ≤ D → ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ R : ℝ, 1 ≤ R →
      window τ A (w t) ⌈D*R⌉₊ ω ≤ ε * R^2 := by
  classical
  let F (t : ℕ) (v : Ω) := ENNReal.ofReal (rootCost A (w t) v)
  have hmF (t : ℕ) : Measurable (F t) := (rootCost_measurable hA (hm t)).ennreal_ofReal
  have haF : Antitone F := by
    intro j k hjk ω
    apply ENNReal.ofReal_le_ofReal
    apply Finset.sum_le_sum
    intro i _
    by_cases h : ω ∈ A i <;> simp [h, hanti hjk _]
  have hvan' : Tendsto (fun t => ∫⁻ ω, F t ω ∂μ) atTop (𝓝 0) := by
    simpa only [F, lintegral_rootCost hA (hm _) (h0 _)] using hvan
  have h (k : ℕ) := ae_small_of_antitone hτ ha hmF haF hvan'
    (ENNReal.ofReal (1/((k:ℝ)+1))) (by simp; positivity)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  intro D hD ε hε
  have hc : 0 < (2*D+3)^2 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (div_pos hε hc)
  obtain ⟨T,hT⟩ := hω k
  refine ⟨T, fun t ht R hR => ?_⟩
  have he : 0 ≤ 1/((k:ℝ)+1) := by positivity
  have hW : window τ A (w t) ⌈D*R⌉₊ ω ≤ (1/((k:ℝ)+1))*(sq 0 ⌈D*R⌉₊).card := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    simpa only [ofReal_window (h0 t), ENNReal.ofReal_mul he, ENNReal.ofReal_natCast, F] using
      (hT t ht ⌈D*R⌉₊).le
  calc
    _ ≤ _ := hW
    _ ≤ (1/((k:ℝ)+1))*((2*D+3)^2*R^2) := by gcongr; exact card_ceil_le hD hR
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact (lt_div_iff₀ hc).mp hk |>.le

/-- From pointwise eventually good Palm clocks and an integrable (possibly unbounded) cost
to all spatial windows. Applied to cost `1 + ℓ` this covers both bad incidence and bad
outgoing-length budgets in the original mark clock. -/
theorem ae_window_small_bad (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (ha : ∀ x y ω, τ y (τ x ω) = τ (x+y) ω) (hA : ∀ i, MeasurableSet (A i))
    {c : Ω × ι → ℝ} (hc : Measurable c) (h0 : ∀ u, 0 ≤ c u)
    (hint : ∫⁻ u, ENNReal.ofReal (c u) ∂palm μ A ≠ ∞) {B : ℕ → Set (Ω × ι)}
    (hB : ∀ t, MeasurableSet (B t)) (hanti : Antitone B)
    (hgood : ∀ᵐ u ∂palm μ A, ∃ t, u ∉ B t) :
    ∀ᵐ ω ∂μ, ∀ D : ℝ, 0 ≤ D → ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∀ R : ℝ, 1 ≤ R →
      window τ A ((B t).indicator c) ⌈D*R⌉₊ ω ≤ ε * R^2 := by
  apply ae_window_small hτ ha hA (hm := fun t => hc.indicator (hB t))
    (h0 := fun t u => indicator_nonneg (fun x _ => h0 x) u)
  · intro j k hjk u
    by_cases hk : u ∈ B k
    · simp [hk,hanti hjk hk]
    · simp [hk, indicator_nonneg (fun x (_ : x ∈ B j) => h0 x) u]
  · have hm (t : ℕ) := (hc.indicator (hB t)).ennreal_ofReal
    have hd (t : ℕ) : (fun u => ENNReal.ofReal ((B t).indicator c u)) ≤ᵐ[palm μ A]
        (fun u => ENNReal.ofReal (c u)) := ae_of_all _ fun u =>
      ENNReal.ofReal_le_ofReal (by by_cases h : u ∈ B t <;> simp [h,h0 u])
    have hlim := tendsto_lintegral_of_dominated_convergence (fun u => ENNReal.ofReal (c u))
      (f := fun _ => 0) hm hd hint
    simp only [lintegral_zero] at hlim
    refine hlim (hgood.mono fun u ⟨t,ht⟩ => ?_)
    apply tendsto_atTop_of_eventually_const (i₀ := t)
    intro j hj
    simp [Set.indicator_of_notMem (fun h => ht (hanti hj h))]

omit [MeasurableSpace Ω] [MeasurableSpace ι] in
/-- Any list of distinct marked slots in a rank square can be charged to the
stationary full-square cost there; list and slot names need not be measurable. -/
lemma sum_of_packed {β : Type*} (S : Finset β) {f : Ω × ι → ℝ} {mass : β → ℝ}
    (tok : β → Grid × ι) (hinj : Set.InjOn tok (S : Set β)) {r : ℕ} {ω : Ω}
    (hpos : ∀ i ∈ S, (tok i).1 ∈ sq 0 r)
    (hact : ∀ i ∈ S, τ (tok i).1 ω ∈ A (tok i).2)
    (hle : ∀ i ∈ S, mass i ≤ f (τ (tok i).1 ω,(tok i).2))
    (h0 : ∀ u, 0 ≤ f u) : ∑ i ∈ S, mass i ≤ window τ A f r ω := by
  classical
  let F (u : Grid × ι) := (A u.2).indicator (fun v => f (v,u.2)) (τ u.1 ω)
  have hmass (i : β) (hi : i ∈ S) : mass i ≤ F (tok i) := by simpa [F,hact i hi] using hle i hi
  have hsub : S.image tok ⊆ sq 0 r ×ˢ Finset.univ := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_product.mpr ⟨hpos x hx,Finset.mem_univ _⟩
  calc
    _ ≤ ∑ i ∈ S, F (tok i) := Finset.sum_le_sum hmass
    _ = ∑ u ∈ S.image tok, F u := (Finset.sum_image hinj).symm
    _ ≤ ∑ u ∈ sq 0 r ×ˢ Finset.univ, F u := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun u _ _ => Set.indicator_nonneg (fun x _ => h0 _) _)
    _ = _ := Finset.sum_product ..

end Erdos104.AreaJoin
