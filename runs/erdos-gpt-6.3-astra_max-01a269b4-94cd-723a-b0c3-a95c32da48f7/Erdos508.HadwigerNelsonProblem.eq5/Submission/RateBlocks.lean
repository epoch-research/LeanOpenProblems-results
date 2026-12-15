import Submission.Books

/-!
# Short descriptions of blocks with early returns

At a given time in a trajectory we can always send coarse observations
for a whole block of length `L`. If we visit `K` in the first `q` steps,
we send just these first `q` observations instead, including the membership
bits for `K`. When starting in `K`, the latter option is available with
high probability uniformly in the starting time. We can choose `L` *after*
choosing `q`.
-/

open MeasureTheory Filter Set Topology
noncomputable section
namespace HN.Harm.Coding

lemma net {K : Set X} (hK : MeasurableSet K) (z : A) {s : ℝ} (hs : 0 < s) :
    ∃ B : Book X, ∀ χ ψ, B.tag χ = B.tag ψ →
      dist (obs z χ) (obs z ψ) < s ∧ (χ ∈ K ↔ ψ ∈ K) := by
  let U (χ : X) := {ψ : X | dist (obs z ψ) (obs z χ) < s/2}
  have ho (χ : X) : IsOpen (U χ) :=
    isOpen_lt ((continuous_obs z).dist continuous_const) continuous_const
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho fun χ _ =>
    mem_iUnion.mpr ⟨χ,by simp [U,hs]⟩
  let f : X → Prop × (T → Prop) := fun χ => (χ ∈ K, fun t => χ ∈ U t)
  have hf : Measurable f :=
    (measurableSet_setOfPred.mp hK).prodMk
      (measurable_pi_iff.mpr fun t => measurableSet_setOfPred.mp (ho t).measurableSet)
  refine ⟨Book.flat f (fun t => (measurableSet_singleton t).preimage hf), ?_⟩
  intro χ ψ h
  change f χ = f ψ at h
  obtain ⟨t,ht,hχ⟩ := mem_iUnion₂.mp (hT (mem_univ χ))
  have hψ : ψ ∈ U t := (congrFun (congrArg Prod.snd h) ⟨t,ht⟩).mp hχ
  exact ⟨(dist_triangle_right _ _ (obs z t)).trans_lt ((add_lt_add hχ hψ).trans_eq (add_halves s)),
    (congrArg Prod.fst h).to_iff⟩

def rot (j : ℕ) : X → X := act (rho ^ j)

@[fun_prop] lemma continuous_rot (j : ℕ) : Continuous (rot j) := continuous_act _

lemma rot_add (j k : ℕ) (χ : X) : rot j (rot k χ) = rot (k+j) χ := by
  rw [rot, rot, rot, Nat.add_comm, pow_add, act_mul]

private def soon (K : Set X) (q : ℕ) : Set X := {χ | ∃ i : ℕ, i < q ∧ rot i χ ∈ K}

private lemma soon_meas {K : Set X} (hK : MeasurableSet K) (q : ℕ) : MeasurableSet (soon K q) := by
  unfold soon
  rw [ofPred_exists]
  exact .iUnion fun i => (MeasurableSet.const (i < q)).inter
    (hK.preimage (continuous_rot i).measurable)

variable {μ : Measure X} [IsProbabilityMeasure μ] {K : Set X}

/-- The saturation by all future visits contains both `K` and every time
translate of the event of a visit within `q` steps. -/
private lemma early_return (hr : Radial μ) (hK : MeasurableSet K) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, ∀ k : ℕ, μ.real ((rot k ⁻¹' soon K q)ᶜ ∩ K) < ε := by
  let S := ⋃ q, soon K q
  have hm : Monotone (soon K) := by
    rintro a b hab χ ⟨i,hi,hχ⟩
    exact ⟨i,lt_of_lt_of_le hi hab,hχ⟩
  have ht : Tendsto (fun q => μ.real (soon K q)) atTop (𝓝 (μ.real S)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ S)).comp (tendsto_measure_iUnion_atTop hm)
  obtain ⟨q,hq⟩ := (ht.eventually_const_lt (show μ.real S - ε < μ.real S by linarith)).exists
  refine ⟨q, fun k => ?_⟩
  have sub : rot k ⁻¹' soon K q ⊆ S := by
    rintro χ ⟨i,-,hχ⟩
    exact mem_iUnion.mpr ⟨k+i+1, k+i, by omega, by rwa [← rot_add]⟩
  have subK : K ⊆ S := fun χ hχ => mem_iUnion.mpr ⟨1,0, by omega, by simpa [rot]⟩
  have hp : MeasurePreserving (rot k) μ μ := hr _ (by rw [norm_pow, norm_rho, one_pow])
  calc
    _ ≤ μ.real (S \ (rot k ⁻¹' soon K q)) := measureReal_mono fun _ h => ⟨subK h.2,h.1⟩
    _ = μ.real S - μ.real (soon K q) := by
      rw [measureReal_sdiff sub ((soon_meas hK q).preimage hp.measurable),
        hp.measureReal_preimage (soon_meas hK q).nullMeasurableSet]
    _ < ε := by linarith

lemma bounded (B : Book X) : ∃ c : ℝ, 0 < c ∧ ∀ χ, B.price χ ≤ c := by
  obtain ⟨r,hr⟩ := (finite_range B.cost).bddAbove
  exact ⟨max 1 r, lt_max_of_lt_left one_pos, fun χ =>
    le_max_of_le_right (hr ⟨B.tag χ,rfl⟩)⟩

private def segment (B : Book X) (k n : ℕ) :=
  Book.many (fun i : Fin n => B.pull (rot (k + i.val)) (continuous_rot _).measurable)

private lemma segment_tag {B : Book X} {k n : ℕ} {χ ψ : X}
    (h : (segment B k n).tag χ = (segment B k n).tag ψ) (i : ℕ) (hi : i < n) :
    B.tag (rot (k+i) χ) = B.tag (rot (k+i) ψ) := Book.many_tag.mp h ⟨i,hi⟩

private lemma segment_price {B : Book X} {c : ℝ} (hc : ∀ χ, B.price χ ≤ c)
    (k n : ℕ) (χ : X) : (segment B k n).price χ ≤ n * c := by
  rw [segment, Book.many_price]
  calc
    _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => hc _
    _ = _ := by simp [nsmul_eq_mul]

private def block (hK : MeasurableSet K) (B : Book X) (q L k : ℕ) :=
  Book.either (rot k ⁻¹' soon K q) ((soon_meas hK q).preimage (continuous_rot k).measurable)
    (segment B k q) (segment B k (L+1))

private lemma block_price (hK : MeasurableSet K) {B : Book X} {c : ℝ} (hc : 0 < c)
    (hB : ∀ χ, B.price χ ≤ c) (q L k : ℕ) :
    (∫ χ in K, (block hK B q L k).price χ ∂μ) ≤ (q * c + Real.log 2) +
      μ.real ((rot k ⁻¹' soon K q)ᶜ ∩ K) * ((L+1 : ℝ) * c) := by
  let E := (rot k ⁻¹' soon K q)ᶜ
  have hE : MeasurableSet E := ((soon_meas hK q).preimage (continuous_rot k).measurable).compl
  have hn : 0 ≤ q * c + Real.log 2 := add_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  calc
    _ ≤ ∫ χ in K, (q * c + Real.log 2) + E.indicator (fun _ => ((L+1 : ℝ) * c)) χ ∂μ := by
      refine integral_mono ((block hK B q L k).integrable _)
        ((integrable_const _).add ((integrable_const _).indicator hE)) fun χ => ?_
      refine (Book.either_price _ _ _ _).trans (add_le_add
        (add_le_add_left (segment_price hB k q χ) _) ?_)
      apply indicator_le_indicator
      simpa only [Nat.cast_add, Nat.cast_one] using segment_price hB k (L+1) χ
    _ ≤ _ := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hE), setIntegral_const,
        integral_indicator_const _ hE, measureReal_restrict_apply hE, smul_eq_mul, smul_eq_mul]
      exact add_le_add (mul_le_of_le_one_left hn measureReal_le_one) le_rfl

/-- Matching tags locate an initial segment of close observations, followed
by either the end of the block or a common visit to `K`. -/
def Marks (K : Set X) (L k : ℕ) (χ ψ : X) : Prop :=
  ∃ j : ℕ, (∀ i ≤ j, dist (obs (rho^(k+i)) χ) (obs (rho^(k+i)) ψ) < 1/100) ∧
    (L ≤ j ∨ (rot (k+j) χ ∈ K ∧ rot (k+j) ψ ∈ K))

private lemma block_marks {hK : MeasurableSet K} {B : Book X}
    (hB : ∀ χ ψ, B.tag χ = B.tag ψ →
      dist (obs 1 χ) (obs 1 ψ) < 1/100 ∧ (χ ∈ K ↔ ψ ∈ K))
    {q L k : ℕ} {χ ψ : X} (h : (block hK B q L k).tag χ = (block hK B q L k).tag ψ) :
    Marks K L k χ ψ := by
  have hs {n : ℕ} (hn : (segment B k n).tag χ = (segment B k n).tag ψ) (i : ℕ) (hi : i < n) :
      dist (obs (rho^(k+i)) χ) (obs (rho^(k+i)) ψ) < 1/100 ∧
      (rot (k+i) χ ∈ K ↔ rot (k+i) ψ ∈ K) := by
    simpa only [rot,obs_act,mul_one] using hB _ _ (segment_tag hn i hi)
  rcases Book.either_tag h with ⟨⟨j,hj,hχ⟩,-,he⟩|⟨-,-,he⟩
  · rw [rot_add] at hχ
    exact ⟨j, fun i hi => (hs he i (lt_of_le_of_lt hi hj)).1,
      .inr ⟨hχ,(hs he j hj).2.mp hχ⟩⟩
  · exact ⟨L,fun i hi => (hs he i (Nat.lt_succ_of_le hi)).1,.inl le_rfl⟩

lemma blocks (hr : Radial μ) (hK : MeasurableSet K) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℕ, 0 < L ∧ ∃ W : ℕ → Book X,
      (∀ k, (∫ χ in K, (W k).price χ ∂μ) ≤ a * L) ∧
      ∀ k χ ψ, (W k).tag χ = (W k).tag ψ → Marks K L k χ ψ := by
  obtain ⟨B,hB⟩ := net hK 1 (show (0:ℝ) < 1/100 by norm_num)
  obtain ⟨c,hc,hcB⟩ := bounded B
  obtain ⟨q,hq⟩ := early_return hr hK (div_pos ha (show 0 < 4*c by positivity))
  have hl : ∀ᶠ L : ℕ in atTop, q * c + Real.log 2 < a/2 * L :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos ha)).eventually
      (eventually_gt_atTop _)
  obtain ⟨L,hL,hL'⟩ := ((eventually_gt_atTop (0:ℕ)).and hl).exists
  refine ⟨L,hL,block hK B q L,fun k => ?_,fun _ _ _ => block_marks hB⟩
  calc
    _ ≤ _ := block_price hK hc hcB q L k
    _ ≤ a/2 * L + a/(4*c) * ((L+1 : ℝ) * c) :=
      add_le_add hL'.le (mul_le_mul_of_nonneg_right (hq k).le (by positivity))
    _ = a/2 * L + a/4 * (L+1 : ℝ) := by field_simp
    _ ≤ a * L := by nlinarith [show (1:ℝ) ≤ L from Nat.one_le_cast.mpr hL]

end HN.Harm.Coding
