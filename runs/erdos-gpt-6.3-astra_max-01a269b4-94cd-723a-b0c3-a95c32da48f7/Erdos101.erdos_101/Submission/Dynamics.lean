import Submission.Geometry

/-!
# Extreme stationary laws on compact spaces

We need square averages for the action of the integer lattice in two dimensions. We
use extremality of probability laws directly, without an ergodic decomposition. First
establish mean convergence by compactness. A covering estimate for lattice squares then
yields the maximal inequality and pointwise convergence. Extremality passes to measurable
equivariant factors.
-/

/-
# Extreme probability measures in a compact face

A nonempty compact face contains a measure extreme in the ambient family, even
if the family is not convex. We use minimality among compact faces and the fact
that continuous real integrals separate measures. The separation hypothesis
`HasOuterApproxClosed` holds in particular on metrizable spaces.
-/

namespace Four

noncomputable section

open MeasureTheory Set

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The measure `μ` is the mixture of `ν` and `ξ` with weight `t` on `ν`,
tested against continuous functions. -/
def Mix (t : ℝ) (μ ν ξ : ProbabilityMeasure X) : Prop :=
  ∀ f : C(X, ℝ), (∫ x, f x ∂(μ : Measure X)) =
    t * (∫ x, f x ∂(ν : Measure X)) + (1 - t) * (∫ x, f x ∂(ξ : Measure X))

/-- An extreme member of `A` has no nontrivial mixture representation in `A`. -/
def Extremal (A : Set (ProbabilityMeasure X)) (μ : ProbabilityMeasure X) : Prop :=
  μ ∈ A ∧ ∀ {ν ξ : ProbabilityMeasure X}, ν ∈ A → ξ ∈ A →
    ∀ {t : ℝ}, 0 < t → t < 1 → Mix t μ ν ξ → ν = μ ∧ ξ = μ

/-- A face of `A` contains the components in `A` of each strict mixture it contains. -/
def Face (A B : Set (ProbabilityMeasure X)) : Prop :=
  B ⊆ A ∧ ∀ {μ ν ξ : ProbabilityMeasure X}, μ ∈ B → ν ∈ A → ξ ∈ A →
    ∀ {t : ℝ}, 0 < t → t < 1 → Mix t μ ν ξ → ν ∈ B ∧ ξ ∈ B

section Separation

variable [HasOuterApproxClosed X] [BorelSpace X]

/-- Continuous real integrals determine a probability measure. -/
theorem prob_eq_of_integrals_eq {μ ν : ProbabilityMeasure X}
    (h : ∀ f : C(X, ℝ), (∫ x, f x ∂(μ : Measure X)) = ∫ x, f x ∂(ν : Measure X)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ h f.toContinuousMap

/-- Recover the equality of measures from the identity on continuous tests. -/
theorem Mix.measure_eq {t : ℝ} {μ ν ξ : ProbabilityMeasure X} (ht : 0 < t) (ht' : t < 1)
    (h : Mix t μ ν ξ) : (μ : Measure X) =
      ENNReal.ofReal t • (ν : Measure X) + ENNReal.ofReal (1 - t) • (ξ : Measure X) := by
  have hν : IsFiniteMeasure (ENNReal.ofReal t • (ν : Measure X)) := ⟨by simp⟩
  have hξ : IsFiniteMeasure (ENNReal.ofReal (1 - t) • (ξ : Measure X)) := ⟨by simp⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_add_measure (f.integrable _) (f.integrable _),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht'.le), smul_eq_mul, smul_eq_mul]
  exact h f.toContinuousMap

end Separation

variable {A B : Set (ProbabilityMeasure X)}

theorem Face.refl (A : Set (ProbabilityMeasure X)) : Face A A :=
  ⟨Subset.rfl, fun {_ _ _} _ hν hξ {_} _ _ _ ↦ ⟨hν, hξ⟩⟩

/-- A nonempty intersection of faces of `A` is a face of `A`. -/
theorem Face.sInter {S : Set (Set (ProbabilityMeasure X))} (hne : S.Nonempty)
    (hf : ∀ D ∈ S, Face A D) : Face A (⋂₀ S) := by
  obtain ⟨C, hC⟩ := hne
  refine ⟨(sInter_subset_of_mem hC).trans (hf C hC).1, ?_⟩
  intro μ ν ξ hμ hν hξ t ht ht' hmix
  have h (D) (hD : D ∈ S) :=
    (hf D hD).2 (mem_sInter.mp hμ D hD) hν hξ ht ht' hmix
  exact ⟨mem_sInter.mpr fun D hD ↦ (h D hD).1, mem_sInter.mpr fun D hD ↦ (h D hD).2⟩

private theorem eq_of_max_mix {t u v m : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : u ≤ m) (hv : v ≤ m) (heq : t * u + (1 - t) * v = m) : u = m ∧ v = m := by
  have hs : 0 < 1 - t := sub_pos.mpr ht'
  constructor
  · refine hu.eq_or_lt.elim id fun hlt ↦ ?_
    linarith only [heq, mul_lt_mul_of_pos_left hlt ht, mul_le_mul_of_nonneg_left hv hs.le]
  · refine hv.eq_or_lt.elim id fun hlt ↦ ?_
    linarith only [heq, mul_le_mul_of_nonneg_left hu ht.le, mul_lt_mul_of_pos_left hlt hs]

/-- Within a face, the measures attaining an upper bound on a continuous
integral again form a face of the original family. -/
theorem Face.integral_max (hf : Face A B) (f : C(X, ℝ)) {m : ℝ}
    (hub : ∀ μ ∈ B, (∫ x, f x ∂(μ : Measure X)) ≤ m) :
    Face A (B ∩ {μ | (∫ x, f x ∂(μ : Measure X)) = m}) := by
  refine ⟨inter_subset_left.trans hf.1, ?_⟩
  rintro μ ν ξ ⟨hμ, heq⟩ hν hξ t ht ht' hmix
  obtain ⟨hνB, hξB⟩ := hf.2 hμ hν hξ ht ht' hmix
  obtain ⟨h₁, h₂⟩ := eq_of_max_mix ht ht' (hub ν hνB) (hub ξ hξB) ((hmix f).symm.trans heq)
  exact ⟨⟨hνB, h₁⟩, ⟨hξB, h₂⟩⟩

variable [HasOuterApproxClosed X] [BorelSpace X]

private theorem exists_minimal_compact_face (hB : IsCompact B) (hne : B.Nonempty)
    (hf : Face A B) :
    ∃ C, C ⊆ B ∧ Minimal (fun D ↦ IsCompact D ∧ D.Nonempty ∧ Face A D) C := by
  refine zorn_superset_nonempty {D | IsCompact D ∧ D.Nonempty ∧ Face A D} ?_ B ⟨hB, hne, hf⟩
  intro S hS hchain hSn
  have hSc (D) (hD : D ∈ S) : IsCompact D := (hS hD).1
  have hScl (D) (hD : D ∈ S) : IsClosed D := (hSc D hD).isClosed
  have hSd : IsChain (· ⊇ ·) S := hchain.symm
  have hneS : Nonempty S := hSn.to_subtype
  refine ⟨⋂₀ S, ⟨?_, ?_, Face.sInter hSn (fun _ hD ↦ (hS hD).2.2)⟩,
    fun _ hD ↦ sInter_subset_of_mem hD⟩
  · obtain ⟨D, hD⟩ := hSn
    exact (hSc D hD).of_isClosed_subset (isClosed_sInter hScl) (sInter_subset_of_mem hD)
  · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hSd.directedOn
      (fun _ hD ↦ (hS hD).2.1) hSc hScl

/-- A nonempty compact face contains an extreme measure of the ambient family. -/
theorem face_has_extremal [CompactSpace X] (hB : IsCompact B) (hne : B.Nonempty)
    (hf : Face A B) : ∃ μ ∈ B, Extremal A μ := by
  obtain ⟨C, hCB, hmin⟩ := exists_minimal_compact_face hB hne hf
  obtain ⟨hC, hCne, hface⟩ := hmin.1
  obtain ⟨μ, hμ⟩ := hCne
  -- Every continuous integral is constant on the minimal face: its maximizers
  -- form a nonempty compact subface, hence must exhaust the face.
  have unique (ν) (hν : ν ∈ C) : ν = μ := by
    apply prob_eq_of_integrals_eq
    intro f
    let F : ProbabilityMeasure X → ℝ := fun ρ ↦ ∫ x, f x ∂(ρ : Measure X)
    have hc : Continuous F := ProbabilityMeasure.continuous_integral_continuousMap f
    obtain ⟨ρ, hρ, hm⟩ := hC.exists_isMaxOn ⟨μ, hμ⟩ hc.continuousOn
    have hsub : C ⊆ C ∩ {σ | F σ = F ρ} := by
      refine hmin.2 ?_ inter_subset_left
      exact ⟨hC.inter_right (isClosed_eq hc continuous_const), ⟨ρ, hρ, rfl⟩,
        hface.integral_max f (isMaxOn_iff.mp hm)⟩
    exact Eq.trans (hsub hν).2 (Eq.symm (hsub hμ).2)
  refine ⟨μ, hCB hμ, hface.1 hμ, ?_⟩
  intro ν ξ hν hξ t ht ht' hmix
  obtain ⟨hνC, hξC⟩ := hface.2 hμ hν hξ ht ht' hmix
  exact ⟨unique ν hνC, unique ξ hξC⟩

end

end Four

/- # Invariant probability laws for two commuting shifts

Box averages of arbitrary initial laws have only invariant limits. For an
extreme invariant law, apply this to a pair of complementary perturbations
of that law, chosen according to the sign of the deviation of an average.
This gives convergence in mean, first for continuous tests and then in L¹.
-/

namespace Four

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

/-- A continuous action of the integer lattice. -/
structure Act (X : Type*) [TopologicalSpace X] where
  shift : Z → X → X
  cont : ∀ i, Continuous (shift i)
  zero : ∀ x, shift 0 x = x
  add : ∀ i j x, shift (i+j) x = shift i (shift j x)

/-- The square of lattice points of radius `n` about the origin. -/
def sq (n : ℕ) : Finset Z := Icc (-(n:ℤ),-(n:ℤ)) (n,n)

theorem sq_card (n : ℕ) : (sq n).card = (2 * n + 1) ^ 2 := by
  rw [sq, card_Icc_prod, Int.card_Icc, pow_two]
  congr 1 <;> dsimp <;> omega

theorem sq_card_pos (n : ℕ) : 0 < (sq n).card := by
  rw [sq_card]
  positivity

/- Boundary estimate for translates of squares -/

private theorem sq_boundary_ratio (k : ℕ) (B : ℝ) :
    Tendsto (fun n : ℕ ↦ (((sq (n+k)).card : ℝ) / (sq n).card - 1) * B) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have h := ((((ht.const_div_atTop (2 * (k : ℝ))).const_add 1).pow 2).sub_const 1).mul_const B
  simp only [add_zero, one_pow, sub_self, zero_mul] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [sq_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp
  ring

private theorem sq_partial_sum_bound (n k : ℕ) {s : Finset Z} (hs : s ⊆ sq (n+k))
    (hc : s.card = (sq n).card) {g : Z → ℝ} {B : ℝ} (hg : ∀ i, |g i| ≤ B) :
    |(∑ i ∈ sq (n+k), g i) / (sq n).card - (∑ i ∈ s, g i) / (sq n).card| ≤
      (((sq (n+k)).card : ℝ) / (sq n).card - 1) * B := by
  rw [← sub_div, ← sum_sdiff_eq_sub hs, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sq n).card)]
  have hpos : (0 : ℝ) < (sq n).card := by exact_mod_cast sq_card_pos n
  have hc' := card_le_card hs
  have h := (abs_sum_le_sum_abs g _).trans <|
    sum_le_card_nsmul (sq (n+k) \ s) (fun i ↦ |g i|) B (fun i _ ↦ hg i)
  refine (div_le_div_of_nonneg_right h hpos.le).trans_eq ?_
  rw [nsmul_eq_mul, card_sdiff_of_subset hs, Nat.cast_sub hc', hc]
  field_simp

/-- Translation changes the average over a square by a quantity tending to
zero, uniformly for tests bounded by `B` (which may vary with the radius). -/
theorem sq_shift_tendsto (j : Z) {g : ℕ → Z → ℝ} {B : ℝ} (hg : ∀ n i, |g n i| ≤ B) :
    Tendsto (fun n ↦ (∑ i ∈ sq n, g n (j + i)) / (sq n).card -
      (∑ i ∈ sq n, g n i) / (sq n).card) atTop (𝓝 0) := by
  let k := j.1.natAbs + j.2.natAbs
  have hb := sq_boundary_ratio k B
  have h := hb.add hb
  rw [add_zero] at h
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ abs_nonneg _) ?_
  intro n
  let s := (sq n).map (Equiv.addLeft j).toEmbedding
  have hsub : s ⊆ sq (n+k) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    change j + i ∈ sq (n+k)
    simp only [sq, mem_Icc, Prod.le_def, Prod.fst_add, Prod.snd_add, k] at hi ⊢
    omega
  have hsub' : sq n ⊆ sq (n+k) := by
    intro i hi
    simp only [sq, mem_Icc, Prod.le_def] at hi ⊢
    omega
  have heq : (∑ i ∈ sq n, g n (j + i)) = ∑ i ∈ s, g n i :=
    (sum_map (sq n) (Equiv.addLeft j).toEmbedding (g n)).symm
  simp only [Function.comp_apply, heq]
  refine (abs_sub_le _ ((∑ i ∈ sq (n+k), g n i) / (sq n).card) _).trans ?_
  rw [abs_sub_comm]
  exact add_le_add (sq_partial_sum_bound n k hsub (card_map _) (hg n))
    (sq_partial_sum_bound n k hsub' rfl (hg n))

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

namespace Act

section Basic

variable (T : Act X)

/-- The laws preserved by every shift. -/
def Inv : Set (ProbabilityMeasure X) := {μ | ∀ i : Z,
    MeasurePreserving (T.shift i) (μ : Measure X) (μ : Measure X)}

/-- Average a function over a square of shifts. -/
def avg (n : ℕ) (f : X → ℝ) (x : X) := (∑ i ∈ sq n, f (T.shift i x)) / (sq n).card

omit [MeasurableSpace X] in
theorem continuous_avg (n : ℕ) {f : X → ℝ} (hf : Continuous f) : Continuous (T.avg n f) := by
  exact (continuous_finsetSum _ fun i _ ↦ hf.comp (T.cont i)).div_const _

theorem integrable_avg (n : ℕ) {μ : ProbabilityMeasure X} (hμ : μ ∈ T.Inv) {f : X → ℝ}
    (hf : Integrable f (μ : Measure X)) : Integrable (T.avg n f) (μ : Measure X) := by
  exact (integrable_finsetSum _ fun i _ ↦
    (hμ i).integrable_comp_of_integrable hf).div_const _

theorem integral_avg (n : ℕ) {μ : ProbabilityMeasure X} (hμ : μ ∈ T.Inv) {f : X → ℝ}
    (hf : Integrable f (μ : Measure X)) :
    (∫ x, T.avg n f x ∂(μ : Measure X)) = ∫ x, f x ∂(μ : Measure X) := by
  have hi (i : Z) :
      (∫ x, f (T.shift i x) ∂(μ : Measure X)) = ∫ x, f x ∂(μ : Measure X) := by
    rw [← integral_map (hμ i).measurable.aemeasurable, (hμ i).map_eq]
    rw [(hμ i).map_eq]
    exact hf.aestronglyMeasurable
  unfold avg
  rw [integral_div, integral_finsetSum _ (f := fun i x ↦ f (T.shift i x))
    (fun i _ ↦ (hμ i).integrable_comp_of_integrable hf)]
  simp only [hi, sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (sq n).card := by exact_mod_cast sq_card_pos n
  exact mul_div_cancel_left₀ _ hpos.ne'

-- For the L¹ approximation step, compare the deviations for two tests.
private theorem avg_dev_bound (n : ℕ) {μ : ProbabilityMeasure X} (hμ : μ ∈ T.Inv)
    {f g : X → ℝ} (hf : Integrable f (μ : Measure X)) (hg : Integrable g (μ : Measure X)) :
    (∫ x, |T.avg n f x - ∫ y, f y ∂(μ : Measure X)| ∂(μ : Measure X)) ≤
      (∫ x, |T.avg n g x - ∫ y, g y ∂(μ : Measure X)| ∂(μ : Measure X)) +
        2 * ∫ x, |f x - g x| ∂(μ : Measure X) := by
  let d (x : X) := |f x - g x|
  let m := ∫ x, d x ∂(μ : Measure X)
  let e (u : X → ℝ) (x : X) := |T.avg n u x - ∫ y, u y ∂(μ : Measure X)|
  have hd : Integrable d (μ : Measure X) := (hf.sub hg).abs
  have he {u : X → ℝ} (hu : Integrable u (μ : Measure X)) : Integrable (e u) (μ : Measure X) :=
    ((T.integrable_avg n hμ hu).sub (integrable_const _)).abs
  have hm : |(∫ x, g x ∂(μ : Measure X)) - ∫ x, f x ∂(μ : Measure X)| ≤ m := by
    rw [abs_sub_comm, ← integral_sub hf hg]
    exact abs_integral_le_integral_abs
  have hab (x : X) : |T.avg n f x - T.avg n g x| ≤ T.avg n d x := by
    unfold avg
    rw [← sub_div, ← sum_sub_distrib, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sq n).card)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  have hp : Integrable (fun x ↦ e g x + T.avg n d x) (μ : Measure X) :=
    (he hg).add (T.integrable_avg n hμ hd)
  change (∫ x, e f x ∂(μ : Measure X)) ≤ (∫ x, e g x ∂(μ : Measure X)) + 2 * m
  calc
    _ ≤ ∫ x, e g x + T.avg n d x + m ∂(μ : Measure X) := by
      refine integral_mono (he hf) (hp.add (integrable_const m)) ?_
      intro x
      refine (abs_sub_le _ (T.avg n g x) _).trans ?_
      refine (add_le_add (hab x) ((abs_sub_le _ (∫ y, g y ∂(μ : Measure X)) _).trans
        (add_le_add (le_refl _) hm))).trans_eq ?_
      change T.avg n d x + (e g x + m) = e g x + T.avg n d x + m
      ring
    _ = _ := by
      rw [integral_add hp (integrable_const m), integral_add (he hg) (T.integrable_avg n hμ hd),
        T.integral_avg n hμ hd, integral_const, probReal_univ, one_smul]
      unfold m
      ring

/- Keep the law on `s` and redistribute the remaining mass according to `μ`.
This avoids normalization by a potentially small or even zero mass. -/
private def bias (μ : ProbabilityMeasure X) (s : Set X) (hs : MeasurableSet s) :
    ProbabilityMeasure X :=
  ⟨(μ : Measure X).restrict s + (μ : Measure X) sᶜ • (μ : Measure X), by
    rw [isProbabilityMeasure_iff, Measure.add_apply, Measure.restrict_apply_univ,
      Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, measure_add_measure_compl hs,
      measure_univ]⟩

omit [TopologicalSpace X] in
private theorem integral_bias (μ : ProbabilityMeasure X) {s : Set X} (hs : MeasurableSet s)
    {f : X → ℝ} (hf : Integrable f (μ : Measure X)) :
    (∫ x, f x ∂(bias μ s hs : Measure X)) = (∫ x in s, f x ∂(μ : Measure X)) +
      (μ : Measure X).real sᶜ * (∫ x, f x ∂(μ : Measure X)) := by
  change (∫ x, f x ∂((μ : Measure X).restrict s +
    (μ : Measure X) sᶜ • (μ : Measure X))) = _
  rw [integral_add_measure hf.integrableOn (hf.smul_measure (measure_ne_top _ _)),
    integral_smul_measure, smul_eq_mul, measureReal_def]

end Basic

variable [BorelSpace X] (T : Act X)

/-- Average the translates of an initial law over the square. -/
def boxLaw (n : ℕ) (ν : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨((sq n).card : ℝ≥0∞)⁻¹ • ∑ i ∈ sq n,
      (ν.map (T.cont i).measurable.aemeasurable : Measure X), by
    rw [isProbabilityMeasure_iff, Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (sq_card_pos n).ne')
      (ENNReal.natCast_ne_top _)⟩

variable [CompactSpace X]

private theorem integrable_cont (ν : ProbabilityMeasure X) {f : X → ℝ} (hf : Continuous f) :
    Integrable f (ν : Measure X) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

-- Split according to the sign of the deviation, so that the difference
-- of the two new expectations is exactly the mean absolute deviation.
private theorem exists_split (μ : ProbabilityMeasure X) {f : X → ℝ} (hf : Continuous f) :
    ∃ ν ξ : ProbabilityMeasure X, Mix (1/2) μ ν ξ ∧
      (∫ x, |f x - ∫ y, f y ∂(μ : Measure X)| ∂(μ : Measure X)) =
        (∫ x, f x ∂(ν : Measure X)) - ∫ x, f x ∂(ξ : Measure X) := by
  let m := ∫ y, f y ∂(μ : Measure X)
  let s := {x | m ≤ f x}
  have hs : MeasurableSet s := measurableSet_le measurable_const hf.measurable
  refine ⟨bias μ s hs, bias μ sᶜ hs.compl, ?_, ?_⟩
  · intro g
    have hg := integrable_cont μ g.continuous
    have h1 : (μ : Measure X).real s + (μ : Measure X).real sᶜ = 1 :=
      (measureReal_add_measureReal_compl hs).trans probReal_univ
    rw [integral_bias μ hs hg, integral_bias μ hs.compl hg, compl_compl]
    linear_combination -(1/2) * integral_add_compl hs hg -
      (1/2) * (∫ x, g x ∂(μ : Measure X)) * h1
  · have hi := integrable_cont μ hf
    have hc : Integrable (fun _ : X ↦ m) (μ : Measure X) := integrable_const m
    have hu : (∫ x in s, |f x - m| ∂(μ : Measure X)) =
        ∫ x in s, f x - m ∂(μ : Measure X) :=
      setIntegral_congr_fun hs fun _ hx ↦ abs_of_nonneg (sub_nonneg.mpr hx)
    have hv : (∫ x in sᶜ, |f x - m| ∂(μ : Measure X)) =
        ∫ x in sᶜ, m - f x ∂(μ : Measure X) :=
      setIntegral_congr_fun hs.compl fun x hx ↦ by
        have h : f x ≤ m := (not_le.mp (show ¬ m ≤ f x from hx)).le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [← integral_add_compl hs (f := fun x ↦ |f x - m|) (hi.sub hc).abs, hu, hv,
      integral_sub hi.integrableOn hc.integrableOn, integral_sub hc.integrableOn hi.integrableOn,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      integral_bias μ hs hi, integral_bias μ hs.compl hi, compl_compl]
    unfold m
    ring

private theorem integral_boxLaw_sum (n : ℕ) (ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    (∫ x, f x ∂(T.boxLaw n ν : Measure X)) =
      (∑ i ∈ sq n, ∫ x, f (T.shift i x) ∂(ν : Measure X)) / (sq n).card := by
  change (∫ x, f x ∂(((sq n).card : ℝ≥0∞)⁻¹ • ∑ i ∈ sq n,
    (ν.map (T.cont i).measurable.aemeasurable : Measure X))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure, div_eq_mul_inv, mul_comm]
  · congr 1
    exact sum_congr rfl fun i _ ↦
      integral_map (T.cont i).measurable.aemeasurable f.continuous.aestronglyMeasurable
  · exact fun _ _ ↦ integrable_cont _ f.continuous

/-- Duality of the box average of a law and the box average of a test. -/
theorem integral_boxLaw (n : ℕ) (ν : ProbabilityMeasure X) (f : C(X, ℝ)) :
    (∫ x, f x ∂(T.boxLaw n ν : Measure X)) = ∫ x, T.avg n f x ∂(ν : Measure X) := by
  unfold avg
  rw [T.integral_boxLaw_sum, integral_div,
    integral_finsetSum _ (f := fun i x ↦ f (T.shift i x))
      (fun i _ ↦ integrable_cont ν (f.continuous.comp (T.cont i)))]

variable [T2Space X] [SecondCountableTopology X]

/-- Invariance is a closed condition in the compact space of probability laws. -/
theorem compact_inv : IsCompact T.Inv := by
  have h : T.Inv = {μ : ProbabilityMeasure X | ∀ i,
      μ.map (T.cont i).measurable.aemeasurable = μ} := by
    ext μ
    exact ⟨fun hμ i ↦ ProbabilityMeasure.toMeasure_injective (hμ i).map_eq,
      fun hμ i ↦ ⟨(T.cont i).measurable, congrArg ProbabilityMeasure.toMeasure (hμ i)⟩⟩
  rw [h, Set.ofPred_forall]
  exact (isClosed_iInter fun i ↦
    isClosed_eq (ProbabilityMeasure.continuous_map (T.cont i)) continuous_id).isCompact

/-- Every limit of laws averaged over growing boxes is invariant, even if
we change the initial law at every step. -/
theorem boxLaw_limit_inv {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (ν : ℕ → ProbabilityMeasure X) {ξ : ProbabilityMeasure X}
    (h : Tendsto (fun n ↦ T.boxLaw n (ν n)) l (𝓝 ξ)) : ξ ∈ T.Inv := by
  intro j
  refine ⟨(T.cont j).measurable, ?_⟩
  suffices ξ.map (T.cont j).measurable.aemeasurable = ξ from
    congrArg ProbabilityMeasure.toMeasure this
  apply prob_eq_of_integrals_eq
  intro f
  rw [ProbabilityMeasure.toMeasure_map, integral_map (T.cont j).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  let g : C(X, ℝ) := ⟨fun x ↦ f (T.shift j x), f.continuous.comp (T.cont j)⟩
  apply sub_eq_zero.mp
  have hg := ((ProbabilityMeasure.continuous_integral_continuousMap g).tendsto ξ).comp h
  have hf := ((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto ξ).comp h
  refine tendsto_nhds_unique (hg.sub hf) ?_
  let u (n : ℕ) (i : Z) := ∫ x, f (T.shift i x) ∂(ν n : Measure X)
  have hu (n i) : |u n i| ≤ ‖f‖ := by
    simpa only [u, Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (ν n : Measure X))
        (f := fun x ↦ f (T.shift i x)) (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _))
  refine ((sq_shift_tendsto j hu).mono_left hl).congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, T.integral_boxLaw_sum]
  simp only [u, g, ContinuousMap.coe_mk, T.add]

/-- If an extreme invariant law is split differently at each radius,
averaging either component recovers the law in the limit. -/
theorem boxLaw_tendsto_of_mix {μ : ProbabilityMeasure X} (he : Extremal T.Inv μ)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) {ν ξ : ℕ → ProbabilityMeasure X}
    (hm : ∀ n, Mix t μ (ν n) (ξ n)) :
    Tendsto (fun n ↦ T.boxLaw n (ν n)) atTop (𝓝 μ) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let a (n : ℕ) := T.boxLaw n (ν n)
  let b (n : ℕ) := T.boxLaw n (ξ n)
  let α := (U.map a).lim
  let β := (U.map b).lim
  have ha : Tendsto a (↑U) (𝓝 α) := (U.map a).le_nhds_lim
  have hb : Tendsto b (↑U) (𝓝 β) := (U.map b).le_nhds_lim
  have hlim : Mix t μ α β := by
    intro f
    have h (n : ℕ) : (∫ x, f x ∂(μ : Measure X)) =
        t * (∫ x, f x ∂(a n : Measure X)) + (1 - t) * (∫ x, f x ∂(b n : Measure X)) := by
      unfold a b
      rw [T.integral_boxLaw, T.integral_boxLaw]
      exact (T.integral_avg n he.1 (integrable_cont μ f.continuous)).symm.trans
        (hm n ⟨_, T.continuous_avg n f.continuous⟩)
    have hc := ProbabilityMeasure.continuous_integral_continuousMap f
    refine tendsto_nhds_unique ?_ ((((hc.tendsto α).comp ha).const_mul t).add
      (((hc.tendsto β).comp hb).const_mul (1 - t)))
    exact tendsto_const_nhds.congr' (Eventually.of_forall h)
  have hα := (he.2 (T.boxLaw_limit_inv hU ν ha) (T.boxLaw_limit_inv hU ξ hb) ht ht' hlim).1
  exact hα ▸ ha

/-- Mean convergence under an extreme invariant law for continuous tests. -/
theorem avg_L1_continuous {μ : ProbabilityMeasure X} (he : Extremal T.Inv μ)
    {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ ∫ x, |T.avg n f x - ∫ y, f y ∂(μ : Measure X)| ∂(μ : Measure X))
      atTop (𝓝 0) := by
  choose ν ξ hm hd using (fun n ↦ exists_split μ (T.continuous_avg n hf))
  have hm' (n : ℕ) : Mix (1/2) μ (ξ n) (ν n) := by
    intro g
    rw [hm n g]
    ring
  let g : C(X, ℝ) := ⟨f, hf⟩
  have hc := (ProbabilityMeasure.continuous_integral_continuousMap g).tendsto μ
  have hν := T.boxLaw_tendsto_of_mix he (by norm_num) (by norm_num) hm
  have hξ := T.boxLaw_tendsto_of_mix he (by norm_num) (by norm_num) hm'
  have hdiff := (hc.comp hν).sub (hc.comp hξ)
  rw [sub_self] at hdiff
  refine hdiff.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, T.integral_boxLaw]
  have h := hd n
  rw [T.integral_avg n he.1 (integrable_cont μ hf)] at h
  exact h.symm

/-- For an extreme invariant probability law, square averages of an
integrable test converge in mean to its expectation. -/
theorem avg_L1 {μ : ProbabilityMeasure X} (he : Extremal T.Inv μ) {f : X → ℝ}
    (hf : Integrable f (μ : Measure X)) :
    Tendsto (fun n : ℕ => ∫ x, |T.avg n f x - ∫ y, f y ∂(μ : Measure X)| ∂(μ : Measure X))
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (integral_nonneg fun _ ↦ abs_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨g, hfg, hg⟩ := hf.exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 4 by positivity)
  simp only [Real.norm_eq_abs] at hfg
  have hc := T.avg_L1_continuous he g.continuous
  filter_upwards [hc.eventually_lt_const (show 0 < ε / 2 by positivity)] with n hn
  exact (T.avg_dev_bound n he.1 hf hg).trans_lt (by linarith only [hn, hfg])

end Act

end

end Four

/-
# Maximal inequality and pointwise convergence for square averages

Select disjoint squares by decreasing radius to prove a finite counting estimate.
Apply this estimate on orbits, then use invariance and convergence in mean to prove
almost everywhere convergence under an extreme invariant law.
-/

namespace Four

noncomputable section

open MeasureTheory Filter Topology Finset

/-- Lattice square centered at `i` of radius `n`. -/
def sqAt (i : Z) (n : ℕ) : Finset Z := (sq n).map (Equiv.addRight i).toEmbedding

theorem mem_sqAt {x i : Z} {n : ℕ} : x ∈ sqAt i n ↔ x - i ∈ sq n := by
  rw [sqAt, Finset.mem_map]
  change (∃ y ∈ sq n, y + i = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_right]
  · exact fun h ↦ ⟨x - i, h, sub_add_cancel _ _⟩

theorem sqAt_card (i : Z) (n : ℕ) : (sqAt i n).card = (sq n).card := card_map _

theorem sq_card_double_le (n : ℕ) : (sq (2*n)).card ≤ 4 * (sq n).card := by
  rw [sq_card, sq_card, show 4 = 2^2 by rfl, ← mul_pow]
  gcongr
  omega

theorem sqAt_subset_sq_double {i : Z} {n N : ℕ} (hi : i ∈ sq N) (hn : n ≤ N) :
    sqAt i n ⊆ sq (2*N) := by
  intro x hx
  simp only [mem_sqAt, sq, mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub] at hi hx ⊢
  omega

private theorem center_mem_double {i j : Z} {n m : ℕ} (hm : m ≤ n)
    (h : ¬ Disjoint (sqAt i n) (sqAt j m)) : j ∈ sqAt i (2*n) := by
  obtain ⟨x, hi, hj⟩ := not_disjoint_iff.mp h
  simp only [mem_sqAt, sq, mem_Icc, Prod.le_def, Prod.fst_sub, Prod.snd_sub] at hi hj ⊢
  omega

/-- Select disjoint squares whose doubles cover all the original centers. -/
theorem sq_disjoint_cover (s : Finset Z) (r : Z → ℕ) :
    ∃ t : Finset Z, t ⊆ s ∧ (t : Set Z).PairwiseDisjoint (fun i ↦ sqAt i (r i)) ∧
      s ⊆ t.biUnion (fun i ↦ sqAt i (2 * r i)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp⟩
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image r hs
    let u := s.filter fun j ↦ Disjoint (sqAt i (r i)) (sqAt j (r j))
    have hu : u ⊆ s := filter_subset _ _
    have hiu : i ∉ u := by
      have h0 : i ∈ sqAt i (r i) := by simp [mem_sqAt, sq, Prod.le_def]
      exact fun h ↦ disjoint_left.mp (mem_filter.mp h).2 h0 h0
    obtain ⟨t, ht, hd, hc⟩ := ih u ((ssubset_iff_of_subset hu).2 ⟨i, hi, hiu⟩)
    refine ⟨insert i t, insert_subset hi (ht.trans hu), ?_, ?_⟩
    · rw [coe_insert]
      exact hd.insert fun j hj _ ↦ (mem_filter.mp (ht hj)).2
    · intro j hj
      by_cases h : Disjoint (sqAt i (r i)) (sqAt j (r j))
      · obtain ⟨k, hk, hjk⟩ := mem_biUnion.mp (hc (mem_filter.mpr ⟨hj, h⟩))
        exact mem_biUnion.mpr ⟨k, mem_insert_of_mem hk, hjk⟩
      · exact mem_biUnion.mpr ⟨i, mem_insert_self _ _, center_mem_double (hmax j hj) h⟩

/-- Finite weak maximal estimate: a square about each center in `s` has
average at least `b` and is contained in `S`. -/
theorem sq_count_bound {s S : Finset Z} {g : Z → ℝ} (hg : ∀ j, 0 ≤ g j)
    {b : ℝ} (hb : 0 < b)
    (h : ∀ i ∈ s, ∃ n, sqAt i n ⊆ S ∧ b * (sq n).card ≤ ∑ j ∈ sqAt i n, g j) :
    b * s.card ≤ 4 * ∑ j ∈ S, g j := by
  choose! r hr ha using h
  obtain ⟨t, ht, hd, hc⟩ := sq_disjoint_cover s r
  have hs : t.biUnion (fun i ↦ sqAt i (r i)) ⊆ S := by
    intro j hj
    obtain ⟨i, hi, hji⟩ := mem_biUnion.mp hj
    exact hr i (ht hi) hji
  have hcard : s.card ≤ 4 * ∑ i ∈ t, (sq (r i)).card := by
    refine (card_le_card hc).trans (card_biUnion_le.trans ?_)
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ by rw [sqAt_card]; exact sq_card_double_le _
  calc
    b * s.card ≤ b * (4 * ∑ i ∈ t, ((sq (r i)).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hb.le
    _ = 4 * ∑ i ∈ t, b * (sq (r i)).card := by rw [← mul_sum, mul_left_comm]
    _ ≤ 4 * ∑ i ∈ t, ∑ j ∈ sqAt i (r i), g j := by
      gcongr with i hi
      exact ha i (ht hi)
    _ ≤ _ := by
      rw [← sum_biUnion hd]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs fun j _ _ ↦ hg j) (by norm_num)

namespace Act

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (T : Act X)

theorem measurable_avg (n : ℕ) {f : X → ℝ} (hf : Measurable f) : Measurable (T.avg n f) :=
  (Finset.measurable_fun_sum (sq n) fun i _ ↦ hf.comp (T.cont i).measurable).div_const _

/-- The maximal level set with a finite cutoff. -/
private def bad (N : ℕ) (f : X → ℝ) (b : ℝ) : Set X :=
  {x | ∃ n ≤ N, b < |T.avg n f x|}

private theorem measurableSet_bad (N : ℕ) {f : X → ℝ} (hm : Measurable f) (b : ℝ) :
    MeasurableSet (T.bad N f b) := by
  rw [bad, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n ↦ ?_
  by_cases hn : n ≤ N
  · simp only [hn, true_and]
    exact measurableSet_lt measurable_const (T.measurable_avg n hm).abs
  · simp [hn]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Count shifts in the level set on each orbit, testing only centers in `sq N`. -/
private theorem avg_bad_bound (N : ℕ) (f : X → ℝ) {b : ℝ} (hb : 0 < b) (x : X) :
    b * T.avg N ((T.bad N f b).indicator 1) x ≤
      16 * T.avg (2*N) (fun y ↦ |f y|) x := by
  classical
  let s := (sq N).filter fun i ↦ T.shift i x ∈ T.bad N f b
  let g (i : Z) := |f (T.shift i x)|
  have hg (i : Z) : 0 ≤ g i := abs_nonneg _
  have hc : b * s.card ≤ 4 * ∑ j ∈ sq (2*N), g j := by
    apply sq_count_bound hg hb
    intro i hi
    obtain ⟨hi', n, hn, hav⟩ := mem_filter.mp hi
    refine ⟨n, sqAt_subset_sq_double hi' hn, ?_⟩
    rw [sqAt, sum_map]
    change b * (sq n).card ≤ ∑ j ∈ sq n, |f (T.shift (j + i) x)|
    simp only [T.add]
    rw [avg, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (sq n).card),
      lt_div_iff₀ (Nat.cast_pos.mpr (sq_card_pos n))] at hav
    exact hav.le.trans (abs_sum_le_sum_abs _ _)
  have heq : (∑ i ∈ sq N, (T.bad N f b).indicator (1 : X → ℝ) (T.shift i x)) =
      (s.card : ℝ) := by
    simp only [Set.indicator_apply, Pi.one_apply, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, s]
  unfold avg
  rw [heq, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀
    (Nat.cast_pos.mpr (sq_card_pos N)) (Nat.cast_pos.mpr (sq_card_pos (2*N)))]
  calc
    _ ≤ (4 * ∑ j ∈ sq (2*N), g j) * (4 * (sq N).card) :=
      mul_le_mul hc (by exact_mod_cast sq_card_double_le N) (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (sum_nonneg fun j _ ↦ hg j))
    _ = _ := by unfold g; ring

/-- Weak `(1,1)` maximal estimate for the centered square averages of a lattice action. -/
theorem maximal_est {μ : ProbabilityMeasure X} (hμ : μ ∈ T.Inv) {f : X → ℝ}
    (hf : Integrable f (μ : Measure X)) (hm : Measurable f) {b : ℝ} (hb : 0 < b) :
    b * (μ : Measure X).real {x | ∃ n, b < |T.avg n f x|} ≤
      100 * ∫ x, |f x| ∂(μ : Measure X) := by
  have hmno : Monotone (fun N ↦ T.bad N f b) := by
    intro N M hNM x hx
    obtain ⟨n, hn, hav⟩ := hx
    exact ⟨n, hn.trans hNM, hav⟩
  have hu : (⋃ N, T.bad N f b) = {x | ∃ n, b < |T.avg n f x|} := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n, n, le_rfl, h⟩⟩
  rw [← hu]
  have hl := (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure X) _)).comp
    (tendsto_measure_iUnion_atTop hmno)
  refine le_of_tendsto (hl.const_mul b) (Eventually.of_forall fun N ↦ ?_)
  have hs := T.measurableSet_bad N hm b
  have hi : Integrable ((T.bad N f b).indicator (1 : X → ℝ)) (μ : Measure X) :=
    (integrable_const (1 : ℝ)).indicator hs
  have hp := integral_mono ((T.integrable_avg N hμ hi).const_mul b)
    ((T.integrable_avg (2*N) hμ hf.abs).const_mul 16) (T.avg_bad_bound N f hb)
  rw [integral_const_mul, integral_const_mul, T.integral_avg N hμ hi,
    T.integral_avg (2*N) hμ hf.abs, integral_indicator_one hs] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _))

section Smoothing

omit [MeasurableSpace X] [BorelSpace X]

private theorem avg_const (n : ℕ) (a : ℝ) (x : X) : T.avg n (fun _ ↦ a) x = a := by
  rw [avg, sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (sq_card_pos n)).ne'

private theorem avg_add (n : ℕ) (f g : X → ℝ) (x : X) :
    T.avg n (fun y ↦ f y + g y) x = T.avg n f x + T.avg n g x := by
  simp only [avg, sum_add_distrib, add_div]

private theorem avg_sub (n : ℕ) (f g : X → ℝ) (x : X) :
    T.avg n (fun y ↦ f y - g y) x = T.avg n f x - T.avg n g x := by
  simp only [avg, sum_sub_distrib, sub_div]

/-- For a bounded function, first averaging at any fixed radius changes the
large square averages by a term tending to zero at every point. -/
theorem avg_smooth_tendsto (K : ℕ) {g : X → ℝ} {B : ℝ} (hg : ∀ y, |g y| ≤ B) (x : X) :
    Tendsto (fun n ↦ T.avg n (T.avg K g) x - T.avg n g x) atTop (𝓝 0) := by
  have ht (j : Z) : Tendsto (fun n ↦ T.avg n (g ∘ T.shift j) x - T.avg n g x) atTop (𝓝 0) := by
    simpa only [avg, Function.comp_apply, T.add] using
      sq_shift_tendsto j (g := fun _ i ↦ g (T.shift i x)) (fun _ _ ↦ hg _)
  have hs := (tendsto_finsetSum (sq K) (a := fun _ ↦ (0 : ℝ))
    (f := fun j n ↦ T.avg n (g ∘ T.shift j) x - T.avg n g x) (fun j _ ↦ ht j)).div_const
      ((sq K).card : ℝ)
  rw [sum_const_zero, zero_div] at hs
  refine hs.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [sum_sub_distrib, sub_div, sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (sq_card_pos K)).ne']
  simp only [avg, Function.comp_apply, ← sum_div]
  rw [sum_comm, div_right_comm]

end Smoothing

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]

/-- The centered function is an arbitrarily small `L¹` error plus a function
whose averages tend to zero at every point. -/
private theorem exists_avg_error {μ : ProbabilityMeasure X} (he : Extremal T.Inv μ)
    {f : X → ℝ} (hf : Integrable f (μ : Measure X)) (hm : Measurable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : X → ℝ, Integrable e (μ : Measure X) ∧ Measurable e ∧
      (∫ x, |e x| ∂(μ : Measure X)) ≤ δ ∧ ∀ x,
        Tendsto (fun n ↦ T.avg n f x - (∫ y, f y ∂(μ : Measure X)) - T.avg n e x)
          atTop (𝓝 0) := by
  have hδ' : 0 < δ / 3 := by positivity
  obtain ⟨g, hfg, hg⟩ := hf.exists_boundedContinuous_integral_sub_le hδ'
  simp only [Real.norm_eq_abs] at hfg
  obtain ⟨K, hK⟩ := ((T.avg_L1 he hg).eventually_lt_const hδ').exists
  let c := ∫ y, f y ∂(μ : Measure X)
  let d := ∫ y, g y ∂(μ : Measure X)
  have hdc : |d - c| ≤ δ / 3 := by
    unfold c d
    rw [abs_sub_comm, ← integral_sub hf hg]
    exact abs_integral_le_integral_abs.trans hfg
  let e (x : X) := f x - g x + (T.avg K g x - d) + (d - c)
  have hi₁ := hf.sub hg
  have hi₂ := (T.integrable_avg K he.1 hg).sub (integrable_const d)
  have hi : Integrable e (μ : Measure X) := (hi₁.add hi₂).add (integrable_const _)
  have hgm : Measurable g := g.continuous.measurable
  refine ⟨e, hi, ((hm.sub hgm).add ((T.measurable_avg K hgm).sub measurable_const)).add
    measurable_const, ?_, ?_⟩
  · have hp := integral_mono hi.abs ((hi₁.abs.add hi₂.abs).add (integrable_const |d - c|))
      (fun x ↦ (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _))
    rw [integral_add' (hi₁.abs.add hi₂.abs) (integrable_const _), integral_add' hi₁.abs hi₂.abs,
      integral_const, probReal_univ, one_smul] at hp
    exact hp.trans ((add_le_add (add_le_add hfg hK.le) hdc).trans (by linarith))
  · intro x
    have hb (y : X) : |g y| ≤ ‖g‖ := by
      simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm y
    have hs := (T.avg_smooth_tendsto K hb x).neg
    rw [neg_zero] at hs
    refine hs.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [e]
    rw [T.avg_add, T.avg_add, T.avg_sub, T.avg_sub, T.avg_const, T.avg_const]
    unfold c
    ring

-- The set on which a fixed tolerance is violated arbitrarily late is null:
-- for every approximation it is contained in a maximal level set of the error.
private theorem ae_avg_eventually {μ : ProbabilityMeasure X} (he : Extremal T.Inv μ)
    {f : X → ℝ} (hf : Integrable f (μ : Measure X)) (hm : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(μ : Measure X), ∀ᶠ n in atTop,
      |T.avg n f x - ∫ y, f y ∂(μ : Measure X)| < ε := by
  let c := ∫ y, f y ∂(μ : Measure X)
  let E := {x | ¬∀ᶠ n in atTop, |T.avg n f x - c| < ε}
  have hε' : 0 < ε / 2 := by positivity
  rw [ae_iff, ← measureReal_eq_zero_iff]
  change (μ : Measure X).real E = 0
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) measureReal_nonneg
  obtain ⟨e, hi, hme, hL, ht⟩ := T.exists_avg_error he hf hm
    (show 0 < ε / 2 * δ / 100 by positivity)
  have hsub : E ⊆ {x | ∃ n, ε / 2 < |T.avg n e x|} := by
    intro x hx
    by_contra h
    apply hx
    filter_upwards [(Metric.tendsto_nhds.mp (ht x) _ hε')] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    have hu : |T.avg n e x| ≤ ε / 2 := le_of_not_gt fun h' ↦ h ⟨n, h'⟩
    have hab := abs_sub_le (T.avg n f x - c) (T.avg n e x) 0
    rw [sub_zero, sub_zero] at hab
    exact hab.trans_lt ((add_lt_add_of_lt_of_le hn hu).trans_eq (add_halves ε))
  apply le_of_mul_le_mul_left _ hε'
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε'.le).trans
    ((T.maximal_est he.1 hi hme hε').trans ?_)
  linarith only [hL]

/-- Pointwise ergodic theorem for centered square averages and an extreme
invariant probability law. -/
theorem avg_ae {μ : ProbabilityMeasure X} (he : Extremal T.Inv μ) {f : X → ℝ}
    (hf : Integrable f (μ : Measure X)) (hm : Measurable f) :
    ∀ᵐ x ∂(μ : Measure X), Tendsto (fun n => T.avg n f x) atTop
      (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  simp only [Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff, true_implies,
    Metric.mem_ball, Real.dist_eq]
  exact ae_all_iff.mpr fun _ ↦ T.ae_avg_eventually he hf hm (by positivity)

end Act

end

end Four

/-
# Extremality and factors

Almost sure convergence of the square averages of continuous tests to their
expectations characterizes extreme invariant laws. This gives preservation of
extremality under measurable equivariant factors.
-/

namespace Four.Act

noncomputable section

open MeasureTheory Filter Topology Finset

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

/-- Under an invariant law, a constant almost sure limit of the averages of a
continuous test must be its integral. -/
private theorem integral_eq_of_avg_ae (A : Act X) {ν : ProbabilityMeasure X} (hν : ν ∈ A.Inv)
    (f : C(X, ℝ)) {c : ℝ} (h : ∀ᵐ x ∂(ν : Measure X),
      Tendsto (fun n ↦ A.avg n f x) atTop (𝓝 c)) : (∫ x, f x ∂(ν : Measure X)) = c := by
  have hf : Integrable f (ν : Measure X) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb (n : ℕ) (x : X) : ‖A.avg n f x‖ ≤ ‖f‖ := by
    rw [avg, norm_div, Real.norm_eq_abs ((sq n).card : ℝ), abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ (Nat.cast_pos.mpr (sq_card_pos n))]
    refine (norm_sum_le_of_le _ (n := fun _ ↦ ‖f‖) (fun i _ ↦ f.norm_coe_le_norm _)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hl := tendsto_integral_of_dominated_convergence (F := fun n ↦ A.avg n f)
    (f := fun _ ↦ c) (μ := (ν : Measure X)) (fun _ ↦ ‖f‖)
    (fun n ↦ (A.integrable_avg n hν hf).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall (hb n)) h
  simp only [A.integral_avg _ hν hf, integral_const, probReal_univ, one_smul] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

variable [T2Space X] [SecondCountableTopology X]

/-- The converse to the pointwise ergodic theorem, using only continuous tests. -/
theorem extremal_of_avg (A : Act X) {μ : ProbabilityMeasure X} (hi : μ ∈ A.Inv)
    (h : ∀ f : C(X, ℝ), ∀ᵐ x ∂(μ : Measure X), Tendsto (fun n => A.avg n f x) atTop
      (𝓝 (∫ y, f y ∂(μ : Measure X)))) : Extremal A.Inv μ := by
  refine ⟨hi, ?_⟩
  intro ν ξ hν hξ t ht ht' hmix
  -- Both components of a strict mixture inherit every almost sure property.
  have split {P : X → Prop} (hP : ∀ᵐ x ∂(μ : Measure X), P x) :
      (∀ᵐ x ∂(ν : Measure X), P x) ∧ ∀ᵐ x ∂(ξ : Measure X), P x := by
    rwa [hmix.measure_eq ht ht', ae_add_measure_iff,
      Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr ht),
      Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr ht'))] at hP
  exact ⟨prob_eq_of_integrals_eq fun f ↦ A.integral_eq_of_avg_ae hν f (split (h f)).1,
    prob_eq_of_integrals_eq fun f ↦ A.integral_eq_of_avg_ae hξ f (split (h f)).2⟩

variable [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] [SecondCountableTopology Y]

/-- An equivariant measure-preserving map sends an extreme invariant law to an
extreme invariant law. The map need not be continuous. -/
theorem factor (A : Act X) (B : Act Y) {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (he : Extremal A.Inv μ) (p : X → Y) (hp : MeasurePreserving p (μ : Measure X) (ν : Measure Y))
    (heq : ∀ j x, p (A.shift j x) = B.shift j (p x)) : Extremal B.Inv ν := by
  have hi : ν ∈ B.Inv := by
    intro j
    refine ⟨(B.cont j).measurable, ?_⟩
    have hc : B.shift j ∘ p = p ∘ A.shift j := funext fun x ↦ (heq j x).symm
    calc
      Measure.map (B.shift j) (ν : Measure Y) =
          Measure.map (B.shift j) (Measure.map p (μ : Measure X)) := by rw [hp.map_eq]
      _ = Measure.map (p ∘ A.shift j) (μ : Measure X) := by
        rw [Measure.map_map (B.cont j).measurable hp.measurable, hc]
      _ = _ := (hp.comp (he.1 j)).map_eq
  apply B.extremal_of_avg hi
  intro f
  have hf : Integrable f (ν : Measure Y) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Pull the measurable convergence event and the expected value back to X.
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  refine (ae_map_iff hp.measurable.aemeasurable ?_).2 ?_
  · exact measurableSet_tendsto _ fun n ↦ B.measurable_avg n f.continuous.measurable
  · simpa only [avg, Function.comp_apply, heq] using
      A.avg_ae he (hp.integrable_comp_of_integrable hf) (f.continuous.measurable.comp hp.measurable)

end

end Four.Act
