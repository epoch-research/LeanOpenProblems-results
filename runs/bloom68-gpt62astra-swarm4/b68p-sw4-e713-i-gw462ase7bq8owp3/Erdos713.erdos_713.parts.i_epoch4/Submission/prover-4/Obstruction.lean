import Submission.Encoding

/-! # Conditional peak–valley obstruction for the graph `E713.J`

At the scale `n * sqrt n`, a finite positive subsequential density limit determines
both parameters of any pure-power equivalent. The valley sizes are chosen so that
`sqrt (v i / 8)` lies midway, on a logarithmic scale, between consecutive powers of two.
The graph-theoretic peak and valley estimates are hypotheses, not asserted here.
-/

open Filter
open scoped Topology

namespace E713.Obstruction

noncomputable section

/-- The (unnormalized) growth scale. -/
def rate (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt (n : ℝ)

/-- Twice the edge count, normalized by the growth scale. -/
def dens (f : ℕ → ℕ) (n : ℕ) : ℝ := (2 : ℝ) * (f n : ℝ) / rate n

/-- Valley sizes: eight times an odd power of two. -/
def v (i : ℕ) : ℕ := 8 * 2 ^ (2 * i + 1)

theorem tendsto_v_atTop : Tendsto v atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun i ↦ ?_) tendsto_id
  change i ≤ 8 * 2 ^ (2 * i + 1)
  have h := (2 * i + 1).lt_two_pow_self
  omega

theorem rate_eq_rpow (n : ℕ) : rate n = (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
    Real.rpow_one, rate, Real.sqrt_eq_rpow]

/-- Normalizing a candidate power law shifts the exponent by `3/2`. -/
private theorem dens_isEquivalent {f : ℕ → ℕ} {α c : ℝ}
    (he : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (f n : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α)) :
    Asymptotics.IsEquivalent atTop (dens f)
      (fun n : ℕ ↦ (2 * c) * (n : ℝ) ^ (α - 3 / 2)) := by
  have e := ((Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ))).mul he).div
    (Asymptotics.IsEquivalent.refl (u := rate))
  apply e.congr_right
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change 2 * (c * (n : ℝ) ^ α) / rate n = _
  rw [rate_eq_rpow, Real.rpow_sub (Nat.cast_pos.mpr hn)]
  ring

/-- Any positive, finite density limit along sizes tending to infinity forces the
exponent to be `3/2` and the normalized leading coefficient to equal that limit. -/
theorem power_parameters_of_peak {f s : ℕ → ℕ} {α c L : ℝ}
    (hs : Tendsto s atTop atTop) (hL : 0 < L)
    (hpeak : Tendsto (dens f ∘ s) atTop (𝓝 L)) (hc : 0 < c)
    (he : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (f n : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α)) :
    α = 3 / 2 ∧ 2 * c = L := by
  have hm : Tendsto (fun i ↦ (2 * c) * (s i : ℝ) ^ (α - 3 / 2)) atTop (𝓝 L) :=
    ((dens_isEquivalent he).comp_tendsto hs).tendsto_nhds hpeak
  have hs' : Tendsto (fun i ↦ (s i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hs
  have hα : α = 3 / 2 := by
    rcases lt_trichotomy α (3 / 2) with hlt | heq | hgt
    · have hz : Tendsto (fun i ↦ (2 * c) * (s i : ℝ) ^ (α - 3 / 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, neg_sub, mul_zero] using
          (((tendsto_rpow_neg_atTop (sub_pos.mpr hlt)).comp hs').const_mul (2 * c))
      exact (hL.ne' (tendsto_nhds_unique hm hz)).elim
    · exact heq
    · have ht : Tendsto (fun i ↦ (2 * c) * (s i : ℝ) ^ (α - 3 / 2)) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) ((tendsto_rpow_atTop (sub_pos.mpr hgt)).comp hs')
      exact (not_tendsto_atTop_of_tendsto_nhds hm ht).elim
  have hconst : Tendsto (fun _ : ℕ ↦ 2 * c) atTop (𝓝 L) := by simpa [hα] using hm
  exact ⟨hα, tendsto_nhds_unique tendsto_const_nhds hconst⟩

/-- A peak at `sqrt 8` and failure to have that same limit on the valley sizes rule
out *all* real exponents, not just exponents in `[1, 2)`. -/
theorem not_exists_power_of_peak_valley (f : ℕ → ℕ)
    (hpeak : ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (dens f ∘ s) atTop (𝓝 (Real.sqrt 8)))
    (hvalley : ¬ Tendsto (dens f ∘ v) atTop (𝓝 (Real.sqrt 8))) :
    ¬ ∃ α c : ℝ, 0 < c ∧ Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (f n : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α) := by
  rintro ⟨α, c, hc, he⟩
  obtain ⟨s, hs, hp⟩ := hpeak
  obtain ⟨hα, hcoeff⟩ := power_parameters_of_peak hs (by positivity) hp hc he
  apply hvalley
  refine Tendsto.comp ?_ tendsto_v_atTop
  apply (dens_isEquivalent he).tendsto_nhds_iff.mpr
  simp only [hα, sub_self, Real.rpow_zero, mul_one, hcoeff]
  exact tendsto_const_nhds

/-- The valley scale is `sqrt 2` times the lower of the two adjacent powers of two. -/
theorem sqrt_v_div_eight (i : ℕ) :
    Real.sqrt ((v i : ℝ) / 8) = Real.sqrt 2 * (2 : ℝ) ^ i := by
  have hv : (v i : ℝ) / 8 = (2 : ℝ) * ((2 : ℝ) ^ i) ^ 2 := by
    simp only [v, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, two_mul i, pow_succ, pow_add]
    ring
  rw [hv, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]

/-- Every power of two misses the valley scale by a fixed relative error, independent
of *both* the valley index and the chosen exponent. -/
theorem valley_pow_gap (i k : ℕ) :
    (1 : ℝ) / 4 ≤ |Real.sqrt ((v i : ℝ) / 8) / (2 : ℝ) ^ k - 1| := by
  rw [sqrt_v_div_eight]
  by_cases hki : k ≤ i
  · have hk : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ i := pow_le_pow_right₀ (by norm_num) hki
    have hs : (5 : ℝ) / 4 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h : (5 : ℝ) / 4 ≤ Real.sqrt 2 * (2 : ℝ) ^ i / (2 : ℝ) ^ k :=
      (le_div_iff₀ (by positivity)).mpr (mul_le_mul hs hk (by positivity) (by positivity))
    linarith [le_abs_self (Real.sqrt 2 * (2 : ℝ) ^ i / (2 : ℝ) ^ k - 1)]
  · have hk : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hk
    have hs : Real.sqrt 2 ≤ (3 : ℝ) / 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have h : Real.sqrt 2 * (2 : ℝ) ^ i / (2 : ℝ) ^ k ≤ (3 : ℝ) / 4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      calc
        Real.sqrt 2 * (2 : ℝ) ^ i ≤ (3 / 2) * (2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right hs (by positivity)
        _ = (3 / 4) * ((2 : ℝ) ^ i * 2) := by ring
        _ ≤ (3 / 4) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hk (by norm_num)
    linarith [neg_le_abs (Real.sqrt 2 * (2 : ℝ) ^ i / (2 : ℝ) ^ k - 1)]

/-- In particular, the rigidity conclusion that the valley scales are asymptotically
powers of two (up to a factor tending to one) is impossible. -/
theorem not_exists_pow_approx_valley :
    ¬ ∃ a : ℕ → ℕ, Tendsto (fun i ↦ Real.sqrt ((v i : ℝ) / 8) / (2 : ℝ) ^ (a i))
      atTop (𝓝 1) := by
  rintro ⟨a, h⟩
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp h ((1 : ℝ) / 4) (by norm_num)).exists
  rw [Real.dist_eq] at hi
  exact (not_lt_of_ge (valley_pow_gap i (a i))) hi

open SimpleGraph

open scoped Classical in
/-- Two distinct edges at the hub of the first old line suffice for the edge hypothesis. -/
theorem two_le_J_edgeFinset_card : 2 ≤ J.edgeFinset.card := by
  let r : Rt := .inl 0
  let x : JV := .inl (.hub r)
  let y : JV := .inr (.old 0)
  let z : JV := .inr (.bookB r 0)
  apply (Finset.one_lt_card (s := J.edgeFinset)).mpr
  refine ⟨s(x, y), ?_, s(x, z), ?_, ?_⟩
  · rw [mem_edgeFinset, mem_edgeSet]
    exact (rfl : rootLine r = .old 0)
  · rw [mem_edgeFinset, mem_edgeSet]
    exact (rfl : r = r)
  · simp [x, y, z]

-- Local notation only: exported declarations state the literal universal negation,
-- without importing Spec or referring to its theorem.
set_option quotPrecheck false in
local notation "SpecNegation" => ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)),
  G.IsBipartite → 2 ≤ G.edgeFinset.card → ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
    Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ) ^ α))

open scoped Classical in
/-- Transfer the absence of an allowed equivalent for `J` to the negation of the
specification, relabeling `J` on `Fin (Fintype.card JV)`. -/
theorem spec_negation_of_no_power_Ico
    (hJ : ¬ ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n J : ℝ))
        (fun n : ℕ ↦ c * (n : ℝ) ^ α)) : SpecNegation := by
  intro hall
  let J' : SimpleGraph (Fin (Fintype.card JV)) := J.overFin rfl
  let e : J ≃g J' := J.overFinIso rfl
  have hb : J'.IsBipartite := Colorable.of_hom e.symm.toHom (biGraph_bipartite incJ)
  have hcard : 2 ≤ J'.edgeFinset.card := e.card_edgeFinset_eq ▸ two_le_J_edgeFinset_card
  obtain ⟨α, c, hα, hc, he⟩ := hall _ J' hb hcard
  apply hJ
  refine ⟨α, c, hα, hc, ?_⟩
  simpa only [extremalNumber_congr_right e] using he

open scoped Classical in
/-- The bridge in the unrestricted-exponent form supplied by `not_exists_power_of_peak_valley`. -/
theorem spec_negation_of_no_power
    (hJ : ¬ ∃ α c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n J : ℝ))
        (fun n : ℕ ↦ c * (n : ℝ) ^ α)) : SpecNegation :=
  spec_negation_of_no_power_Ico fun ⟨α, c, _, hc, he⟩ ↦ hJ ⟨α, c, hc, he⟩

open scoped Classical in
/-- Conditional end-to-end interface: it remains to give a peak sequence and show
that attaining that same limit along `v` would force asymptotic powers of two. -/
theorem spec_negation_of_peak_rigidity
    (hpeak : ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (dens (fun n ↦ extremalNumber n J) ∘ s) atTop (𝓝 (Real.sqrt 8)))
    (hrigid : Tendsto (dens (fun n ↦ extremalNumber n J) ∘ v) atTop (𝓝 (Real.sqrt 8)) →
      ∃ a : ℕ → ℕ, Tendsto (fun i ↦ Real.sqrt ((v i : ℝ) / 8) / (2 : ℝ) ^ (a i))
        atTop (𝓝 1)) : SpecNegation :=
  spec_negation_of_no_power (not_exists_power_of_peak_valley _ hpeak
    (fun h ↦ not_exists_pow_approx_valley (hrigid h)))

end

end E713.Obstruction
