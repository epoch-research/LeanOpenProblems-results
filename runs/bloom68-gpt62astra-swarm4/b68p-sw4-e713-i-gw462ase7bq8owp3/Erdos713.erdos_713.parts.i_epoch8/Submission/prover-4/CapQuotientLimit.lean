import Submission.CapBalls
import Submission.CapRound

/-! # Asymptotically dense quotients from exact cloud rounding

With vanishing variance, the complement of a set of density one carries
negligible degree mass on the `n * diam t n` scale. On that scale exact cloud
rounding transfers a lower edge ratio of `sqrt t` to a lower ratio of `1`.
-/

open Finset SimpleGraph Filter Topology
open scoped Classical
noncomputable section
namespace Cap713.QuotientLimit

open Cap713.Stats

variable {n m t : ℕ}

/-- The loss in oriented edges charged to the complement of `S`, normalized
by `n * diam t n`. This does not require a uniform upper bound on the degrees. -/
theorem complement_degree_bound (hn : 0 < n) (ht : 0 < t) (G : Graph n) (S : Finset (Fin n)) :
    2 * (∑ x ∈ Sᶜ, (G.degree x : ℝ)) / ((n : ℝ) * diam t n) ≤
      varDeg t G / t + 3 * (1 - (S.card : ℝ) / n) := by
  let D := diam t n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hD : 0 < D := Real.sqrt_pos.mpr (mul_pos ht' hn')
  have hDsq : D^2 = (t : ℝ) * n := Real.sq_sqrt (mul_pos ht' hn').le
  have hcard : ((Sᶜ.card : ℕ) : ℝ) = (n : ℝ) - S.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using card_le_univ S)]
  have hv : (∑ x ∈ Sᶜ, ((G.degree x : ℝ) - D)^2) ≤ (n : ℝ)^2 * varDeg t G := calc
    _ ≤ ∑ x, ((G.degree x : ℝ) - D)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
    _ = _ := by rw [varDeg, mul_div_cancel₀ _ (by positivity)]
  have hpoint (x : Fin n) : (2 * (G.degree x : ℝ)) * D ≤ ((G.degree x : ℝ) - D)^2 + 3 * D^2 := by
    nlinarith only [sq_nonneg ((G.degree x : ℝ) - 2*D)]
  have h := sum_le_sum (s := Sᶜ) fun x _ ↦ hpoint x
  simp only [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, hcard] at h
  calc
    _ = ((2 * ∑ x ∈ Sᶜ, (G.degree x : ℝ)) * D) / ((n : ℝ) * D^2) := by
      change _ / ((n : ℝ) * D) = _
      field_simp
    _ ≤ ((n : ℝ)^2 * varDeg t G + ((n : ℝ) - S.card) * (3 * D^2)) / ((n : ℝ) * D^2) :=
      div_le_div_of_nonneg_right (by linarith only [h, hv]) (by positivity)
    _ = _ := by rw [hDsq]; field_simp

private lemma three_halves (k : ℕ) : (k : ℝ)^(3/2 : ℝ) = (k : ℝ) * Real.sqrt k := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg k) (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

-- Since m*t ≤ n, the coefficient on the quotient edge ratio after dividing
-- the rounding inequality by n*D is at most one (with no asymptotic slack).
private lemma quotient_scale_le (hmn : m*t ≤ n) :
    (t : ℝ)^2 * ((m : ℝ) * Real.sqrt m) ≤ (n : ℝ) * diam t n := by
  have h : (m : ℝ) * t ≤ n := by exact_mod_cast hmn
  have hs : (t : ℝ) * Real.sqrt m ≤ diam t n := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t)]
  calc
    _ = ((m : ℝ) * t) * ((t : ℝ) * Real.sqrt m) := by ring
    _ ≤ _ := mul_le_mul h hs (by positivity) (Nat.cast_nonneg _)

private lemma ratio_bound (hn : 0 < n) (hm : 0 < m) (ht : 0 < t) (G : Graph n) (Y : Graph m)
    (S : Finset (Fin n)) {ρ : ℝ} (hmn : m*t ≤ n)
    (he : 2 * (G.edgeFinset.card : ℝ) ≤ 2 * (t : ℝ)^2 * Y.edgeFinset.card +
      2 * (t : ℝ)^2 * ρ * n * diam t n + 2 * ∑ x ∈ Sᶜ, (G.degree x : ℝ)) :
    edgeRatio G / Real.sqrt t ≤ edgeRatio Y +
      (2 * (t : ℝ)^2 * ρ + (varDeg t G / t + 3 * (1 - (S.card : ℝ) / n))) := by
  have hD : 0 < diam t n := Real.sqrt_pos.mpr (by positivity)
  have hND : 0 < (n : ℝ) * diam t n := by positivity
  have hG : edgeRatio G / Real.sqrt t = 2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) * diam t n) := by
    rw [edgeRatio, three_halves, div_div, Stats.diam, Real.sqrt_mul (Nat.cast_nonneg t)]
    congr 1; ring
  have hY : 2 * (t : ℝ)^2 * Y.edgeFinset.card / ((n : ℝ) * diam t n) ≤ edgeRatio Y := by
    apply (div_le_iff₀ hND).2
    calc
      _ = edgeRatio Y * ((t : ℝ)^2 * ((m : ℝ) * Real.sqrt m)) := by
        rw [edgeRatio, three_halves]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (quotient_scale_le hmn) (by unfold edgeRatio; positivity)
  have hcell : 2 * (t : ℝ)^2 * ρ * n * diam t n / ((n : ℝ) * diam t n) = 2 * (t : ℝ)^2 * ρ := by
    rw [mul_assoc, mul_div_cancel_right₀ _ hND.ne']
  have h := div_le_div_of_nonneg_right he hND.le
  rw [add_div, add_div, hcell] at h
  rw [hG]
  linarith only [h, hY, complement_degree_bound hn ht G S]

/-- Along any filter, at near-peak oriented edge ratio and vanishing cloud
statistics, there are literal `t`-fold blowup subgraphs on a `1-o(1)` fraction
of the vertices. Their quotients have lower asymptotic edge ratio at least `1`. -/
theorem exists_quotient_tendsto {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (ht : 0 < t) (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (hvar : Tendsto (fun i ↦ varDeg t (G i)) F (𝓝 0))
    (hwd : Tendsto (fun i ↦ wd (G i) (· ≠ t)) F (𝓝 0))
    (hdist : Tendsto (fun i ↦ distMass t (G i)) F (𝓝 0))
    (hpeak : ∀ c < Real.sqrt t, ∀ᶠ i in F, c ≤ edgeRatio (G i)) :
    ∃ (m : ι → ℕ) (Y : (i : ι) → Graph (m i)) (f : (i : ι) → Fin (m i) × Fin t ↪ Fin (N i)),
      (∀ i x y, (Y i).Adj x y → ∀ a b, (G i).Adj (f i (x,a)) (f i (y,b))) ∧
      Tendsto m F atTop ∧ Tendsto (fun i ↦ (m i : ℝ) * t / N i) F (𝓝 1) ∧
      ∀ c < (1 : ℝ), ∀ᶠ i in F, c ≤ edgeRatio (Y i) := by
  obtain ⟨ρ, S, hρ, hρlim, hS, hsmall, hlarge⟩ :=
    Balls.exists_exact_balls_tendsto ht G hn hvar hwd hdist
  choose m Y f hfull _hcover hmn hSm _hrows he using fun i ↦
    Round.exact_cloud_rounding ht (G i) (S i) (hρ i).le (hsmall i) (hlarge i)
  have hfill : Tendsto (fun i ↦ (m i : ℝ) * t / N i) F (𝓝 1) := by
    refine hS.squeeze' tendsto_const_nhds (.of_forall fun i ↦ ?_) ?_
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hSm i) (Nat.cast_nonneg _)
    · filter_upwards [hn.eventually_gt_atTop 0] with i hi
      exact (div_le_one (by positivity)).2 (by exact_mod_cast hmn i)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hmN : Tendsto (fun i ↦ (m i : ℝ) / N i) F (𝓝 (1 / (t : ℝ))) := by
    apply (hfill.div_const (t : ℝ)).congr
    intro i
    rw [div_right_comm, mul_div_cancel_right₀ _ ht'.ne']
  have hnR : Tendsto (fun i ↦ (N i : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have hm : Tendsto m F atTop := tendsto_natCast_atTop_iff.mp (hnR.num (by positivity) hmN)
  let E i := 2 * (t : ℝ)^2 * ρ i + (varDeg t (G i) / t + 3 * (1 - ((S i).card : ℝ) / N i))
  have hE : Tendsto E F (𝓝 0) := by
    simpa only [sub_self, mul_zero, zero_div, add_zero] using
      (hρlim.const_mul (2 * (t : ℝ)^2)).add ((hvar.div_const (t : ℝ)).add ((hS.const_sub 1).const_mul 3))
  refine ⟨m, Y, f, fun i x y ↦ (hfull i x y).mp, hm, hfill, ?_⟩
  intro c hc
  obtain ⟨b, hcb, hb⟩ := exists_between hc
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht'
  have hp := hpeak (b * Real.sqrt t) (by simpa using mul_lt_mul_of_pos_right hb hst)
  filter_upwards [hp, hE.eventually_le_const (sub_pos.mpr hcb), hn.eventually_gt_atTop 0,
    hm.eventually_gt_atTop 0] with i hi hei hni hmi
  have hb' := (le_div_iff₀ hst).2 hi
  have h : edgeRatio (G i) / Real.sqrt t ≤ edgeRatio (Y i) + E i :=
    ratio_bound hni hmi ht (G i) (Y i) (S i) (hmn i) (he i)
  linarith only [hb', h, hei]

end Cap713.QuotientLimit

#print axioms Cap713.QuotientLimit.complement_degree_bound
#print axioms Cap713.QuotientLimit.exists_quotient_tendsto
