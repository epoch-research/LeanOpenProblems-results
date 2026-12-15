import FormalConjecturesUtil

/-!
# Measure Reduction for the Disproof of Erdős Problem 120

This module reduces the existence of an infinite set `X ⊆ ℝ` that can be affinely placed inside
every measurable subset `E ⊆ ℝ` of positive Lebesgue measure to a finite dyadic pixel survival
statement at scales `M n`.
-/

open Set MeasureTheory
open scoped ENNReal NNReal

namespace Erdos120Disproof

/-- Any subset `s ⊆ ℝ` can be covered by a sequence of nonempty open intervals `(c r, d r)`
whose total length exceeds `volume s` by at most `ε`. -/
private lemma exists_seq_Ioo_cover (s : Set ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c d : ℕ → ℝ, (∀ r, c r < d r) ∧ s ⊆ ⋃ r, Ioo (c r) (d r) ∧
      ∑' r, ENNReal.ofReal (d r - c r) ≤ volume s + ENNReal.ofReal ε := by
  by_cases hs_top : volume s = ⊤
  · refine ⟨fun r ↦ -(r : ℝ) - 1, fun r ↦ (r : ℝ) + 1, fun r ↦ ?_, fun x _ ↦ ?_, ?_⟩
    · have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      linarith
    · refine mem_iUnion.mpr ⟨⌈|x|⌉₊, ?_⟩
      have h1 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
      have h2 : -(⌈|x|⌉₊ : ℝ) ≤ x ∧ x ≤ (⌈|x|⌉₊ : ℝ) := abs_le.mp h1
      exact ⟨by linarith, by linarith⟩
    · simp [hs_top]
  · let η : ℝ≥0∞ := ENNReal.ofReal (ε / 3)
    have hη_pos : 0 < η := ENNReal.ofReal_pos.mpr (by linarith)
    have hη_ne_zero : η ≠ 0 := hη_pos.ne'
    have hη_ne_top : η ≠ ⊤ := ENNReal.ofReal_ne_top
    have hlt : volume s < volume s + η := ENNReal.lt_add_right hs_top hη_ne_zero
    have hvol_eq : volume s =
        ⨅ (t : ℕ → Set ℝ) (_ : s ⊆ ⋃ r, t r), ∑' r, StieltjesFunction.id.length (t r) := by
      rw [Real.volume_val, StieltjesFunction.measure]
      change OuterMeasure.ofFunction StieltjesFunction.id.length
        StieltjesFunction.id.length_empty s = _
      rw [OuterMeasure.ofFunction_apply]
    rw [hvol_eq] at hlt
    simp only [iInf_lt_iff] at hlt
    rcases hlt with ⟨t, hst, ht_sum⟩
    rw [← hvol_eq] at ht_sum
    rcases ENNReal.exists_pos_sum_of_countable hη_ne_zero ℕ with ⟨δ, hδ_pos, hδ_sum⟩
    have hex : ∀ r : ℕ, ∃ p : ℝ × ℝ, t r ⊆ Ioc p.1 p.2 ∧
        ENNReal.ofReal (p.2 - p.1) < StieltjesFunction.id.length (t r) + (δ r : ℝ≥0∞) := by
      intro r
      have htr_lt : StieltjesFunction.id.length (t r) < volume s + η :=
        lt_of_le_of_lt (ENNReal.le_tsum r) ht_sum
      have hsum_ne_top : volume s + η ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hs_top, hη_ne_top⟩
      have htr_ne_top : StieltjesFunction.id.length (t r) ≠ ⊤ :=
        ne_top_of_le_ne_top hsum_ne_top htr_lt.le
      have hl : StieltjesFunction.id.length (t r) <
          StieltjesFunction.id.length (t r) + (δ r : ℝ≥0∞) :=
        ENNReal.lt_add_right htr_ne_top (ENNReal.coe_pos.mpr (hδ_pos r)).ne'
      conv at hl =>
        lhs
        rw [StieltjesFunction.length_eq]
      simp only [iInf_lt_iff, StieltjesFunction.id_apply, id_eq] at hl
      rcases hl with ⟨a, b, hab, hlen⟩
      refine ⟨(a, b), fun x hx ↦ hab ⟨hx, ?_⟩, hlen⟩
      intro hbot
      have hle : x - 1 < x := by linarith
      exact not_le_of_gt hle (hbot (x - 1))
    choose p hp_sub hp_len using hex
    let c : ℕ → ℝ := fun r ↦ (p r).1
    let d : ℕ → ℝ := fun r ↦ max (p r).1 (p r).2 + (δ r : ℝ)
    refine ⟨c, d, fun r ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · have h1 : (p r).1 ≤ max (p r).1 (p r).2 := le_max_left _ _
      have h2 : (0 : ℝ) < (δ r : ℝ) := NNReal.coe_pos.mpr (hδ_pos r)
      dsimp only [c, d]
      linarith
    · rcases mem_iUnion.mp (hst hx) with ⟨r, hxr⟩
      have hmem := hp_sub r hxr
      refine mem_iUnion.mpr ⟨r, hmem.1, ?_⟩
      have h1 : (p r).2 ≤ max (p r).1 (p r).2 := le_max_right _ _
      have h2 : (0 : ℝ) < (δ r : ℝ) := NNReal.coe_pos.mpr (hδ_pos r)
      dsimp only [d]
      linarith [hmem.2]
    · have hterm : ∀ r : ℕ, ENNReal.ofReal (d r - c r) ≤
          StieltjesFunction.id.length (t r) + (δ r : ℝ≥0∞) + (δ r : ℝ≥0∞) := by
        intro r
        have h_eq : d r - c r = (max (p r).1 (p r).2 - (p r).1) + (δ r : ℝ) := by
          dsimp only [c, d]; ring
        have h_nonneg1 : 0 ≤ max (p r).1 (p r).2 - (p r).1 :=
          sub_nonneg.mpr (le_max_left _ _)
        have h_nonneg2 : (0 : ℝ) ≤ (δ r : ℝ) := (δ r).coe_nonneg
        have h_max_ofReal : ENNReal.ofReal (max (p r).1 (p r).2 - (p r).1) =
            ENNReal.ofReal ((p r).2 - (p r).1) := by
          rcases le_or_gt (p r).1 (p r).2 with hle | hgt
          · rw [max_eq_right hle]
          · rw [max_eq_left hgt.le, sub_self, ENNReal.ofReal_zero,
              ENNReal.ofReal_eq_zero.mpr (by linarith)]
        rw [h_eq, ENNReal.ofReal_add h_nonneg1 h_nonneg2, h_max_ofReal, ENNReal.ofReal_coe_nnreal]
        exact add_le_add (hp_len r).le le_rfl
      calc
        ∑' r, ENNReal.ofReal (d r - c r)
          ≤ ∑' r, (StieltjesFunction.id.length (t r) + (δ r : ℝ≥0∞) + (δ r : ℝ≥0∞)) :=
            ENNReal.tsum_le_tsum hterm
        _ = (∑' r, StieltjesFunction.id.length (t r)) + (∑' r, (δ r : ℝ≥0∞)) +
            (∑' r, (δ r : ℝ≥0∞)) := by
            rw [ENNReal.tsum_add, ENNReal.tsum_add]
        _ ≤ (volume s + η) + η + η :=
            add_le_add (add_le_add ht_sum.le hδ_sum.le) hδ_sum.le
        _ = volume s + (η + η + η) := by ac_rfl
        _ = volume s + ENNReal.ofReal ε := by
            congr 1
            dsimp only [η]
            have h3 : (0 : ℝ) ≤ ε / 3 := by linarith
            rw [← ENNReal.ofReal_add h3 h3, ← ENNReal.ofReal_add (by linarith) h3]
            ring_nf

/-- Outer-measure open-interval pigeonhole: for any measurable set `E` of positive measure and
`0 < η < 1`, there is a nonempty open interval `(u, v)` with
`volume (Ioo u v \ E) < ENNReal.ofReal η * volume (Ioo u v)`. -/
private lemma exists_Ioo_diff_lt {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_pos : 0 < volume E)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1) :
    ∃ u v : ℝ, u < v ∧ volume (Ioo u v \ E) < ENNReal.ofReal η * volume (Ioo u v) := by
  have hE_union : E = ⋃ N : ℕ, E ∩ Ioo (-(N : ℝ) - 1) ((N : ℝ) + 1) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Ioo]
    refine ⟨fun hx ↦ ⟨⌈|x|⌉₊, hx, ?_⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
    have h1 : |x| ≤ (⌈|x|⌉₊ : ℝ) := Nat.le_ceil |x|
    have h2 : -(⌈|x|⌉₊ : ℝ) ≤ x ∧ x ≤ (⌈|x|⌉₊ : ℝ) := abs_le.mp h1
    exact ⟨by linarith, by linarith⟩
  have h_exists_N : ∃ N : ℕ, 0 < volume (E ∩ Ioo (-(N : ℝ) - 1) ((N : ℝ) + 1)) := by
    by_contra! hall
    have hzero : ∀ N : ℕ, volume (E ∩ Ioo (-(N : ℝ) - 1) ((N : ℝ) + 1)) = 0 :=
      fun N ↦ nonpos_iff_eq_zero.mp (hall N)
    have hE_zero : volume E = 0 := by
      rw [hE_union]
      exact measure_iUnion_null hzero
    exact hE_pos.ne' hE_zero
  rcases h_exists_N with ⟨N, hE0_pos⟩
  set E₀ : Set ℝ := E ∩ Ioo (-(N : ℝ) - 1) ((N : ℝ) + 1)
  have hE0_lt_top : volume E₀ < ⊤ := by
    refine (measure_mono inter_subset_right).trans_lt ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hE0_ne_top : volume E₀ ≠ ⊤ := hE0_lt_top.ne
  let μ₀ : ℝ := (volume E₀).toReal
  have hμ₀_pos : 0 < μ₀ := ENNReal.toReal_pos hE0_pos.ne' hE0_ne_top
  have hvol_E₀ : volume E₀ = ENNReal.ofReal μ₀ := (ENNReal.ofReal_toReal hE0_ne_top).symm
  have hε_cov : 0 < (η / 2) * μ₀ := mul_pos (by linarith) hμ₀_pos
  rcases exists_seq_Ioo_cover E₀ hε_cov with ⟨c, d, hcd, hcov, hsum⟩
  by_contra! h_all
  have hinter_le : ∀ r : ℕ, volume (Ioo (c r) (d r) ∩ E₀) ≤
      ENNReal.ofReal (1 - η) * ENNReal.ofReal (d r - c r) := by
    intro r
    have hsub : Ioo (c r) (d r) ∩ E₀ ⊆ Ioo (c r) (d r) ∩ E :=
      inter_subset_inter_right _ inter_subset_left
    refine (measure_mono hsub).trans ?_
    have hpart : volume (Ioo (c r) (d r) ∩ E) + volume (Ioo (c r) (d r) \ E) =
        ENNReal.ofReal (d r - c r) := by
      rw [measure_inter_add_sdiff _ hE_meas, Real.volume_Ioo]
    have hsplit : ENNReal.ofReal (1 - η) * ENNReal.ofReal (d r - c r) +
        ENNReal.ofReal η * ENNReal.ofReal (d r - c r) = ENNReal.ofReal (d r - c r) := by
      rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hη_pos.le]
      have h1 : 1 - η + η = 1 := by ring
      rw [h1, ENNReal.ofReal_one, one_mul]
    have hdiff_ge : ENNReal.ofReal η * ENNReal.ofReal (d r - c r) ≤
        volume (Ioo (c r) (d r) \ E) := by
      simpa only [Real.volume_Ioo] using h_all (c r) (d r) (hcd r)
    by_contra! hgt
    have hdiff_ne_top : volume (Ioo (c r) (d r) \ E) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono sdiff_subset)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hlt_sum : ENNReal.ofReal (d r - c r) < ENNReal.ofReal (d r - c r) :=
      calc
        ENNReal.ofReal (d r - c r)
          = ENNReal.ofReal (1 - η) * ENNReal.ofReal (d r - c r) +
              ENNReal.ofReal η * ENNReal.ofReal (d r - c r) := hsplit.symm
        _ < volume (Ioo (c r) (d r) ∩ E) + volume (Ioo (c r) (d r) \ E) :=
            ENNReal.add_lt_add_of_lt_of_le
              (ne_top_of_le_ne_top hdiff_ne_top hdiff_ge) hgt hdiff_ge
        _ = ENNReal.ofReal (d r - c r) := hpart
    exact lt_irrefl _ hlt_sum
  have hE0_cov : E₀ ⊆ ⋃ r, Ioo (c r) (d r) ∩ E₀ := by
    intro x hx
    rcases mem_iUnion.mp (hcov hx) with ⟨r, hxr⟩
    exact mem_iUnion.mpr ⟨r, hxr, hx⟩
  have hchain : ENNReal.ofReal μ₀ ≤ ENNReal.ofReal ((1 - η) * (μ₀ + (η / 2) * μ₀)) :=
    calc
      ENNReal.ofReal μ₀ = volume E₀ := hvol_E₀.symm
      _ ≤ volume (⋃ r, Ioo (c r) (d r) ∩ E₀) := measure_mono hE0_cov
      _ ≤ ∑' r, volume (Ioo (c r) (d r) ∩ E₀) := measure_iUnion_le _
      _ ≤ ∑' r, ENNReal.ofReal (1 - η) * ENNReal.ofReal (d r - c r) :=
          ENNReal.tsum_le_tsum hinter_le
      _ = ENNReal.ofReal (1 - η) * ∑' r, ENNReal.ofReal (d r - c r) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (1 - η) * (volume E₀ + ENNReal.ofReal ((η / 2) * μ₀)) :=
          mul_le_mul_of_nonneg_left hsum zero_le
      _ = ENNReal.ofReal (1 - η) * (ENNReal.ofReal μ₀ + ENNReal.ofReal ((η / 2) * μ₀)) := by
          rw [hvol_E₀]
      _ = ENNReal.ofReal ((1 - η) * (μ₀ + (η / 2) * μ₀)) := by
          rw [← ENNReal.ofReal_add hμ₀_pos.le hε_cov.le,
            ← ENNReal.ofReal_mul (by linarith)]
  have hstrict_real : (1 - η) * (μ₀ + (η / 2) * μ₀) < μ₀ := by
    nlinarith [mul_pos hη_pos hμ₀_pos, sq_nonneg η]
  have hstrict : ENNReal.ofReal ((1 - η) * (μ₀ + (η / 2) * μ₀)) < ENNReal.ofReal μ₀ :=
    (ENNReal.ofReal_lt_ofReal_iff hμ₀_pos).mpr hstrict_real
  exact not_lt_of_ge hchain hstrict

/-- Count bound via Lebesgue measure monotonicity: for `0 < N` and `c₀ < d₀`, the number of
dyadic intervals `[i / N, (i + 1) / N)` (`i < N`) intersecting `(c₀, d₀)` is at most
`N * (d₀ - c₀) + 2`. -/
private lemma card_inter_Ioo_pixels_le (N : ℕ) (hN : 0 < N) {c₀ d₀ : ℝ} (hcd : c₀ < d₀)
    (T : Finset ℕ)
    (hT : ∀ i ∈ T, (Ico ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ∩ Ioo c₀ d₀).Nonempty) :
    (T.card : ℝ) ≤ (N : ℝ) * (d₀ - c₀) + 2 := by
  let NR : ℝ := (N : ℝ)
  have hNR_pos : 0 < NR := Nat.cast_pos.mpr hN
  have hNR_ne : NR ≠ 0 := hNR_pos.ne'
  let pixel : ℕ → Set ℝ := fun i ↦ Ico ((i : ℝ) / NR) (((i : ℝ) + 1) / NR)
  have hdisj : (T : Set ℕ).PairwiseDisjoint pixel := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      have hdiv : ((i : ℝ) + 1) / NR ≤ (j : ℝ) / NR :=
        div_le_div_of_nonneg_right hle hNR_pos.le
      linarith [hxi.2, hxj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      have hdiv : ((j : ℝ) + 1) / NR ≤ (i : ℝ) / NR :=
        div_le_div_of_nonneg_right hle hNR_pos.le
      linarith [hxj.2, hxi.1]
  have hsub : (⋃ i ∈ T, pixel i) ⊆ Ioo (c₀ - 1 / NR) (d₀ + 1 / NR) := by
    intro x hx
    simp only [mem_iUnion, exists_prop] at hx
    rcases hx with ⟨i, hiT, hxi⟩
    rcases hT i hiT with ⟨y, hy_pix, hy_oo⟩
    have hsplit : ((i : ℝ) + 1) / NR = (i : ℝ) / NR + 1 / NR := add_div _ _ _
    have hx1 : (i : ℝ) / NR ≤ x := hxi.1
    have hx2 : x < (i : ℝ) / NR + 1 / NR := by linarith [hxi.2, hsplit]
    have hy1 : (i : ℝ) / NR ≤ y := hy_pix.1
    have hy2 : y < (i : ℝ) / NR + 1 / NR := by linarith [hy_pix.2, hsplit]
    exact ⟨by linarith [hy_oo.1], by linarith [hy_oo.2]⟩
  have hvol_pixel : ∀ i : ℕ, volume (pixel i) = ENNReal.ofReal (1 / NR) := by
    intro i
    dsimp only [pixel]
    rw [Real.volume_Ico]
    congr 1
    ring
  have hmeas_le : ENNReal.ofReal ((T.card : ℝ) * (1 / NR)) ≤
      ENNReal.ofReal ((d₀ - c₀) + 2 / NR) := by
    have h1 : volume (⋃ i ∈ T, pixel i) = ENNReal.ofReal ((T.card : ℝ) * (1 / NR)) := by
      rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ico)]
      simp only [hvol_pixel, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have h2 : volume (Ioo (c₀ - 1 / NR) (d₀ + 1 / NR)) =
        ENNReal.ofReal ((d₀ - c₀) + 2 / NR) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [← h1, ← h2]
    exact measure_mono hsub
  have h_rhs_nonneg : 0 ≤ (d₀ - c₀) + 2 / NR := by
    have h1 : 0 ≤ d₀ - c₀ := sub_nonneg.mpr hcd.le
    have h2 : 0 ≤ 2 / NR := div_nonneg (by norm_num) hNR_pos.le
    linarith
  have hreal_le : (T.card : ℝ) * (1 / NR) ≤ (d₀ - c₀) + 2 / NR :=
    (ENNReal.ofReal_le_ofReal_iff h_rhs_nonneg).mp hmeas_le
  have hmul := mul_le_mul_of_nonneg_left hreal_le hNR_pos.le
  have hlhs : NR * ((T.card : ℝ) * (1 / NR)) = (T.card : ℝ) := by
    field_simp [hNR_ne]
  have hrhs : NR * ((d₀ - c₀) + 2 / NR) = NR * (d₀ - c₀) + 2 := by
    field_simp [hNR_ne]
  linarith

theorem disproof_of_finite_dyadic_survival
    (L : ℕ → ℕ) (hL_mono : StrictMono L) (hL8 : ∀ k ≥ 1, 8 ≤ L k)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1)
    (M : ℕ → ℕ) (hM_gt : ∀ n ≥ 1, L n + 8 ≤ M n)
    (hM_err : ∀ n ≥ (1 : ℕ), (4 * n : ℝ) < ε₀ * (2 ^ (M n) : ℝ))
    (h_surv : ∀ (n : ℕ), 1 ≤ n →
      ∀ (S : Finset ℕ), (∀ s ∈ S, s < 2 ^ (M n)) →
        (S.card : ℝ) < ε₀ * (2 ^ (M n) : ℝ) →
        ∃ B ∈ Finset.Ico (2 ^ (M n - 2)) (3 * 2 ^ (M n - 2)),
        ∃ A ∈ Finset.range (2 ^ (M n)),
          ∀ k ∈ Finset.Icc 1 n,
            B + 2 ^ (M n - L k) + A / 2 ^ (L k) ∉ S) :
    ∃ X : Set ℝ, X.Infinite ∧
      ∀ E : Set ℝ, MeasurableSet E → 0 < volume E →
        ∃ a b : ℝ, a ≠ 0 ∧ Set.image (fun x ↦ a * x + b) X ⊆ E := by
  let X : Set ℝ := Set.range (fun j : ℕ ↦ ((2 : ℝ) ^ (L (j + 1)))⁻¹)
  have hX_inf : X.Infinite := by
    refine Set.infinite_range_of_injective ?_
    intro i j hij
    have hpow : (2 : ℝ) ^ (L (i + 1)) = (2 : ℝ) ^ (L (j + 1)) := inv_inj.mp hij
    have hL_eq : L (i + 1) = L (j + 1) :=
      pow_right_injective₀ (by norm_num) (by norm_num) hpow
    exact Nat.succ.inj (hL_mono.injective hL_eq)
  refine ⟨X, hX_inf, ?_⟩
  intro E hE_meas hE_pos
  -- Step 3: Find an open interval `(u, v)` where `E` has relative complement `< ε₀ / 4`.
  have hε4_pos : 0 < ε₀ / 4 := by linarith
  have hε4_lt : ε₀ / 4 < 1 := by linarith
  rcases exists_Ioo_diff_lt hE_meas hE_pos hε4_pos hε4_lt with ⟨u, v, huv, huv_diff⟩
  -- Step 4: Rescale `(u, v)` affinely to `(0, 1)`.
  let δ : ℝ := v - u
  have hδ_pos : 0 < δ := sub_pos.mpr huv
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  let E' : Set ℝ := (fun y ↦ u + δ * y) ⁻¹' E
  have hpre_eq : Ioo 0 1 \ E' = (fun y ↦ δ * y) ⁻¹' ((fun z ↦ u + z) ⁻¹' (Ioo u v \ E)) := by
    ext y
    simp only [mem_sdiff, mem_Ioo, mem_preimage, E']
    constructor
    · rintro ⟨⟨hy0, hy1⟩, hyE⟩
      refine ⟨⟨?_, ?_⟩, hyE⟩
      · nlinarith
      · have hv : v = u + δ := by dsimp only [δ]; ring
        nlinarith
    · rintro ⟨⟨hy0, hy1⟩, hyE⟩
      refine ⟨⟨?_, ?_⟩, hyE⟩
      · nlinarith
      · have hv : v = u + δ := by dsimp only [δ]; ring
        nlinarith
  have hvol_Ioo_diff : volume (Ioo 0 1 \ E') ≤ ENNReal.ofReal (ε₀ / 4) := by
    rw [hpre_eq, Real.volume_preimage_mul_left hδ_ne, measure_preimage_add,
      abs_of_pos (inv_pos.mpr hδ_pos)]
    calc
      ENNReal.ofReal δ⁻¹ * volume (Ioo u v \ E)
        ≤ ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (ε₀ / 4) * volume (Ioo u v)) :=
          mul_le_mul_of_nonneg_left huv_diff.le zero_le
      _ = ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal (ε₀ / 4) * ENNReal.ofReal δ) := by
          rw [Real.volume_Ioo]
      _ = ENNReal.ofReal (δ⁻¹ * ((ε₀ / 4) * δ)) := by
          rw [← ENNReal.ofReal_mul hε4_pos.le,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ_pos.le)]
      _ = ENNReal.ofReal (ε₀ / 4) := by
          congr 1
          field_simp [hδ_ne]
  have hIcc_sub : Icc 0 1 \ E' ⊆ (Ioo 0 1 \ E') ∪ ({0} : Set ℝ) ∪ ({1} : Set ℝ) := by
    rintro y ⟨⟨hy0, hy1⟩, hyE⟩
    rcases eq_or_lt_of_le hy0 with rfl | hy0'
    · exact Or.inl (Or.inr rfl)
    · rcases eq_or_lt_of_le hy1 with rfl | hy1'
      · exact Or.inr rfl
      · exact Or.inl (Or.inl ⟨⟨hy0', hy1'⟩, hyE⟩)
  have hvol_Icc_diff : volume (Icc 0 1 \ E') ≤ ENNReal.ofReal (ε₀ / 4) := by
    calc
      volume (Icc 0 1 \ E')
        ≤ volume ((Ioo 0 1 \ E') ∪ ({0} : Set ℝ) ∪ ({1} : Set ℝ)) := measure_mono hIcc_sub
      _ ≤ volume ((Ioo 0 1 \ E') ∪ ({0} : Set ℝ)) + volume ({1} : Set ℝ) := measure_union_le _ _
      _ ≤ volume (Ioo 0 1 \ E') + volume ({0} : Set ℝ) + volume ({1} : Set ℝ) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = volume (Ioo 0 1 \ E') := by simp
      _ ≤ ENNReal.ofReal (ε₀ / 4) := hvol_Ioo_diff
  -- Step 5: Cover `Icc 0 1 \ E'` by open intervals `(c r, d r)` with total length `< ε₀ / 2`.
  have hε8_pos : 0 < ε₀ / 8 := by linarith
  rcases exists_seq_Ioo_cover (Icc 0 1 \ E') hε8_pos with ⟨c, d, hcd, hcov_Icc, hsum_cd⟩
  have hsum_cd_lt : ∑' r, ENNReal.ofReal (d r - c r) < ENNReal.ofReal (ε₀ / 2) := by
    calc
      ∑' r, ENNReal.ofReal (d r - c r)
        ≤ volume (Icc 0 1 \ E') + ENNReal.ofReal (ε₀ / 8) := hsum_cd
      _ ≤ ENNReal.ofReal (ε₀ / 4) + ENNReal.ofReal (ε₀ / 8) :=
          add_le_add hvol_Icc_diff le_rfl
      _ = ENNReal.ofReal (ε₀ / 4 + ε₀ / 8) :=
          (ENNReal.ofReal_add hε4_pos.le hε8_pos.le).symm
      _ < ENNReal.ofReal (ε₀ / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hfin_sum_lt : ∀ n : ℕ, ∑ r ∈ Finset.range n, (d r - c r) < ε₀ / 2 := by
    intro n
    have hnonneg : ∀ r ∈ Finset.range n, 0 ≤ d r - c r :=
      fun r _ ↦ sub_nonneg.mpr (hcd r).le
    have h_ofReal : ENNReal.ofReal (∑ r ∈ Finset.range n, (d r - c r)) <
        ENNReal.ofReal (ε₀ / 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg hnonneg]
      exact (ENNReal.sum_le_tsum (Finset.range n)).trans_lt hsum_cd_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h_ofReal
  -- Step 6: Define nested compact sets `sigmaSet m` for `m : ℕ` (`n = m + 1`).
  let box : Set (ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 : ℝ) 2
  let sigmaSet : ℕ → Set (ℝ × ℝ) := fun m ↦
    box ∩ ⋂ k ∈ Finset.Icc 1 (m + 1), ⋂ r ∈ Finset.range (m + 1),
      (fun p : ℝ × ℝ ↦ p.1 + p.2 * ((2 : ℝ) ^ (L k))⁻¹) ⁻¹' (Ioo (c r) (d r))ᶜ
  have hsigma_closed : ∀ m : ℕ, IsClosed (sigmaSet m) := by
    intro m
    refine (isClosed_Icc.prod isClosed_Icc).inter ?_
    refine isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ ?_
    exact isOpen_Ioo.isClosed_compl.preimage
      (continuous_fst.add (continuous_snd.mul continuous_const))
  have hsigma_compact0 : IsCompact (sigmaSet 0) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hsigma_closed 0) inter_subset_left
  have hsigma_anti : ∀ m : ℕ, sigmaSet (m + 1) ⊆ sigmaSet m := by
    intro m p hp
    simp only [sigmaSet, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff] at hp ⊢
    refine ⟨hp.1, fun k hk r hr ↦ hp.2 k ?_ r ?_⟩
    · simp only [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, by omega⟩
    · simp only [Finset.mem_range] at hr ⊢
      omega
  -- Step 7: Pixel discretization shows `(sigmaSet m).Nonempty` for every `m : ℕ`.
  have hsigma_nonempty : ∀ m : ℕ, (sigmaSet m).Nonempty := by
    classical
    intro m
    let n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
    let Mₙ : ℕ := M n
    have hLn8 : 8 ≤ L n := hL8 n hn
    have hMn_ge_Ln : L n + 8 ≤ Mₙ := hM_gt n hn
    have hMn16 : 16 ≤ Mₙ := by omega
    let N : ℕ := 2 ^ Mₙ
    have hN_pos : 0 < N := Nat.pos_of_ne_zero (by positivity)
    let NR : ℝ := (2 : ℝ) ^ Mₙ
    have hNR_eq : (N : ℝ) = NR := by dsimp only [N, NR]; push_cast; rfl
    have hNR_pos : 0 < NR := by positivity
    have hNR_ne : NR ≠ 0 := hNR_pos.ne'
    let pixel : ℕ → Set ℝ := fun i ↦ Ico ((i : ℝ) / NR) (((i : ℝ) + 1) / NR)
    let S_r : ℕ → Finset ℕ := fun r ↦
      (Finset.range N).filter (fun i ↦ (pixel i ∩ Ioo (c r) (d r)).Nonempty)
    let S : Finset ℕ := (Finset.range n).biUnion S_r
    have hS_lt : ∀ s ∈ S, s < 2 ^ Mₙ := by
      intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨r, _, hsr⟩
      exact Finset.mem_range.mp (Finset.mem_filter.mp hsr).1
    have hSr_card : ∀ r : ℕ, ((S_r r).card : ℝ) ≤ NR * (d r - c r) + 2 := by
      intro r
      have h_sub : ∀ i ∈ S_r r,
          (Ico ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) ∩ Ioo (c r) (d r)).Nonempty := by
        intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        simpa only [pixel, hNR_eq] using hmem
      have hbound := card_inter_Ioo_pixels_le N hN_pos (hcd r) (S_r r) h_sub
      simpa only [hNR_eq] using hbound
    have hS_card : (S.card : ℝ) < ε₀ * NR := by
      have h1 : (S.card : ℝ) ≤ ∑ r ∈ Finset.range n, ((S_r r).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le (s := Finset.range n) (t := S_r)
      have h2 : ∑ r ∈ Finset.range n, ((S_r r).card : ℝ) ≤
          ∑ r ∈ Finset.range n, (NR * (d r - c r) + 2) :=
        Finset.sum_le_sum (fun r _ ↦ hSr_card r)
      have h3 : ∑ r ∈ Finset.range n, (NR * (d r - c r) + 2) =
          NR * (∑ r ∈ Finset.range n, (d r - c r)) + 2 * (n : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
      have h4 : NR * (∑ r ∈ Finset.range n, (d r - c r)) < NR * (ε₀ / 2) :=
        mul_lt_mul_of_pos_left (hfin_sum_lt n) hNR_pos
      have h5 : 4 * (n : ℝ) < ε₀ * NR := hM_err n hn
      linarith
    rcases h_surv n hn S hS_lt hS_card with ⟨B, hB_mem, A, hA_mem, hBA_surv⟩
    rw [Finset.mem_Ico] at hB_mem
    rw [Finset.mem_range] at hA_mem
    let b : ℝ := (B : ℝ) / NR
    let a : ℝ := 1 + (A : ℝ) / NR
    have hb_mem : b ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      have hpow_split : (2 : ℝ) ^ Mₙ = 4 * (2 : ℝ) ^ (Mₙ - 2) := by
        have hM_eq : Mₙ = 2 + (Mₙ - 2) := by omega
        conv_lhs => rw [hM_eq, pow_add]
        norm_num
      have hB1 : ((2 ^ (Mₙ - 2) : ℕ) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB_mem.1
      have hB2 : (B : ℝ) ≤ ((3 * 2 ^ (Mₙ - 2) : ℕ) : ℝ) := Nat.cast_le.mpr hB_mem.2.le
      push_cast at hB1 hB2
      constructor
      · rw [div_le_div_iff₀ (by norm_num) hNR_pos]
        dsimp only [NR]
        linarith [hpow_split]
      · rw [div_le_div_iff₀ hNR_pos (by norm_num)]
        dsimp only [NR]
        linarith [hpow_split]
    have ha_mem : a ∈ Icc (1 : ℝ) 2 := by
      have hA_nonneg : (0 : ℝ) ≤ (A : ℝ) / NR := div_nonneg (Nat.cast_nonneg A) hNR_pos.le
      have hA_le : (A : ℝ) ≤ NR := by
        dsimp only [NR]
        exact_mod_cast hA_mem.le
      have hA_div_le : (A : ℝ) / NR ≤ 1 := (div_le_one hNR_pos).mpr hA_le
      dsimp only [a]
      exact ⟨by linarith, by linarith⟩
    refine ⟨(b, a), ?_⟩
    simp only [sigmaSet, box, mem_inter_iff, mem_prod, mem_iInter, mem_preimage, mem_compl_iff]
    refine ⟨⟨hb_mem, ha_mem⟩, fun k hk r hr ↦ ?_⟩
    have hk_bounds : 1 ≤ k ∧ k ≤ n := Finset.mem_Icc.mp hk
    have hLk8 : 8 ≤ L k := hL8 k hk_bounds.1
    have hLk_le_Ln : L k ≤ L n := hL_mono.monotone hk_bounds.2
    have hLk_Mn : L k + 8 ≤ Mₙ := by omega
    let pk : ℕ := B + 2 ^ (Mₙ - L k) + A / 2 ^ (L k)
    have hpk_not_S : pk ∉ S := hBA_surv k hk
    -- Show `pk < 2 ^ Mₙ`
    have hpk_lt : pk < N := by
      let m₀ : ℕ := Mₙ - 8
      have hpow_Mn : 2 ^ Mₙ = 2 ^ m₀ * 256 := by
        have h_eq : Mₙ = m₀ + 8 := by omega
        rw [h_eq, pow_add]
        norm_num
      have hpow_Mn2 : 2 ^ (Mₙ - 2) = 2 ^ m₀ * 64 := by
        have h_eq : Mₙ - 2 = m₀ + 6 := by omega
        rw [h_eq, pow_add]
        norm_num
      have h2_le : 2 ^ (Mₙ - L k) ≤ 2 ^ m₀ :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hA_div_lt : A / 2 ^ (L k) < 2 ^ (Mₙ - L k) := by
        refine Nat.div_lt_of_lt_mul ?_
        have h_eq : 2 ^ (L k) * 2 ^ (Mₙ - L k) = 2 ^ Mₙ := by
          rw [← pow_add, show L k + (Mₙ - L k) = Mₙ by omega]
        rw [h_eq]
        exact hA_mem
      have hB_lt : B < 3 * (2 ^ m₀ * 64) := by
        rw [← hpow_Mn2]
        exact hB_mem.2
      dsimp only [pk, N]
      omega
    -- Show `b + a * (2 ^ L k)⁻¹ ∈ pixel pk`
    have hval_in_pixel : b + a * ((2 : ℝ) ^ (L k))⁻¹ ∈ pixel pk := by
      let powLk : ℝ := (2 : ℝ) ^ (L k)
      have hpowLk_pos : 0 < powLk := by positivity
      have hpowLk_ne : powLk ≠ 0 := hpowLk_pos.ne'
      have hNR_split : NR = (2 : ℝ) ^ (Mₙ - L k) * powLk := by
        dsimp only [NR, powLk]
        rw [← pow_add, show Mₙ - L k + L k = Mₙ by omega]
      have hdiv_mod : (2 ^ (L k)) * (A / 2 ^ (L k)) + A % 2 ^ (L k) = A :=
        Nat.div_add_mod A (2 ^ (L k))
      have hA_real : (A : ℝ) = powLk * ((A / 2 ^ (L k) : ℕ) : ℝ) + ((A % 2 ^ (L k) : ℕ) : ℝ) := by
        have hcast : (((2 ^ (L k)) * (A / 2 ^ (L k)) + A % 2 ^ (L k) : ℕ) : ℝ) = (A : ℝ) :=
          congrArg Nat.cast hdiv_mod
        push_cast at hcast
        simpa only [powLk] using hcast.symm
      have hpk_real : (pk : ℝ) = (B : ℝ) + (2 : ℝ) ^ (Mₙ - L k) + ((A / 2 ^ (L k) : ℕ) : ℝ) := by
        dsimp only [pk]
        push_cast
        ring
      have hmul_NR : (b + a * powLk⁻¹) * NR =
          (pk : ℝ) + ((A % 2 ^ (L k) : ℕ) : ℝ) * powLk⁻¹ := by
        have h1 : b * NR = (B : ℝ) := div_mul_cancel₀ (B : ℝ) hNR_ne
        have h2 : a * NR = NR + (A : ℝ) := by
          dsimp only [a]
          rw [add_mul, one_mul, div_mul_cancel₀ (A : ℝ) hNR_ne]
        calc
          (b + a * powLk⁻¹) * NR
            = b * NR + (a * NR) * powLk⁻¹ := by ring
          _ = (B : ℝ) + (NR + (A : ℝ)) * powLk⁻¹ := by rw [h1, h2]
          _ = (B : ℝ) + ((2 : ℝ) ^ (Mₙ - L k) * powLk +
                (powLk * ((A / 2 ^ (L k) : ℕ) : ℝ) + ((A % 2 ^ (L k) : ℕ) : ℝ))) * powLk⁻¹ := by
              rw [hNR_split, hA_real]
          _ = (B : ℝ) + (2 : ℝ) ^ (Mₙ - L k) + ((A / 2 ^ (L k) : ℕ) : ℝ) +
                ((A % 2 ^ (L k) : ℕ) : ℝ) * powLk⁻¹ := by
              field_simp [hpowLk_ne]
              ring
          _ = (pk : ℝ) + ((A % 2 ^ (L k) : ℕ) : ℝ) * powLk⁻¹ := by rw [hpk_real]
      have hrem_nonneg : 0 ≤ ((A % 2 ^ (L k) : ℕ) : ℝ) * powLk⁻¹ :=
        mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hpowLk_pos.le)
      have hrem_lt_one : ((A % 2 ^ (L k) : ℕ) : ℝ) * powLk⁻¹ < 1 := by
        have hmod_lt : A % 2 ^ (L k) < 2 ^ (L k) := Nat.mod_lt A (by positivity)
        have hmod_lt_real : ((A % 2 ^ (L k) : ℕ) : ℝ) < powLk := by
          dsimp only [powLk]
          exact_mod_cast hmod_lt
        calc
          ((A % 2 ^ (L k) : ℕ) : ℝ) * powLk⁻¹
            < powLk * powLk⁻¹ := mul_lt_mul_of_pos_right hmod_lt_real (inv_pos.mpr hpowLk_pos)
          _ = 1 := mul_inv_cancel₀ hpowLk_ne
      dsimp only [pixel]
      constructor
      · rw [div_le_iff₀ hNR_pos]
        change (pk : ℝ) ≤ (b + a * powLk⁻¹) * NR
        linarith
      · rw [lt_div_iff₀ hNR_pos]
        change (b + a * powLk⁻¹) * NR < (pk : ℝ) + 1
        linarith
    intro h_in_Ioo
    apply hpk_not_S
    refine Finset.mem_biUnion.mpr ⟨r, hr, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk_lt, ?_⟩
    exact ⟨b + a * ((2 : ℝ) ^ (L k))⁻¹, hval_in_pixel, h_in_Ioo⟩
  -- Step 6 (continued): Apply Cantor's intersection theorem to obtain `(b, a) ∈ ⋂ m, sigmaSet m`.
  rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed sigmaSet
      hsigma_anti hsigma_nonempty hsigma_compact0 hsigma_closed with ⟨⟨b, a⟩, hba_mem⟩
  have hba_all : ∀ m : ℕ, (b, a) ∈ sigmaSet m := mem_iInter.mp hba_mem
  have hba_box : (b, a) ∈ box := (hba_all 0).1
  have hb_Icc : 1 / 4 ≤ b ∧ b ≤ 3 / 4 := hba_box.1
  have ha_Icc : 1 ≤ a ∧ a ≤ 2 := hba_box.2
  have hin_E' : ∀ j : ℕ, b + a * ((2 : ℝ) ^ (L (j + 1)))⁻¹ ∈ E' := by
    intro j
    let k : ℕ := j + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
    have hLk8 : 8 ≤ L k := hL8 k hk1
    have hpow_ge : (256 : ℝ) ≤ (2 : ℝ) ^ (L k) := by
      have h256 : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      rw [h256]
      exact pow_le_pow_right₀ (by norm_num) hLk8
    have hinv_nonneg : 0 ≤ ((2 : ℝ) ^ (L k))⁻¹ := by positivity
    have hinv_le : ((2 : ℝ) ^ (L k))⁻¹ ≤ 1 / 256 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hpow_ge
    have hin_Icc01 : b + a * ((2 : ℝ) ^ (L k))⁻¹ ∈ Icc (0 : ℝ) 1 := by
      constructor
      · nlinarith [hb_Icc.1, ha_Icc.1, hinv_nonneg]
      · nlinarith [hb_Icc.2, ha_Icc.2, hinv_le]
    by_contra hnot_E'
    have hdiff : b + a * ((2 : ℝ) ^ (L k))⁻¹ ∈ Icc 0 1 \ E' := ⟨hin_Icc01, hnot_E'⟩
    rcases mem_iUnion.mp (hcov_Icc hdiff) with ⟨r, h_in_cr_dr⟩
    let m : ℕ := max k r
    have hmem_m := hba_all m
    simp only [sigmaSet, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff] at hmem_m
    have hk_in : k ∈ Finset.Icc 1 (m + 1) := by
      rw [Finset.mem_Icc]
      exact ⟨hk1, le_trans (le_max_left k r) (Nat.le_succ m)⟩
    have hr_in : r ∈ Finset.range (m + 1) := by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (le_max_right k r)
    exact hmem_m.2 k hk_in r hr_in h_in_cr_dr
  -- Rescale `(a, b)` back from `(0, 1)` to `(u, v)`.
  refine ⟨δ * a, u + δ * b, ?_, ?_⟩
  · have ha_pos : 0 < a := by linarith [ha_Icc.1]
    exact (mul_pos hδ_pos ha_pos).ne'
  · rintro y ⟨x, ⟨j, rfl⟩, rfl⟩
    dsimp only
    have hmem : b + a * ((2 : ℝ) ^ (L (j + 1)))⁻¹ ∈ E' := hin_E' j
    have heq : (δ * a) * ((2 : ℝ) ^ (L (j + 1)))⁻¹ + (u + δ * b) =
        u + δ * (b + a * ((2 : ℝ) ^ (L (j + 1)))⁻¹) := by ring
    rw [heq]
    exact hmem

end Erdos120Disproof
