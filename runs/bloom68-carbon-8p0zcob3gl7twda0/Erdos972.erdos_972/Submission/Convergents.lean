import FormalConjecturesUtil

/-!
# Rational Approximations and Convergent Spacing for Erdős Problem 972

This file establishes the elementary reduction of `⌊α * p⌋₊` via smooth bump functions supported
in `(0, 1)`, the existence of arbitrarily large good rational approximations for irrational `α`,
and the convergent spacing inequality bounding `# { |m| ≤ M : intDist (m * α) ≤ δ }`.
-/

open scoped BigOperators

namespace Erdos972

/-- If `0 < x - m < 1` for `m : ℕ`, then `⌊x⌋₊ = m`. -/
lemma natFloor_eq_of_sub_mem_Ioo {x : ℝ} {m : ℕ}
    (hlo : 0 < x - (m : ℝ)) (hhi : x - (m : ℝ) < 1) :
    ⌊x⌋₊ = m := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hx0 : 0 ≤ x := by linarith
  rw [Nat.floor_eq_iff hx0]
  constructor <;> linarith

/-- Any `[0, 1]`-valued function `Φ` supported inside `(0, 1)` gives a pointwise lower bound on
the count of primes `p ∈ S` with `⌊α * p⌋₊` prime. -/
lemma sum_bump_le_card_prime_floor (α : ℝ) {Φ : ℝ → ℝ}
    (hΦ1 : ∀ x, Φ x ≤ 1)
    (hsupp : ∀ x, Φ x ≠ 0 → 0 < x ∧ x < 1) (S M : Finset ℕ) :
    (∑ n ∈ S, ∑ m ∈ M,
      if Nat.Prime n ∧ Nat.Prime m then Φ (α * (n : ℝ) - (m : ℝ)) else 0) ≤
      ((S.filter (fun p ↦ Nat.Prime p ∧ Nat.Prime ⌊α * (p : ℝ)⌋₊)).card : ℝ) := by
  classical
  have hterm : ∀ n ∈ S,
      (∑ m ∈ M, if Nat.Prime n ∧ Nat.Prime m then Φ (α * (n : ℝ) - (m : ℝ)) else 0) ≤
        if Nat.Prime n ∧ Nat.Prime ⌊α * (n : ℝ)⌋₊ then (1 : ℝ) else 0 := by
    intro n _
    by_cases hmem : ⌊α * (n : ℝ)⌋₊ ∈ M
    · rw [Finset.sum_eq_single ⌊α * (n : ℝ)⌋₊]
      · split_ifs
        · exact hΦ1 _
        · exact le_rfl
      · intro m _ hm_ne
        split_ifs with hpr
        · by_contra hne0
          obtain ⟨h1, h2⟩ := hsupp _ hne0
          exact hm_ne (natFloor_eq_of_sub_mem_Ioo h1 h2).symm
        · rfl
      · intro hnot
        exact absurd hmem hnot
    · have hzero :
          (∑ m ∈ M, if Nat.Prime n ∧ Nat.Prime m then Φ (α * (n : ℝ) - (m : ℝ)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        split_ifs with hpr
        · by_contra hne0
          obtain ⟨h1, h2⟩ := hsupp _ hne0
          rw [← natFloor_eq_of_sub_mem_Ioo h1 h2] at hm
          exact hmem hm
        · rfl
      rw [hzero]
      split_ifs <;> norm_num
  calc
    (∑ n ∈ S, ∑ m ∈ M,
        if Nat.Prime n ∧ Nat.Prime m then Φ (α * (n : ℝ) - (m : ℝ)) else 0)
      ≤ ∑ n ∈ S, if Nat.Prime n ∧ Nat.Prime ⌊α * (n : ℝ)⌋₊ then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hterm
    _ = ((S.filter (fun p ↦ Nat.Prime p ∧ Nat.Prime ⌊α * (p : ℝ)⌋₊)).card : ℝ) := by
        simp [Finset.sum_boole]

/-- A subset of `ℕ` containing elements above every bound is infinite. -/
lemma infinite_of_forall_exists_gt {S : Set ℕ} (h : ∀ B : ℕ, ∃ n ∈ S, B < n) :
    S.Infinite :=
  Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦
    let ⟨_, hnS, hBn⟩ := h B
    (hB hnS).not_gt hBn

/-- For any irrational `α` and bound `B`, there is a rational `q` with `B < q.den` and
`|α - q| < 1 / q.den ^ 2`. -/
lemma exists_good_rat_den_gt {α : ℝ} (hα : Irrational α) (B : ℕ) :
    ∃ q : ℚ, B < q.den ∧ |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2 := by
  by_contra! hle
  let G : Set ℚ := {q : ℚ | |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2}
  have hGinf : G.Infinite := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
  let N : ℕ := ⌈(|α| + 1) * ((B : ℝ) + 1)⌉₊
  let f : ℚ → ℤ × ℕ := fun q ↦ (q.num, q.den)
  have hinj : Function.Injective f := by
    intro q₁ q₂ h
    exact Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have hsub : f '' G ⊆ Set.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Set.Icc 0 B := by
    rintro _ ⟨q, hqG, rfl⟩
    have hden_le : q.den ≤ B := le_of_not_gt fun hgt ↦ (hle q hgt).not_gt hqG
    have hden_pos : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
    have hden_pos0 : (0 : ℝ) < (q.den : ℝ) := by positivity
    have hsq_le : 1 / (q.den : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hq_abs : |(q : ℝ)| ≤ |α| + 1 := by
      have h1 : |α - (q : ℝ)| < 1 := lt_of_lt_of_le hqG hsq_le
      have h2 : |(q : ℝ)| - |α| ≤ |(q : ℝ) - α| := abs_sub_abs_le_abs_sub _ _
      rw [abs_sub_comm] at h1
      linarith
    have hnum_real : |(q.num : ℝ)| ≤ (N : ℝ) := by
      have hq_eq : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
        rw [Rat.cast_def, div_mul_cancel₀ _ hden_pos0.ne']
      have hdenB : (q.den : ℝ) ≤ (B : ℝ) + 1 := by
        have : (q.den : ℝ) ≤ (B : ℝ) := by exact_mod_cast hden_le
        linarith
      calc
        |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
          rw [hq_eq, abs_mul, abs_of_pos hden_pos0]
        _ ≤ (|α| + 1) * ((B : ℝ) + 1) := by gcongr
        _ ≤ (N : ℝ) := Nat.le_ceil _
    have hnum_int : |q.num| ≤ (N : ℤ) := by
      exact_mod_cast hnum_real
    refine ⟨?_, ⟨Nat.zero_le _, hden_le⟩⟩
    exact abs_le.mp hnum_int
  have hfin : G.Finite :=
    ((Set.Finite.prod (Set.finite_Icc _ _) (Set.finite_Icc _ _)).subset hsub).of_finite_image
      hinj.injOn
  exact hGinf hfin

/-- Distance from a real number `x` to the nearest integer. -/
noncomputable def intDist (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma intDist_nonneg (x : ℝ) : 0 ≤ intDist x :=
  abs_nonneg _

lemma intDist_le (x : ℝ) (z : ℤ) : intDist x ≤ |x - (z : ℝ)| :=
  round_le x z

/-- If `|α - q| < 1 / q.den ^ 2` and `0 < 2 * |d| ≤ q.den`, then `intDist (d * α) > 1 / (2 * q.den)`. -/
lemma one_div_two_den_lt_intDist {α : ℝ} {q : ℚ}
    (hq : |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2)
    {d : ℤ} (hd0 : d ≠ 0) (hd_le : 2 * d.natAbs ≤ q.den) :
    1 / (2 * (q.den : ℝ)) < intDist ((d : ℝ) * α) := by
  set k : ℤ := round ((d : ℝ) * α)
  have hne : d * q.num ≠ k * (q.den : ℤ) := by
    intro heq
    have hnat : d.natAbs * q.num.natAbs = k.natAbs * q.den := by
      have h1 := congr_arg Int.natAbs heq
      simpa [Int.natAbs_mul] using h1
    have hdvd_prod : q.den ∣ q.num.natAbs * d.natAbs := ⟨k.natAbs, by linarith⟩
    have hdvd : q.den ∣ d.natAbs := q.reduced.symm.dvd_of_dvd_mul_left hdvd_prod
    have hd_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
    have hge : q.den ≤ d.natAbs := Nat.le_of_dvd hd_pos hdvd
    omega
  have h1_int : (1 : ℤ) ≤ |d * q.num - k * (q.den : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr hne)
  have h1_real : (1 : ℝ) ≤ |(d : ℝ) * (q.num : ℝ) - (k : ℝ) * (q.den : ℝ)| := by
    exact_mod_cast h1_int
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hrat_dist : 1 / (q.den : ℝ) ≤ |(d : ℝ) * (q : ℝ) - (k : ℝ)| := by
    rw [div_le_iff₀ hden_pos]
    have heq : (|(d : ℝ) * (q : ℝ) - (k : ℝ)|) * (q.den : ℝ) =
        |(d : ℝ) * (q.num : ℝ) - (k : ℝ) * (q.den : ℝ)| := by
      calc
        (|(d : ℝ) * (q : ℝ) - (k : ℝ)|) * (q.den : ℝ)
          = |((d : ℝ) * (q : ℝ) - (k : ℝ)) * (q.den : ℝ)| := by
            rw [abs_mul, abs_of_pos hden_pos]
        _ = |(d : ℝ) * (q.num : ℝ) - (k : ℝ) * (q.den : ℝ)| := by
            congr 1
            rw [Rat.cast_def]
            field_simp
    linarith
  have hd_abs_pos : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd0)
  have hd_abs_le : |(d : ℝ)| ≤ (q.den : ℝ) / 2 := by
    have h2 : (2 : ℝ) * (d.natAbs : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast hd_le
    have habs : |(d : ℝ)| = (d.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  have herr : |(d : ℝ) * α - (d : ℝ) * (q : ℝ)| < 1 / (2 * (q.den : ℝ)) := by
    calc
      |(d : ℝ) * α - (d : ℝ) * (q : ℝ)| = |(d : ℝ)| * |α - (q : ℝ)| := by
        rw [← mul_sub, abs_mul]
      _ < |(d : ℝ)| * (1 / (q.den : ℝ) ^ 2) := by gcongr
      _ ≤ ((q.den : ℝ) / 2) * (1 / (q.den : ℝ) ^ 2) := by gcongr
      _ = 1 / (2 * (q.den : ℝ)) := by field_simp
  have htri : |(d : ℝ) * (q : ℝ) - (k : ℝ)| ≤
      |(d : ℝ) * α - (k : ℝ)| + |(d : ℝ) * α - (d : ℝ) * (q : ℝ)| := by
    have := abs_sub_le ((d : ℝ) * (q : ℝ)) ((d : ℝ) * α) (k : ℝ)
    rwa [abs_sub_comm ((d : ℝ) * (q : ℝ)) ((d : ℝ) * α), add_comm] at this
  have hhalf : 1 / (2 * (q.den : ℝ)) + 1 / (2 * (q.den : ℝ)) = 1 / (q.den : ℝ) := by ring
  change 1 / (2 * (q.den : ℝ)) < |(d : ℝ) * α - (k : ℝ)|
  linarith

/-- On any block of length `(q.den + 1) / 2`, at most `⌊4 * q.den * δ⌋₊ + 1` integers `m` satisfy
`intDist (m * α) ≤ δ`. -/
lemma card_Ico_intDist_le {α : ℝ} {q : ℚ}
    (hq : |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2)
    (a : ℤ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    (((Finset.Ico a (a + (((q.den + 1) / 2 : ℕ) : ℤ))).filter
      (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)).card : ℕ) ≤
      ⌊4 * (q.den : ℝ) * δ⌋₊ + 1 := by
  classical
  set L : ℕ := (q.den + 1) / 2
  set S : Finset ℤ :=
    (Finset.Ico a (a + (L : ℤ))).filter (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)
  let r : ℤ → ℝ := fun m ↦ (m : ℝ) * α - (round ((m : ℝ) * α) : ℝ)
  let bucket : ℤ → ℕ := fun m ↦ ⌊2 * (q.den : ℝ) * (r m + δ)⌋₊
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hmaps : (S : Set ℤ).MapsTo bucket (Finset.range (⌊4 * (q.den : ℝ) * δ⌋₊ + 1) : Set ℕ) := by
    intro m hm
    have hmS : m ∈ S := hm
    have hdist : |r m| ≤ δ := (Finset.mem_filter.mp hmS).2
    have hrm : -δ ≤ r m ∧ r m ≤ δ := abs_le.mp hdist
    have hle : 2 * (q.den : ℝ) * (r m + δ) ≤ 4 * (q.den : ℝ) * δ := by nlinarith
    simp only [Finset.coe_range, Set.mem_Iio, bucket]
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  have hinj : Set.InjOn bucket (S : Set ℤ) := by
    intro m₁ hm₁ m₂ hm₂ hbeq
    by_contra hne
    obtain ⟨hm₁I, hdist₁⟩ := Finset.mem_filter.mp hm₁
    obtain ⟨hm₂I, hdist₂⟩ := Finset.mem_filter.mp hm₂
    obtain ⟨ha₁, hb₁⟩ := Finset.mem_Ico.mp hm₁I
    obtain ⟨ha₂, hb₂⟩ := Finset.mem_Ico.mp hm₂I
    have hqpos_nat : 0 < q.den := q.pos
    have hd0 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hne
    have hd_le : 2 * (m₁ - m₂).natAbs ≤ q.den := by omega
    have hspc : 1 / (2 * (q.den : ℝ)) < intDist (((m₁ - m₂ : ℤ) : ℝ) * α) :=
      one_div_two_den_lt_intDist hq hd0 hd_le
    have hr_diff : intDist (((m₁ - m₂ : ℤ) : ℝ) * α) ≤ |r m₁ - r m₂| := by
      have heq : r m₁ - r m₂ =
          ((m₁ - m₂ : ℤ) : ℝ) * α -
            ((round ((m₁ : ℝ) * α) - round ((m₂ : ℝ) * α) : ℤ) : ℝ) := by
        simp only [r, Int.cast_sub]
        ring
      rw [heq]
      exact intDist_le _ _
    set u₁ : ℝ := 2 * (q.den : ℝ) * (r m₁ + δ)
    set u₂ : ℝ := 2 * (q.den : ℝ) * (r m₂ + δ)
    have hu₁_nn : 0 ≤ u₁ := by
      have := (abs_le.mp hdist₁).1
      exact mul_nonneg (by positivity) (by linarith)
    have hu₂_nn : 0 ≤ u₂ := by
      have := (abs_le.mp hdist₂).1
      exact mul_nonneg (by positivity) (by linarith)
    have hfl_eq : ⌊u₁⌋₊ = ⌊u₂⌋₊ := hbeq
    have hu₁_lo : (⌊u₁⌋₊ : ℝ) ≤ u₁ := Nat.floor_le hu₁_nn
    have hu₁_hi : u₁ < (⌊u₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u₁
    have hu₂_lo : (⌊u₂⌋₊ : ℝ) ≤ u₂ := Nat.floor_le hu₂_nn
    have hu₂_hi : u₂ < (⌊u₂⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u₂
    have hfl_cast : (⌊u₁⌋₊ : ℝ) = (⌊u₂⌋₊ : ℝ) := by exact_mod_cast hfl_eq
    have hu_diff : |u₁ - u₂| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hu_eq : |u₁ - u₂| = 2 * (q.den : ℝ) * |r m₁ - r m₂| := by
      have : u₁ - u₂ = 2 * (q.den : ℝ) * (r m₁ - r m₂) := by simp only [u₁, u₂]; ring
      rw [this, abs_mul, abs_of_pos (by positivity)]
    have hlt_spc : |r m₁ - r m₂| < 1 / (2 * (q.den : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  simpa using Finset.card_le_card_of_injOn bucket hmaps hinj

/-- **Convergent Spacing Lemma**: For any good rational approximation `|α - q| < 1 / q.den ^ 2`,
any `M : ℕ`, and any `δ ≥ 0`, the number of integers `m ∈ [-M, M]` with `intDist (m * α) ≤ δ`
is bounded by `4 * M / q.den + 1 + 4 * q.den * δ + 16 * M * δ`. -/
theorem card_Icc_intDist_le {α : ℝ} {q : ℚ}
    (hq : |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2)
    (M : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
      (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)).card : ℝ) ≤
      4 * (M : ℝ) / (q.den : ℝ) + 1 + 4 * (q.den : ℝ) * δ + 16 * (M : ℝ) * δ := by
  classical
  set L : ℕ := (q.den + 1) / 2
  have hqpos : 0 < q.den := q.pos
  have hLpos : 0 < L := by omega
  have hqL : q.den ≤ 2 * L := by omega
  set K : ℕ := (2 * M) / L + 1
  let block : ℕ → Finset ℤ := fun j ↦
    (Finset.Ico (-(M : ℤ) + (j : ℤ) * (L : ℤ)) (-(M : ℤ) + ((j + 1 : ℕ) : ℤ) * (L : ℤ))).filter
      (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)
  have hcov : (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ) ⊆
      (Finset.range K).biUnion block := by
    intro m hm
    obtain ⟨hmI, hdist⟩ := Finset.mem_filter.mp hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmI
    set u : ℕ := (m + (M : ℤ)).toNat
    have hu_eq : (u : ℤ) = m + (M : ℤ) := Int.toNat_of_nonneg (by omega)
    have hu_le : u ≤ 2 * M := by omega
    set j : ℕ := u / L
    have hj_lt : j < K := Nat.lt_succ_of_le (Nat.div_le_div_right hu_le)
    have hmul_lo : j * L ≤ u := Nat.div_mul_le_self u L
    have hmul_hi : u < (j + 1) * L := by
      have hmod : u % L < L := Nat.mod_lt u hLpos
      have hdiv : L * j + u % L = u := Nat.div_add_mod u L
      nlinarith
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, hdist⟩
    · have : (j : ℤ) * (L : ℤ) ≤ (u : ℤ) := by exact_mod_cast hmul_lo
      omega
    · have : (u : ℤ) < ((j + 1 : ℕ) : ℤ) * (L : ℤ) := by exact_mod_cast hmul_hi
      omega
  have hcard_nat :
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)).card ≤
        K * (⌊4 * (q.den : ℝ) * δ⌋₊ + 1) := by
    calc
      ((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)).card
        ≤ ((Finset.range K).biUnion block).card := Finset.card_le_card hcov
      _ ≤ ∑ j ∈ Finset.range K, (block j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range K, (⌊4 * (q.den : ℝ) * δ⌋₊ + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have heq : -(M : ℤ) + ((j + 1 : ℕ) : ℤ) * (L : ℤ) =
              (-(M : ℤ) + (j : ℤ) * (L : ℤ)) + (L : ℤ) := by push_cast; ring
          dsimp only [block]
          rw [heq]
          exact card_Ico_intDist_le hq _ hδ
      _ = K * (⌊4 * (q.den : ℝ) * δ⌋₊ + 1) := by simp
  have hcard_real :
      (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)).card : ℝ) ≤
        (K : ℝ) * ((⌊4 * (q.den : ℝ) * δ⌋₊ : ℝ) + 1) := by
    exact_mod_cast hcard_nat
  have hden_posR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hqpos
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hK_le : (K : ℝ) ≤ 4 * (M : ℝ) / (q.den : ℝ) + 1 := by
    have hdiv_nat : (((2 * M) / L : ℕ) : ℝ) ≤ (2 * (M : ℝ)) / (L : ℝ) := by
      rw [le_div_iff₀ hL_posR]
      exact_mod_cast Nat.div_mul_le_self (2 * M) L
    have hqL_R : (q.den : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hqL
    have hL_ge : (q.den : ℝ) / 2 ≤ (L : ℝ) := by linarith
    have hdiv_q : (2 * (M : ℝ)) / (L : ℝ) ≤ 4 * (M : ℝ) / (q.den : ℝ) := by
      rw [div_le_div_iff₀ hL_posR hden_posR]
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith
    have hK_def : (K : ℝ) = (((2 * M) / L : ℕ) : ℝ) + 1 := by simp [K]
    linarith
  have hfl_le : (⌊4 * (q.den : ℝ) * δ⌋₊ : ℝ) ≤ 4 * (q.den : ℝ) * δ :=
    Nat.floor_le (by positivity)
  have hprod_le :
      (K : ℝ) * ((⌊4 * (q.den : ℝ) * δ⌋₊ : ℝ) + 1) ≤
        (4 * (M : ℝ) / (q.den : ℝ) + 1) * (4 * (q.den : ℝ) * δ + 1) := by
    gcongr
  calc
    (((Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun m : ℤ ↦ intDist ((m : ℝ) * α) ≤ δ)).card : ℝ)
      ≤ (4 * (M : ℝ) / (q.den : ℝ) + 1) * (4 * (q.den : ℝ) * δ + 1) :=
        hcard_real.trans hprod_le
    _ = 4 * (M : ℝ) / (q.den : ℝ) + 1 + 4 * (q.den : ℝ) * δ +
          16 * (M : ℝ) * ((q.den : ℝ) / (q.den : ℝ)) * δ := by ring
    _ = 4 * (M : ℝ) / (q.den : ℝ) + 1 + 4 * (q.den : ℝ) * δ + 16 * (M : ℝ) * δ := by
        rw [div_self hden_posR.ne', mul_one]

end Erdos972
