import Submission.PtSetup

/-! # Simultaneous localization of a finite set of shifts -/

open Filter Finset Real

namespace Erdos5.Av

/-- Rounding down on a sufficiently fine grid preserves all strict comparisons. -/
private theorem location_grid {k : ℕ} {ε : ℝ} (he : 0 < ε) (u : Fin k → ℝ)
    (hi : Function.Injective u) (hu : ∀ i, 0 < u i) :
    ∃ (H : ℝ) (a : ℕ → ℕ), 0 < H ∧ (∀ i j : Fin k, a i.val = a j.val → i = j) ∧
      ∀ i : Fin k, u i - ε < (a i.val : ℝ) / H ∧ (a i.val : ℝ) / H ≤ u i := by
  have hsep : ∀ᶠ H : ℝ in atTop, ∀ i j, u i < u j → 1 < (u j - u i) * H := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : u i < u j
    · filter_upwards [eventually_gt_atTop (1 / (u j - u i))] with H hH
      exact fun _ => (div_lt_iff₀' (sub_pos.mpr h)).mp hH
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨H, hH, hε, hs⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_gt_atTop (1 / ε)).and hsep)).exists
  let a (n : ℕ) := if h : n < k then ⌊u ⟨n, h⟩ * H⌋₊ else 0
  have ha (i : Fin k) : (a i.val : ℝ) ≤ u i * H ∧ u i * H < (a i.val : ℝ) + 1 := by
    simp only [a, dif_pos i.isLt, Fin.eta]
    exact ⟨Nat.floor_le (mul_pos (hu i) hH).le, Nat.lt_floor_add_one _⟩
  have hne (i j : Fin k) (h : u i < u j) : a i.val ≠ a j.val := by
    intro hij
    have hj := (ha j).2
    rw [← hij] at hj
    linarith only [hj, (ha i).1, hs i j h]
  refine ⟨H, a, hH, ?_, fun i => ⟨(lt_div_iff₀ hH).mpr ?_, (div_le_iff₀ hH).mpr (ha i).1⟩⟩
  · intro i j hij
    rcases lt_trichotomy (u i) (u j) with h | h | h
    · exact (hne i j h hij).elim
    · exact hi h
    · exact (hne j i h hij.symm).elim
  · linarith only [(ha i).2, (div_lt_iff₀' he).mp hε]

/-- Rounding the length up costs at most one more relative error of `1/M`. -/
private theorem location_window {M : ℕ} (hm : 0 < M) {C : ℝ} (hc : 0 < C) (n : ℕ) :
    ∀ᶠ Q : ℕ in atTop, ∃ T : ℕ, 0 < T ∧ (log (log Q))^n ≤ sqrt T ∧
      0 < log (↑(Q^200) : ℝ) ∧ ∀ t ∈ times M T,
        1 ≤ C * t / log (↑(Q^200) : ℝ) ∧ C * t / log (↑(Q^200) : ℝ) ≤ 1 + 2 / (M : ℝ) := by
  have hm' : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  let D := C * M
  have hD : 0 < D := mul_pos hc hm'
  have hlim : Tendsto (fun Q : ℕ => log Q) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually ((isLittleO_pow_log_id_atTop (n := n*2)).bound
      (show 0 < 200 / D by positivity)), hlim.eventually_gt_atTop 1,
      (hlim.const_mul_atTop (show (0 : ℝ) < 200 by norm_num)).eventually_ge_atTop
        (((M : ℝ) + 1) * D)] with Q hpow hq hlarge
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
  let L := 200 * log Q
  have hq' : 0 < log Q := zero_lt_one.trans hq
  have hL : 0 < L := by unfold L; positivity
  let T := ⌈L / D⌉₊
  have hdiv := div_pos hL hD
  refine ⟨T, Nat.ceil_pos.mpr hdiv, ?_, hL, ?_⟩
  · apply le_sqrt_of_sq_le
    rw [← pow_mul]
    simp only [id_eq, Real.norm_eq_abs, abs_of_pos (pow_pos (log_pos hq) (n*2)),
      abs_of_pos hq'] at hpow
    rw [div_mul_eq_mul_div] at hpow
    exact hpow.trans (Nat.le_ceil (L / D))
  intro t ht
  obtain ⟨ht₁, ht₂⟩ := mem_Ioc.mp ht
  have htlo : (M : ℝ) * T ≤ t := by exact_mod_cast ht₁.le
  have hthi : (t : ℝ) ≤ ((M : ℝ) + 1) * T := by exact_mod_cast ht₂
  constructor
  · apply (one_le_div hL).mpr
    calc
      L ≤ (T : ℝ) * D := (div_le_iff₀ hD).mp (Nat.le_ceil _)
      _ = C * (M * (T : ℝ)) := by unfold D; ring
      _ ≤ C * t := mul_le_mul_of_nonneg_left htlo hc.le
  · have hround : (T : ℝ) - 1 < L / D := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hdiv.le)
    have hTD : (T : ℝ) * D ≤ L + D := by linarith only [(lt_div_iff₀ hD).mp hround]
    apply (div_le_iff₀ hL).mpr
    apply le_of_mul_le_mul_right _ hm'
    calc
      C * t * M ≤ C * (((M : ℝ) + 1) * T) * M := by gcongr
      _ = ((M : ℝ) + 1) * (T * D) := by unfold D; ring
      _ ≤ ((M : ℝ) + 1) * (L + D) := by gcongr
      _ ≤ ((M : ℝ) + 2) * L := by
        change ((M : ℝ) + 1) * D ≤ L at hlarge
        linarith only [hlarge]
      _ = (1 + 2 / (M : ℝ)) * L * M := by field_simp

theorem locations {k N : ℕ} (hn : 0 < N) {d ε : ℝ} (hd : 0 < d) (he : 0 < ε)
    (u : Fin k → ℝ) (hi : Function.Injective u) (hu : ∀ i, 0 < u i ∧ u i < d) :
    ∃ (M : ℕ) (a : ℕ → ℕ), 0 < M ∧ (∀ i j : Fin k, a i.val = a j.val → i = j) ∧
    ∀ B : ℕ, 0 < B → ∀ᶠ z : ℕ in atTop, ∃ T : ℕ, 0 < T ∧
      (log (log (↑((z^N)^2) : ℝ)))^((budget k)^2+3) ≤ sqrt T ∧
      ∀ t ∈ times M T, ∀ i : Fin k,
        (↑(B * a i.val * t) : ℝ) ≤ 2*d * log (↑(((z^N)^2)^200) : ℝ) ∧
        |(↑(B * a i.val * t) : ℝ) / log (↑(((z^N)^2)^200) : ℝ) - u i| < ε := by
  obtain ⟨H, a, hH, ha, hg⟩ := location_grid he u hi (fun i => (hu i).1)
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (2*d / ε))
  obtain ⟨hM₂, hMε⟩ := max_lt_iff.mp hM
  have hm : (0 : ℝ) < M := lt_trans (div_pos (mul_pos (by norm_num) hd) he) hMε
  have hsmall : 2 / (M : ℝ) * d < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm]
    exact (div_lt_iff₀' he).mp hMε
  have htwo : 1 + 2 / (M : ℝ) ≤ 2 := by
    linarith only [(div_lt_one hm).mpr hM₂]
  have hmn : 0 < M := Nat.cast_pos.mp hm
  refine ⟨M, a, hmn, ha, ?_⟩
  intro B hB
  have hc : 0 < (B : ℝ) * H := by positivity
  have htop : Tendsto (fun z : ℕ => (z^N)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_pow_atTop hn.ne')
  filter_upwards [htop.eventually (location_window hmn hc ((budget k)^2+3))] with z hz
  obtain ⟨T, hT, hmin, hL, ht⟩ := hz
  refine ⟨T, hT, hmin, ?_⟩
  intro t hmem i
  let L := log (↑(((z^N)^2)^200) : ℝ)
  let r := (B : ℝ) * H * t / L
  let v := (a i.val : ℝ) / H
  have hv : 0 ≤ v := by unfold v; positivity
  have hr : 1 ≤ r ∧ r ≤ 1 + 2 / (M : ℝ) := ht t hmem
  have heq : (↑(B * a i.val * t) : ℝ) / L = r * v := by
    simp only [Nat.cast_mul, r, v]
    field_simp
  constructor
  · apply (div_le_iff₀ hL).mp
    rw [heq]
    exact mul_le_mul (hr.2.trans htwo) ((hg i).2.trans (hu i).2.le) hv (by norm_num)
  · rw [heq, abs_lt]
    constructor
    · have hlo : v ≤ r * v := le_mul_of_one_le_left hv hr.1
      have hv' : u i - ε < v := (hg i).1
      linarith only [hlo, hv']
    · have hup : r * v ≤ (1 + 2 / (M : ℝ)) * u i :=
        mul_le_mul hr.2 (hg i).2 hv (by positivity)
      have herr := (mul_le_mul_of_nonneg_left (hu i).2.le
        (show 0 ≤ 2 / (M : ℝ) by positivity)).trans_lt hsmall
      linarith only [hup, herr]

end Erdos5.Av
