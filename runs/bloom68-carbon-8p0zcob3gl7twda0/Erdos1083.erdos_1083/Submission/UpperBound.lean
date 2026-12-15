import FormalConjecturesUtil

/-!
# Upper Bound and Asymptotic Reduction for Erdős Problem 1083

This file proves:
1. `Erdos1083.eventually_rpow_le_of_const_mul`: absorbs any positive multiplicative constant `c_ε`
   in a lower bound `c_ε * n ^ (2 / d - ε) ≤ minimalDistinctDistances (ℝ^d) n` into the `ε`
   exponent loss.
2. `Erdos1083.exists_littleO_of_upper_lower`: combines an `O(n ^ (2 / d))` upper bound and an
   `n ^ (2 / d - ε)` lower bound (for every `ε > 0`) to obtain `o =o[atTop] 1` with
   `minimalDistinctDistances (ℝ^d) n = n ^ (2 / d - o n)` eventually.
3. `Erdos1083.minimalDistinctDistances_upper_bound`: proves the integer-grid upper bound
   `minimalDistinctDistances (ℝ^d) n ≤ C * n ^ (2 / d)` for all `d ≥ 1`.
-/

open Filter Topology
open scoped EuclideanGeometry Finset

namespace Erdos1083

/-- Absorbs a positive multiplicative constant `c` in `c * n ^ (2 / d - ε)` into `n ^ (-ε / 2)`
for sufficiently large `n`, yielding the constant-free lower bound. -/
theorem eventually_rpow_le_of_const_mul (d : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) := by
  intro ε hε
  obtain ⟨c, hc, hc_ev⟩ := h (ε / 2) (half_pos hε)
  have h_tendsto : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hc_ev, h_tendsto.eventually_ge_atTop c⁻¹, eventually_ge_atTop 1] with n hn hc_le hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ c * (n : ℝ) ^ (ε / 2) := by
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * (n : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left hc_le hc.le
  have h2 : (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ c * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε / 2) := by
    have hrpow_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) :=
      Real.rpow_nonneg hn_pos.le _
    calc (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε)
        = 1 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) := (one_mul _).symm
      _ ≤ (c * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) :=
          mul_le_mul_of_nonneg_right h1 hrpow_nonneg
      _ = c * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε)) := mul_assoc _ _ _
      _ = c * (n : ℝ) ^ (ε / 2 + ((2 : ℝ) / (d : ℝ) - ε)) := by rw [← Real.rpow_add hn_pos]
      _ = c * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε / 2) := by ring_nf
  exact h2.trans hn

/-- Combines an `O(n ^ (2 / d))` upper bound and a constant-free `n ^ (2 / d - ε)` lower bound
into the asymptotic representation `minimalDistinctDistances (ℝ^d) n = n ^ (2 / d - o(1))`. -/
theorem exists_littleO_of_upper_lower (d : ℕ) (hd : 3 ≤ d)
    (h_upper : ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)))
    (h_lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - ε) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ)) :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        (minimalDistinctDistances (ℝ^d) n : ℝ) = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) := by
  let f : ℕ → ℝ := fun n ↦ (minimalDistinctDistances (ℝ^d) n : ℝ)
  let o : ℕ → ℝ := fun n ↦ (2 : ℝ) / (d : ℝ) - Real.log (f n) / Real.log (n : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1d_pos : (0 : ℝ) < (1 : ℝ) / (d : ℝ) := div_pos one_pos hd_pos
  have hf_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < f n := by
    filter_upwards [h_lower ((1 : ℝ) / (d : ℝ)) h1d_pos, eventually_ge_atTop 2] with n hn_low hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (Real.rpow_pos_of_pos hn_pos _).trans_le hn_low
  refine ⟨o, ?_, ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ ↦ (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff ℝ,
      tendsto_order]
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨C, hC_pos, hC_ev⟩ := h_upper
      have h_log_tendsto : Tendsto (fun n : ℕ ↦ -(Real.log C / Real.log (n : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).neg
      filter_upwards [(tendsto_order.mp h_log_tendsto).1 a ha, hC_ev, hf_pos_ev,
          eventually_ge_atTop 2] with n ha_lt hn_up hfn_pos hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have hlog_le : Real.log (f n) ≤ Real.log C + ((2 : ℝ) / (d : ℝ)) * Real.log (n : ℝ) := by
        calc Real.log (f n)
            ≤ Real.log (C * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := Real.log_le_log hfn_pos hn_up
          _ = Real.log C + Real.log ((n : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :=
              Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hn_pos _).ne'
          _ = Real.log C + ((2 : ℝ) / (d : ℝ)) * Real.log (n : ℝ) := by
              rw [Real.log_rpow hn_pos]
      have hdiv_le : Real.log (f n) / Real.log (n : ℝ) ≤
          Real.log C / Real.log (n : ℝ) + (2 : ℝ) / (d : ℝ) := by
        calc Real.log (f n) / Real.log (n : ℝ)
            ≤ (Real.log C + ((2 : ℝ) / (d : ℝ)) * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
              div_le_div_of_nonneg_right hlog_le hlogn_pos.le
          _ = Real.log C / Real.log (n : ℝ) +
              (((2 : ℝ) / (d : ℝ)) * Real.log (n : ℝ)) / Real.log (n : ℝ) := add_div _ _ _
          _ = Real.log C / Real.log (n : ℝ) + (2 : ℝ) / (d : ℝ) := by
              rw [mul_div_cancel_right₀ _ hlogn_pos.ne']
      have ho_ge : -(Real.log C / Real.log (n : ℝ)) ≤ o n := by
        dsimp only [o]
        linarith
      exact ha_lt.trans_le ho_ge
    · intro b hb
      filter_upwards [h_lower (b / 2) (half_pos hb), eventually_ge_atTop 2] with n hn_low hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - b / 2) :=
        Real.rpow_pos_of_pos hn_pos _
      have hlog_ge : ((2 : ℝ) / (d : ℝ) - b / 2) * Real.log (n : ℝ) ≤ Real.log (f n) := by
        calc ((2 : ℝ) / (d : ℝ) - b / 2) * Real.log (n : ℝ)
            = Real.log ((n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - b / 2)) := (Real.log_rpow hn_pos _).symm
          _ ≤ Real.log (f n) := Real.log_le_log hrpow_pos hn_low
      have hdiv_ge : (2 : ℝ) / (d : ℝ) - b / 2 ≤ Real.log (f n) / Real.log (n : ℝ) :=
        (le_div_iff₀ hlogn_pos).mpr hlog_ge
      have ho_le : o n ≤ b / 2 := by
        dsimp only [o]
        linarith
      linarith
  · filter_upwards [hf_pos_ev, eventually_ge_atTop 2] with n hfn_pos hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn_gt1).ne'
    change f n = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n)
    have hexp : (2 : ℝ) / (d : ℝ) - o n = Real.log (f n) / Real.log (n : ℝ) := by
      dsimp only [o]
      ring
    rw [hexp, Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ hlogn_ne, Real.exp_log hfn_pos]

private lemma nat_sub_symm_sq_le_and_cast (a b m : ℕ) (ha : a < m) (hb : b < m) :
    (a - b + (b - a)) ^ 2 ≤ m ^ 2 ∧
      (((a - b + (b - a)) ^ 2 : ℕ) : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases le_total b a with h | h
  · have hba : b - a = 0 := Nat.sub_eq_zero_of_le h
    rw [hba, add_zero]
    refine ⟨Nat.pow_le_pow_left (by omega) 2, ?_⟩
    push_cast [Nat.cast_sub h]
    rfl
  · have hab : a - b = 0 := Nat.sub_eq_zero_of_le h
    rw [hab, zero_add]
    refine ⟨Nat.pow_le_pow_left (by omega) 2, ?_⟩
    push_cast [Nat.cast_sub h]
    ring

/-- Integer-grid upper bound: for any `d ≥ 1`, a subset of `{0, ..., m - 1}^d` of size `n`
determines at most `d * m ^ 2 + 1 = O(n ^ (2 / d))` distinct distances in `ℝ^d`. -/
theorem minimalDistinctDistances_upper_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      (minimalDistinctDistances (ℝ^d) n : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨4 * (d : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1
  let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  let m : ℕ := Nat.ceil x
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hx_ge1 : (1 : ℝ) ≤ x := Real.one_le_rpow hn_ge1 (by positivity)
  have hx_le_m : x ≤ (m : ℝ) := Nat.le_ceil x
  have hm_le_2x : (m : ℝ) ≤ 2 * x := by
    have hlt : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hn_le_md : n ≤ m ^ d := by
    have hpow : x ^ d ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by linarith) hx_le_m d
    have hxd : x ^ d = (n : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
        one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    rw [hxd] at hpow
    exact_mod_cast hpow
  let G : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range m
  have hG_card : #G = m ^ d := by
    simp [G, Fintype.card_piFinset]
  let emb : (Fin d → ℕ) ↪ ℝ^d :=
    { toFun := fun f ↦ WithLp.toLp 2 fun i ↦ (f i : ℝ)
      inj' := by
        intro f g hfg
        ext i
        have hi : (WithLp.toLp 2 fun j ↦ (f j : ℝ)).ofLp i =
            (WithLp.toLp 2 fun j ↦ (g j : ℝ)).ofLp i := congrArg (fun v ↦ v.ofLp i) hfg
        exact Nat.cast_injective hi }
  let B : Finset (ℝ^d) := G.map emb
  have hB_card : #B = m ^ d := by
    rw [Finset.card_map, hG_card]
  obtain ⟨P, hPB, hP_card⟩ := Finset.exists_subset_card_eq (hn_le_md.trans_eq hB_card.symm)
  have hP_dist_le : distinctDistances P ≤ d * m ^ 2 + 1 := by
    have hsub : distanceSet P ⊆
        (Finset.range (d * m ^ 2 + 1)).image (fun k : ℕ ↦ Real.sqrt (k : ℝ)) := by
      intro r hr
      obtain ⟨pair, hpair, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hxP, hyP, -⟩ := Finset.mem_offDiag.mp hpair
      obtain ⟨f, hfG, hfx⟩ := Finset.mem_map.mp (hPB hxP)
      obtain ⟨g, hgG, hgy⟩ := Finset.mem_map.mp (hPB hyP)
      let K : ℕ := ∑ i : Fin d, (f i - g i + (g i - f i)) ^ 2
      have h_coord : ∀ i : Fin d,
          (f i - g i + (g i - f i)) ^ 2 ≤ m ^ 2 ∧
            (((f i - g i + (g i - f i)) ^ 2 : ℕ) : ℝ) = ((f i : ℝ) - (g i : ℝ)) ^ 2 := by
        intro i
        have hfi : f i < m := Finset.mem_range.mp (Fintype.mem_piFinset.mp hfG i)
        have hgi : g i < m := Finset.mem_range.mp (Fintype.mem_piFinset.mp hgG i)
        exact nat_sub_symm_sq_le_and_cast (f i) (g i) m hfi hgi
      have hK_le : K ≤ d * m ^ 2 := by
        calc K = ∑ i : Fin d, (f i - g i + (g i - f i)) ^ 2 := rfl
          _ ≤ ∑ _i : Fin d, m ^ 2 := Finset.sum_le_sum fun i _ ↦ (h_coord i).1
          _ = d * m ^ 2 := by simp
      have hdist_sq : dist pair.1 pair.2 ^ 2 = (K : ℝ) := by
        rw [← hfx, ← hgy, EuclideanSpace.dist_sq_eq]
        have hsum : (∑ i : Fin d, dist ((emb f).ofLp i) ((emb g).ofLp i) ^ 2) =
            ∑ i : Fin d, (((f i - g i + (g i - f i)) ^ 2 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.dist_eq, sq_abs]
          exact (h_coord i).2.symm
        rw [hsum]
        simp [K]
      refine Finset.mem_image.mpr ⟨K, Finset.mem_range.mpr (by omega), ?_⟩
      rw [← hdist_sq, Real.sqrt_sq dist_nonneg]
    calc distinctDistances P = #(distanceSet P) := rfl
      _ ≤ #((Finset.range (d * m ^ 2 + 1)).image (fun k : ℕ ↦ Real.sqrt (k : ℝ))) :=
          Finset.card_le_card hsub
      _ ≤ #(Finset.range (d * m ^ 2 + 1)) := Finset.card_image_le
      _ = d * m ^ 2 + 1 := Finset.card_range _
  have hmem : distinctDistances P ∈
      {k : ℕ | ∃ points : Finset (ℝ^d), #points = n ∧ distinctDistances points = k} :=
    ⟨P, hP_card, rfl⟩
  have hmin_le : minimalDistinctDistances (ℝ^d) n ≤ d * m ^ 2 + 1 :=
    (Nat.sInf_le hmem).trans hP_dist_le
  have hx_sq : x ^ 2 = (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
    dsimp only [x]
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  have hm_sq_le : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
    calc (m : ℝ) ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_2x 2
      _ = 4 * x ^ 2 := by ring
      _ = 4 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by rw [hx_sq]
  have h1_le_n2d : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow hn_ge1 (by positivity)
  have hcast_le : ((minimalDistinctDistances (ℝ^d) n : ℕ) : ℝ) ≤ ((d * m ^ 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast hmin_le
  calc (minimalDistinctDistances (ℝ^d) n : ℝ)
      ≤ ((d * m ^ 2 + 1 : ℕ) : ℝ) := hcast_le
    _ = (d : ℝ) * (m : ℝ) ^ 2 + 1 := by push_cast; ring
    _ ≤ (d : ℝ) * (4 * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ))) + (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
        nlinarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
    _ = (4 * (d : ℝ) + 1) * (n : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by ring

end Erdos1083
