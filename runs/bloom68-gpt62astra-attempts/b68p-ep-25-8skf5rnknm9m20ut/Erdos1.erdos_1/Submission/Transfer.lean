import Submission.LatticeDefs
import Submission.TransferSeparation

/-! Transfer from a rational triangular chart to a short-relation-free integer row. -/

namespace Erdos1.Construction

open Matrix Filter Topology

namespace Transfer

variable {d : ℕ}

/-- Rounding introduces a bounded error, even for negative entries, and
preserves the zeros below the diagonal. -/
private noncomputable def rounded (k : ℕ) (V : Sq d ℝ) : Sq d ℤ :=
  of fun i j => ⌊(2 : ℝ)^k * V i j⌋

private theorem inv_side_limit : Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))

private theorem rounded_limit (v : ℝ) :
    Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹ * (⌊(2 : ℝ)^k * v⌋ : ℝ)) atTop (𝓝 v) := by
  have hlow : Tendsto (fun k : ℕ => v - ((2 : ℝ)^k)⁻¹) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v)).sub inv_side_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow (tendsto_const_nhds (x := v))
  · intro k
    have hq : 0 < (2 : ℝ)^k := by positivity
    dsimp only
    rw [← div_eq_inv_mul, le_div_iff₀ hq, sub_mul, inv_mul_cancel₀ hq.ne']
    linarith [Int.lt_floor_add_one ((2 : ℝ)^k * v)]
  · intro k
    dsimp only
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    simpa only [mul_comm v] using Int.floor_le ((2 : ℝ)^k * v)

private theorem normalized_limit (V : Sq d ℝ) :
    Tendsto (fun k => normalized k (frame (rounded k V))) atTop (𝓝 (stair V)) := by
  have hI : Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹ • (1 : Sq (d+1) ℝ)) atTop (𝓝 0) := by
    simpa using inv_side_limit.smul (tendsto_const_nhds (x := (1 : Sq (d+1) ℝ)))
  have hA : Tendsto (fun k : ℕ => ((2 : ℝ)^k)⁻¹ • (Int.castRingHom ℝ).mapMatrix (rounded k V))
      atTop (𝓝 V) := by
    exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => rounded_limit (V i j)
  have hcont : Continuous (stair (d := d) (R := ℝ)) := by
    apply continuous_matrix
    intro i j
    induction j using Fin.cases with
    | zero => simp only [stair_zero]; exact continuous_const
    | succ j =>
      induction i using Fin.lastCases with
      | last => simp only [stair_last_succ]; exact continuous_const
      | cast i => simp only [stair_top_succ]; exact continuous_id.matrix_elem i j
  have hS := hcont.continuousAt.tendsto.comp hA
  simpa only [normalized, frame, map_add, map_one, map_stair, smul_add, Function.comp_def,
    stair_smul, zero_add] using hI.add hS

/-- The adjugate is homogeneous of degree `d` in the frame. Hence all
normalized absolute weights converge to the same limiting determinant. -/
private theorem eventually_small (M : ℕ → Sq (d+1) ℤ) (V : Sq d ℝ) (K : ℝ)
    (hM : Tendsto (fun k => normalized k (M k)) atTop (𝓝 (stair V))) (hK : |V.det| < K) :
    ∀ᶠ k in atTop, ∀ i, |((weights (M k) i : ℤ) : ℝ)| < K * ((2 : ℝ)^k)^d := by
  apply eventually_all.2
  intro i
  have hcont : Continuous (fun W : Sq (d+1) ℝ => |weights W i|) := by
    unfold weights
    fun_prop
  have hbound : |weights (stair V) i| < K := by
    simpa only [weights_stair, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hK
  filter_upwards [(hcont.continuousAt.tendsto.comp hM).eventually_lt_const hbound] with k hk
  change |weights (normalized k (M k)) i| < K at hk
  rw [normalized, weights_smul, ← map_weights, Int.coe_castRingHom, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (((2 : ℝ)^k)⁻¹)^d), inv_pow, ← div_eq_inv_mul] at hk
  exact (div_lt_iff₀ (by positivity)).mp hk

private theorem exists_inflation (d : ℕ) {a K : ℝ} (h : a < K) :
    ∃ c : ℝ, 1 < c ∧ c^d * a < K := by
  have hcont : Continuous (fun u : ℝ => u^d * a) := by fun_prop
  have hb : ∀ᶠ u : ℝ in 𝓝 1, u^d * a < K :=
    hcont.continuousAt.tendsto.eventually_lt_const (by simpa using h)
  exact (eventually_mem_nhdsWithin.and (hb.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ u : ℝ in 𝓝[>] 1, u ∈ Set.Ioi 1 ∧ u^d * a < K).exists

end Transfer

open Transfer

theorem tracks_of_triangular {d : ℕ} (hd : 0 < d) (T : Matrix (Fin d) (Fin d) ℚ)
    (hu : ∀ i j, j < i → T i j = 0) (hn : T.det ≠ 0) (hok : ChartOK T) (K : ℝ)
    (hK : ((|T.det| : ℚ) : ℝ) < K) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : Fin (d+1) → ℤ, ShortFree a k ∧
      ∀ i, (|(a i : ℝ)|) < K * ((2 : ℝ)^k)^d := by
  let P := (Rat.castHom ℝ).mapMatrix T
  have ha : |P.det| < K := by
    rw [show P = _ from rfl, ← RingHom.map_det]
    simpa only [Rat.coe_castHom, Rat.cast_abs] using hK
  obtain ⟨c, hc, hcK⟩ := exists_inflation d ha
  let V := c • P
  have hVK : |V.det| < K := by
    simpa only [V, det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (zero_lt_one.trans hc)]
      using hcK
  let M := fun k => frame (rounded k V)
  have hdet (k : ℕ) : (M k).det = 1 := by
    apply det_frame
    intro i j hij
    simp [rounded, V, P, RingHom.mapMatrix_apply, hu i j hij]
  have hM : Tendsto (fun k => normalized k (M k)) atTop (𝓝 (stair V)) := normalized_limit V
  have hfree := eventually_shortFree T hn hok c hc M hdet (by simpa only [V, stair_smul] using hM)
  have hsize := eventually_small M V K hM hVK
  obtain ⟨k, hk, hfree', hsize'⟩ := ((eventually_ge_atTop d).and (hfree.and hsize)).exists
  exact ⟨k, hd.trans_le hk, weights (M k), hfree', hsize'⟩

end Erdos1.Construction
