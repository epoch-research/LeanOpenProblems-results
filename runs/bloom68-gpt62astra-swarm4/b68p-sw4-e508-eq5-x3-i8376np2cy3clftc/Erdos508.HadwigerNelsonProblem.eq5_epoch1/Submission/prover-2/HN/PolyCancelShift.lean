import Mathlib

/-! Fixed physical shifts of the right-endpoint dyadic grids and finite averaging estimates. -/
namespace HNFormal
open Finset Filter ComplexConjugate
open scoped BigOperators Topology
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Right endpoints `1/2^m, …, 2^m/2^m`. No topology on the field is used. -/
def dyadicGridMean (f : K → ℂ) (m : ℕ) : ℂ :=
  𝔼 r ∈ range (2 ^ m), f (((r : K) + 1) / 2 ^ m)

private lemma range_pos_nonempty {n : ℕ} (hn : 0 < n) : (range n).Nonempty :=
  ⟨0, mem_range.mpr hn⟩

private lemma block_norm (f : ℕ → ℂ) (hb : ∀ r, ‖f r‖ ≤ 1) (n : ℕ) :
    ‖∑ r ∈ range n, f r‖ ≤ n := by
  calc ‖∑ r ∈ range n, f r‖ ≤ ∑ r ∈ range n, ‖f r‖ := norm_sum_le ..
       _ ≤ ∑ _r ∈ range n, (1 : ℝ) := sum_le_sum fun r _ => hb r
       _ = n := by simp

/-- The two end blocks each cost at most `k`. There is no periodic extension assumption. -/
theorem rangeMean_shift_error (f : ℕ → ℂ) (hb : ∀ r, ‖f r‖ ≤ 1) (n k : ℕ) :
    ‖(𝔼 r ∈ range n, f (k+r)) - (𝔼 r ∈ range n, f r)‖ ≤ 2*k/n := by
  have h := (sum_range_add f k n).symm.trans ((congrArg (fun a => ∑ r ∈ range a, f r)
    (Nat.add_comm k n)).trans (sum_range_add f n k))
  have e : (∑ r ∈ range n, f (k+r)) - (∑ r ∈ range n, f r) =
      (∑ r ∈ range k, f (n+r)) - ∑ r ∈ range k, f r := by linear_combination h
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_range, ← sub_div, norm_div, e]
  simp only [Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₁ := block_norm (fun r => f (n+r)) (fun r => hb _) k
  have h₂ := block_norm f hb k
  linarith [norm_sub_le (∑ r ∈ range k, f (n+r)) (∑ r ∈ range k, f r)]

/-- Uniform in the fine level `m ≥ M`: translating by `j/2^M` costs at most `2j/2^M`. -/
theorem dyadicGridMean_shift_error (f : K → ℂ) (hb : ∀ x, ‖f x‖ ≤ 1)
    (j M m : ℕ) (hm : M ≤ m) :
    ‖dyadicGridMean (fun x => f (x + (j : K) / 2^M)) m - dyadicGridMean f m‖ ≤
      2*j/(2:ℝ)^M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have point (r : ℕ) : ((r:K)+1)/2^(M+d) + (j:K)/2^M =
      (((j*2^d+r : ℕ):K)+1)/2^(M+d) := by
    push_cast
    rw [pow_add]; field_simp; ring
  simp only [dyadicGridMean, point]
  refine (rangeMean_shift_error (fun r : ℕ => f (((r:K)+1)/2^(M+d)))
    (fun r => hb _) (2^(M+d)) (j*2^d)).trans_eq ?_
  push_cast
  rw [pow_add]; field_simp

/-- The finite Cauchy–Schwarz step, with correlations averaged in the fine-grid index `r`.
Both finite averages are normalized. -/
theorem norm_expect_expect_sq_le_correlations {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (hs : s.Nonempty) (F : ι → κ → ℂ) :
    ‖𝔼 j ∈ t, 𝔼 r ∈ s, F r j‖ ^ 2 ≤
      𝔼 j ∈ t, 𝔼 k ∈ t, (𝔼 r ∈ s, F r j * conj (F r k)).re := by
  rw [expect_comm t s]
  let g (r : ι) := 𝔼 j ∈ t, F r j
  calc ‖𝔼 r ∈ s, g r‖ ^ 2 ≤ (𝔼 r ∈ s, ‖g r‖) ^ 2 := by
         gcongr
         exact RCLike.norm_expect_le (K := ℂ)
       _ ≤ 𝔼 r ∈ s, ‖g r‖ ^ 2 := by
         simpa [expect_const hs] using s.expect_mul_sq_le_sq_mul_sq (fun r => ‖g r‖) (fun _ => 1)
       _ = 𝔼 r ∈ s, (𝔼 j ∈ t, 𝔼 k ∈ t, F r j * conj (F r k)).re := by
         apply expect_congr rfl
         intro r _
         rw [← expect_mul_expect, ← map_expect, ← Complex.ofReal_re (‖g r‖ ^ 2),
           Complex.ofReal_pow, ← Complex.mul_conj']
       _ = _ := by
         simp only [Complex.re_expect]
         rw [expect_comm s t]
         exact expect_congr rfl (fun j _ => expect_comm s t _)

private lemma tendsto_expect_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 (a j))) :
    Tendsto (fun m => 𝔼 j ∈ s, f j m) atTop (𝓝 (𝔼 j ∈ s, a j)) := by
  simp_rw [expect_eq_sum_div_card]
  exact (tendsto_finsetSum s h).div_const _

/-- Fixed-shift differencing on dyadic grids. Only cancellation of each *fixed* off-diagonal
correlation is required; in particular there is no uniformity in the shift denominator. -/
theorem dyadicGridMean_tendsto_zero_of_shift_correlations (f : K → ℂ) (h1 : ∀ x, ‖f x‖ = 1)
    (hcor : ∀ M j k : ℕ, j ≠ k →
      Tendsto (dyadicGridMean (fun x => f (x + (j:K)/2^M) * conj (f (x + (k:K)/2^M))))
        atTop (𝓝 0)) :
    Tendsto (dyadicGridMean f) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨h, hh⟩ := exists_nat_one_div_lt (show 0 < (ε/2)^2 by positivity)
  let H := h+1
  let J := range H
  have hJ : J.Nonempty := range_pos_nonempty (Nat.succ_pos _)
  have hbig : 1/(H:ℝ) < (ε/2)^2 := by simpa [H] using hh
  obtain ⟨M, hM'⟩ := pow_unbounded_of_one_lt (2*(H:ℝ)/(ε/2)) (show (1:ℝ) < 2 by norm_num)
  have hM : 2*(H:ℝ)/(2:ℝ)^M ≤ ε/2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [(div_lt_iff₀ (by positivity : 0 < ε/2)).mp hM'])
  let S (j : ℕ) (x : K) := f (x + (j:K)/2^M)
  let V (m : ℕ) := 𝔼 j ∈ J, dyadicGridMean (S j) m
  let B (m : ℕ) := 𝔼 j ∈ J, 𝔼 k ∈ J, (dyadicGridMean (fun x => S j x * conj (S k x)) m).re
  have cs (m : ℕ) : ‖V m‖^2 ≤ B m :=
    norm_expect_expect_sq_le_correlations (range (2^m)) J (range_pos_nonempty (by positivity))
      (fun r j => S j (((r:K)+1)/2^m))
  have endpoint (m : ℕ) (hm : M ≤ m) : ‖V m - dyadicGridMean f m‖ ≤ ε/2 := by
    calc ‖V m - dyadicGridMean f m‖ = ‖𝔼 j ∈ J, (dyadicGridMean (S j) m - dyadicGridMean f m)‖ :=
           by rw [expect_sub_distrib, expect_const hJ]
         _ ≤ 𝔼 j ∈ J, ‖dyadicGridMean (S j) m - dyadicGridMean f m‖ := RCLike.norm_expect_le (K := ℂ)
         _ ≤ ε/2 := by
           apply expect_le hJ
           intro j hj
           refine (dyadicGridMean_shift_error f (fun x => (h1 x).le) j M m hm).trans (le_trans ?_ hM)
           gcongr
           exact_mod_cast (mem_range.mp hj).le
  have hentry (j k : ℕ) : Tendsto (fun m => (dyadicGridMean (fun x => S j x * conj (S k x)) m).re)
      atTop (𝓝 (if j = k then 1 else 0)) := by
    split_ifs with e
    · subst k
      have hn (m : ℕ) : (range (2^m)).Nonempty := range_pos_nonempty (by positivity)
      simp [S, Complex.mul_conj', h1, dyadicGridMean, expect_const (hn _)]
    · exact Complex.continuous_re.continuousAt.tendsto.comp (hcor M j k e)
  have hB : Tendsto B atTop (𝓝 (1/(H:ℝ))) := by
    have converges := tendsto_expect_real J (fun j _ => tendsto_expect_real J (fun k _ => hentry j k))
    have diag : (𝔼 j ∈ J, 𝔼 k ∈ J, if j = k then (1:ℝ) else 0) = 1/(H:ℝ) := by
      refine (expect_congr rfl (g := fun _ => 1/(H:ℝ)) ?_).trans (expect_const hJ _)
      intro j hj
      simp [expect_eq_sum_div_card, hj, show J.card = H from card_range H]
    rwa [diag] at converges
  filter_upwards [eventually_ge_atTop M, hB.eventually_lt_const hbig] with m hm hm'
  rw [dist_zero_right]
  have hv := (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ε/2)).mp ((cs m).trans_lt hm')
  calc ‖dyadicGridMean f m‖ ≤ ‖dyadicGridMean f m - V m‖ + ‖V m‖ := norm_le_norm_sub_add ..
       _ < ε := by rw [norm_sub_rev]; linarith [endpoint m hm]

end
end HNFormal
