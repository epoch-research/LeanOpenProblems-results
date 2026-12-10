import Submission.E713.PartialLatinRound

/-! Filter formulations of the partial Latin inverse. A single exponent at each index
can serve all tolerances: take a nearest power of two to the real scale. -/
open Finset Filter
open scoped BigOperators Classical Topology
namespace E713.Latin
noncomputable section
open RowRounding

private theorem exists_nearest_two (d : ℝ) : ∃ k : ℕ, ∀ j : ℕ, |(2:ℝ)^k-d| ≤ |(2:ℝ)^j-d| := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt d (by norm_num : (1:ℝ) < 2)
  obtain ⟨k,_,hk⟩ := exists_min_image (range (n+1)) (fun j => |(2:ℝ)^j-d|)
    ⟨n,self_mem_range_succ n⟩
  refine ⟨k,fun j => ?_⟩
  by_cases h : j ≤ n
  · exact hk j (mem_range_succ_iff.mpr h)
  · have hle := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge h)
    exact (hk n (self_mem_range_succ n)).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr hn.le), abs_of_nonneg (sub_nonneg.mpr (hn.le.trans hle))]
      exact sub_le_sub_right hle d)

/-- A nearest binary order to the common scale (no consistency choices across tolerances). -/
def binaryExponent (d : ℝ) : ℕ := (exists_nearest_two d).choose

theorem binaryExponent_min (d : ℝ) (j : ℕ) : |(2:ℝ)^(binaryExponent d)-d| ≤ |(2:ℝ)^j-d| :=
  (exists_nearest_two d).choose_spec j

/-- The finite epsilon-window conclusion suffices even when the pencil charts (their
underlying types included) are chosen anew for each tolerance. -/
theorem tendsto_div_binary_of_windows {ι : Type*} {p : Filter ι} (d : ι → ℝ)
    (hw : ∀ α : ℝ, α ∈ Set.Ioo 0 (1/10) → ∀ᶠ i in p,
      0 < d i ∧ ∃ k : ℕ, (1-α)*d i ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (1+α)*d i) :
    Tendsto (fun i => d i / (2:ℝ)^(binaryExponent (d i))) p (𝓝 1) := by
  have hh : Tendsto (fun i => (2:ℝ)^(binaryExponent (d i)) / d i) p (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro γ hγ
    let α := min (γ/2) (1/20)
    have ha : α ∈ Set.Ioo 0 (1/10) :=
      ⟨lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have hag : α < γ := (min_le_left _ _).trans_lt (by linarith only [hγ])
    filter_upwards [hw α ha] with i hi
    obtain ⟨hd,k,hl,hu⟩ := hi
    have he : |(2:ℝ)^k-d i| ≤ α*d i := abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
    rw [Real.dist_eq]
    apply lt_of_le_of_lt _ hag
    calc
      |(2:ℝ)^(binaryExponent (d i)) / d i - 1| = |((2:ℝ)^(binaryExponent (d i)) - d i)/d i| := by
        rw [sub_div, div_self hd.ne']
      _ = |(2:ℝ)^(binaryExponent (d i))-d i| / d i := by rw [abs_div, abs_of_pos hd]
      _ ≤ α := (div_le_iff₀ hd).mpr ((binaryExponent_min _ _).trans he)
  simpa only [inv_div, inv_one] using hh.inv₀ one_ne_zero

/-- Convert convergence of a ratio to the exact closed intervals used by the finite lemma. -/
theorem eventually_plSize {ι : Type*} {p : Filter ι} {a d : ι → ℝ} (hd : ∀ᶠ i in p, 0 < d i)
    (h : Tendsto (fun i => a i / d i) p (𝓝 1)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in p, a i ∈ Set.Icc ((1-ε)*d i) ((1+ε)*d i) := by
  filter_upwards [hd, h.eventually_const_le (by linarith only [he] : 1-ε < 1),
    h.eventually_le_const (by linarith only [he] : 1 < 1+ε)] with i hdi hl hu
  exact ⟨(le_div_iff₀ hdi).mp hl, (div_le_iff₀ hdi).mp hu⟩

/-- For a family of actual charts, dimension ratios and genuine all-triples pass ratio
tending to one imply an asymptotic binary order. No size-divergence hypothesis or
absolute lower bound on the sizes is needed. -/
theorem partialLatinTendsto {ι : Type*} {p : Filter ι} {R C S : ι → Type*}
    [∀ i, Fintype (R i)] [∀ i, Fintype (C i)] [∀ i, Fintype (S i)]
    (L : ∀ i, R i → C i → Option (S i)) (d : ι → ℝ)
    (hd : ∀ᶠ i in p, 0 < d i) (hL : ∀ᶠ i in p, PLatin (L i))
    (hr : Tendsto (fun i => sz (R i) / d i) p (𝓝 1))
    (hc : Tendsto (fun i => sz (C i) / d i) p (𝓝 1))
    (hs : Tendsto (fun i => sz (S i) / d i) p (𝓝 1))
    (hp : Tendsto (fun i => (plPassCount (L i) : ℝ) / (sz (R i)^2 * sz (C i))) p (𝓝 1)) :
    Tendsto (fun i => d i / (2:ℝ)^(binaryExponent (d i))) p (𝓝 1) := by
  apply tendsto_div_binary_of_windows
  intro α hα
  obtain ⟨ε,hε,H⟩ := partialLatinRoundScale α hα
  filter_upwards [hd,hL,eventually_plSize hd hr hε.1,eventually_plSize hd hc hε.1,
    eventually_plSize hd hs hε.1, hp.eventually_const_le (by linarith only [hε.1] : 1-ε < 1)]
    with i hi hLi hRi hCi hSi hPi
  have h0 := mul_pos (by linarith only [hε.2] : 0 < 1-ε) hi
  have hR := h0.trans_le hRi.1
  have hC := h0.trans_le hCi.1
  have hS := h0.trans_le hSi.1
  let : Nonempty (R i) := Fintype.card_pos_iff.mp (by exact_mod_cast hR)
  let : Nonempty (C i) := Fintype.card_pos_iff.mp (by exact_mod_cast hC)
  let : Nonempty (S i) := Fintype.card_pos_iff.mp (by exact_mod_cast hS)
  refine ⟨hi, H (R i) (C i) (S i) (L i) (d i) hi hLi hRi hCi hSi ?_⟩
  rw [mul_assoc]
  exact (le_div_iff₀ (mul_pos (sq_pos_of_pos hR) hC)).mp hPi

/-- For the near-plane application the scale is `√m`. Squaring the binary approximation
gives the needed relative support order `m / 4^k → 1`. -/
theorem tendsto_div_four_of_sqrt {ι : Type*} {p : Filter ι} (m k : ι → ℕ)
    (h : Tendsto (fun i => Real.sqrt (m i) / (2:ℝ)^(k i)) p (𝓝 1)) :
    Tendsto (fun i => (m i : ℝ) / (4:ℝ)^(k i)) p (𝓝 1) := by
  have hn (i : ι) : ((2:ℝ)^(k i))^2 = (4:ℝ)^(k i) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simpa only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), hn, one_pow] using h.pow 2

end
end E713.Latin
