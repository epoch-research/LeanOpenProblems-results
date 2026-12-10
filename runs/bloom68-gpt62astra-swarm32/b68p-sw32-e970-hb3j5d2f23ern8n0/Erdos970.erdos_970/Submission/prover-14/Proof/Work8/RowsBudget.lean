import Mathlib

/-! # Signed row budgets and unit rounding at passed nodes

The rejected mass is always measured with the **original** weights; the per-row
conclusion may use different weights and a different comparator. All constants in
`markovA` and `transferA` are chosen before the scales. A floor `-K₂ W` needs
`1 ≤ H` (or another fixed positive lower bound); a floor `-K₂ H W` does not.
-/

namespace Sec8.RowsBudget

noncomputable section

open Real

variable {ι : Type*}

/-- Threshold coefficient. The slack `1` avoids a zero threshold and the absolute
values allow signed numerical upper-bound parameters. -/
def markovA (K₁ K₂ K₃ ε : ℝ) : ℝ := 1 + (|K₁| + |K₂| * |K₃|) / ε

theorem markovA_pos {K₁ K₂ K₃ ε : ℝ} (hε : 0 < ε) : 0 < markovA K₁ K₂ K₃ ε := by
  unfold markovA
  positivity

/-- Good on equality; no division by a row weight, including at zero-weight rows. -/
def goodRows (D : Finset ι) (W err : ι → ℝ) (H A : ℝ) : Finset ι :=
  D.filter fun d => err d ≤ A * H * W d

@[simp] theorem mem_goodRows {D : Finset ι} {W err : ι → ℝ} {H A : ℝ} {d : ι} :
    d ∈ goodRows D W err H A ↔ d ∈ D ∧ err d ≤ A * H * W d := Finset.mem_filter

/-- The signed budget controls the tail after shifting to nonnegative summands. -/
theorem markov_filter_of_le [DecidableEq ι] (D : Finset ι) (W err : ι → ℝ)
    {K₁ K₂ K₃ H R ε : ℝ} (hH : 0 < H) (hR : 0 < R) (hε : 0 < ε)
    (hw : ∀ d ∈ D, 0 ≤ W d) (hs : ∑ d ∈ D, err d ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * H * W d ≤ err d) (ht : ∑ d ∈ D, W d ≤ K₃ * R) :
    ∑ d ∈ D \ goodRows D W err H (markovA K₁ K₂ K₃ ε), W d ≤ ε * R := by
  let A := markovA K₁ K₂ K₃ ε
  let bad := D \ goodRows D W err H A
  have ha : 0 < A := markovA_pos hε
  have hf' (d) (hd : d ∈ D) : 0 ≤ err d + |K₂| * H * W d := by
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K₂) hH.le) (hw d hd)
    linarith only [h, hf d hd]
  have hs' := hs.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self K₁) hH.le) hR.le
  have ht' := ht.trans <| mul_le_mul_of_nonneg_right (le_abs_self K₃) hR.le
  have hA : |K₁| + |K₂| * |K₃| ≤ A * ε := by
    dsimp [A, markovA]
    rw [add_mul, div_mul_cancel₀ _ hε.ne']
    linarith
  apply le_of_mul_le_mul_left (a := A * H) _ (mul_pos ha hH)
  calc
    A * H * ∑ d ∈ bad, W d = ∑ d ∈ bad, A * H * W d := Finset.mul_sum ..
    _ ≤ ∑ d ∈ bad, (err d + |K₂| * H * W d) := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdD, hn⟩ := Finset.mem_sdiff.mp hd
      have herr : A * H * W d ≤ err d := le_of_not_ge fun h => hn (mem_goodRows.mpr ⟨hdD,h⟩)
      exact le_add_of_le_of_nonneg herr (mul_nonneg (mul_nonneg (abs_nonneg _) hH.le) (hw d hdD))
    _ ≤ ∑ d ∈ D, (err d + |K₂| * H * W d) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun d hd _ => hf' d hd
    _ = (∑ d ∈ D, err d) + |K₂| * H * ∑ d ∈ D, W d := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ |K₁| * H * R + |K₂| * H * (|K₃| * R) :=
      add_le_add hs' (mul_le_mul_of_nonneg_left ht' (mul_nonneg (abs_nonneg _) hH.le))
    _ = (|K₁| + |K₂| * |K₃|) * H * R := by ring
    _ ≤ (A * ε) * H * R := by gcongr
    _ = A * H * (ε * R) := by ring

/-- Form with an output set for callers using a fitted-row interface. -/
theorem markov_good_of_le [DecidableEq ι] (D : Finset ι) (W err : ι → ℝ)
    {K₁ K₂ K₃ H R ε : ℝ} (hH : 0 < H) (hR : 0 < R) (hε : 0 < ε)
    (hw : ∀ d ∈ D, 0 ≤ W d) (hs : ∑ d ∈ D, err d ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * H * W d ≤ err d) (ht : ∑ d ∈ D, W d ≤ K₃ * R) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, W d) ≤ ε * R ∧
      ∀ d ∈ T, err d ≤ markovA K₁ K₂ K₃ ε * H * W d :=
  ⟨_, Finset.filter_subset .., markov_filter_of_le D W err hH hR hε hw hs hf ht,
    fun _ hd => (mem_goodRows.mp hd).2⟩

/-- Convert the natural, unscaled floor when `H ≥ 1`. -/
theorem scaled_floor {K₂ H W err : ℝ} (hH : 1 ≤ H) (hw : 0 ≤ W) (hf : -K₂ * W ≤ err) :
    -|K₂| * H * W ≤ err := by
  apply le_trans _ hf
  apply mul_le_mul_of_nonneg_right _ hw
  have h := le_mul_of_one_le_right (abs_nonneg K₂) hH
  linarith only [h, le_abs_self K₂]

theorem markov_good_unscaled [DecidableEq ι] (D : Finset ι) (W err : ι → ℝ)
    {K₁ K₂ K₃ H R ε : ℝ} (hH : 1 ≤ H) (hR : 0 < R) (hε : 0 < ε)
    (hw : ∀ d ∈ D, 0 ≤ W d) (hs : ∑ d ∈ D, err d ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * W d ≤ err d) (ht : ∑ d ∈ D, W d ≤ K₃ * R) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, W d) ≤ ε * R ∧
      ∀ d ∈ T, err d ≤ markovA K₁ K₂ K₃ ε * H * W d := by
  simpa only [markovA, abs_abs] using
    markov_good_of_le D W err (zero_lt_one.trans_le hH) hR hε hw hs
      (fun d hd => scaled_floor hH (hw d hd) (hf d hd)) ht

/-- Without an onset for `H`, the unscaled floor still gives a uniform coefficient
at scale `max 1 H`. `unscaled_obstruction` explains why `H` alone does not suffice. -/
theorem markov_good_unscaled_max [DecidableEq ι] (D : Finset ι) (W err : ι → ℝ)
    {K₁ K₂ K₃ H R ε : ℝ} (hH : 0 < H) (hR : 0 < R) (hε : 0 < ε)
    (hw : ∀ d ∈ D, 0 ≤ W d) (hs : ∑ d ∈ D, err d ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * W d ≤ err d) (ht : ∑ d ∈ D, W d ≤ K₃ * R) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, W d) ≤ ε * R ∧
      ∀ d ∈ T, err d ≤ markovA K₁ K₂ K₃ ε * max 1 H * W d := by
  have hb := hs.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self K₁) (le_max_right 1 H) hH.le (abs_nonneg _)) hR.le)
  simpa only [markovA, abs_abs] using
    markov_good_unscaled D W err (le_max_left 1 H) hR hε hw hb hf ht

/-- The factor `1/c` concerns only the retained-row target, not the rejected mass. -/
def transferA (A C c : ℝ) : ℝ := (A + |C|) / c

theorem transferA_quarter (A C : ℝ) : transferA A C (1/4) = 4 * (A + |C|) := by
  unfold transferA
  ring

/-- One signed target can be transferred to another signed target. -/
theorem transfer_row {err target W W' A C c H : ℝ} (hA : 0 ≤ A) (hc : 0 < c)
    (hH : 0 ≤ H) (hw : 0 ≤ W) (he : err ≤ A * H * W)
    (hm : target ≤ err + C * H * W) (hcw : c * W ≤ W') :
    target ≤ transferA A C c * H * W' := by
  calc
    target ≤ A * H * W + |C| * H * W := hm.trans (add_le_add he (by gcongr; exact le_abs_self C))
    _ = transferA A C c * H * (c * W) := by unfold transferA; field_simp
    _ ≤ transferA A C c * H * W' := by
      apply mul_le_mul_of_nonneg_left hcw
      unfold transferA
      positivity

/-- `err` and `target` can each have either sign. For an upper estimate take
`target = S' - base'`; for a lower estimate take `target = base' - S'`. -/
theorem markov_good_transfer [DecidableEq ι] (D : Finset ι) (W err W' target : ι → ℝ)
    {K₁ K₂ K₃ C c H R ε : ℝ} (hH : 0 < H) (hR : 0 < R) (hε : 0 < ε) (hc : 0 < c)
    (hw : ∀ d ∈ D, 0 ≤ W d) (hs : ∑ d ∈ D, err d ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * H * W d ≤ err d) (ht : ∑ d ∈ D, W d ≤ K₃ * R)
    (hm : ∀ d ∈ D, target d ≤ err d + C * H * W d) (hcw : ∀ d ∈ D, c * W d ≤ W' d) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, W d) ≤ ε * R ∧
      ∀ d ∈ T, target d ≤ transferA (markovA K₁ K₂ K₃ ε) C c * H * W' d := by
  obtain ⟨T,hTD,hbad,hgood⟩ := markov_good_of_le D W err hH hR hε hw hs hf ht
  exact ⟨T,hTD,hbad,fun d hd => transfer_row (markovA_pos hε).le hc hH.le (hw d (hTD hd))
    (hgood d hd) (hm d (hTD hd)) (hcw d (hTD hd))⟩

/-- Excess-over-base form: both the counts and the bases may change. -/
theorem markov_good_upper [DecidableEq ι] (D : Finset ι) (W S base W' S' base' : ι → ℝ)
    {K₁ K₂ K₃ C c H R ε : ℝ} (hH : 0 < H) (hR : 0 < R) (hε : 0 < ε) (hc : 0 < c)
    (hw : ∀ d ∈ D, 0 ≤ W d) (hs : ∑ d ∈ D, (S d - base d) ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * H * W d ≤ S d - base d) (ht : ∑ d ∈ D, W d ≤ K₃ * R)
    (hm : ∀ d ∈ D, S' d - base' d ≤ S d - base d + C * H * W d)
    (hcw : ∀ d ∈ D, c * W d ≤ W' d) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, W d) ≤ ε * R ∧
      ∀ d ∈ T, S' d ≤ base' d + transferA (markovA K₁ K₂ K₃ ε) C c * H * W' d := by
  obtain ⟨T,hTD,hbad,hgood⟩ := markov_good_transfer D W (fun d => S d - base d) W'
    (fun d => S' d - base' d) hH hR hε hc hw hs hf ht hm hcw
  exact ⟨T,hTD,hbad,fun d hd => by linarith only [hgood d hd]⟩

/-- Base-minus-count form. Monotonicity that *increases* the new count helps here. -/
theorem markov_good_lower [DecidableEq ι] (D : Finset ι) (W S base W' S' base' : ι → ℝ)
    {K₁ K₂ K₃ C c H R ε : ℝ} (hH : 0 < H) (hR : 0 < R) (hε : 0 < ε) (hc : 0 < c)
    (hw : ∀ d ∈ D, 0 ≤ W d) (hs : ∑ d ∈ D, (base d - S d) ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * H * W d ≤ base d - S d) (ht : ∑ d ∈ D, W d ≤ K₃ * R)
    (hm : ∀ d ∈ D, base' d - S' d ≤ base d - S d + C * H * W d)
    (hcw : ∀ d ∈ D, c * W d ≤ W' d) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, W d) ≤ ε * R ∧
      ∀ d ∈ T, base' d - transferA (markovA K₁ K₂ K₃ ε) C c * H * W' d ≤ S' d := by
  obtain ⟨T,hTD,hbad,hgood⟩ := markov_good_transfer D W (fun d => base d - S d) W'
    (fun d => base' d - S' d) hH hR hε hc hw hs hf ht hm hcw
  exact ⟨T,hTD,hbad,fun d hd => by linarith only [hgood d hd]⟩

/-- With only `H > 0` the assertion with floor `-W` is false. Take both Boolean
rows, `W = 1`, `err true = 1`, `err false = -1`, `R = 2`, `ε = 1/4`. -/
theorem unscaled_obstruction (A : ℝ) :
    ∃ H : ℝ, 0 < H ∧ (∑ d : Bool, if d then (1 : ℝ) else -1) = 0 ∧
      (¬ ∃ T : Finset Bool, (∑ _d ∈ Finset.univ \ T, (1 : ℝ)) ≤ (1/4 : ℝ) * 2 ∧
        ∀ d ∈ T, (if d then (1 : ℝ) else -1) ≤ A * H) := by
  let H : ℝ := 1 / (|A| + 1)
  have hv : 0 < |A| + 1 := by positivity
  have hsmall : A * H < 1 := by
    dsimp [H]
    rw [mul_one_div, div_lt_one hv]
    linarith only [le_abs_self A]
  refine ⟨H, one_div_pos.mpr hv, by simp, ?_⟩
  rintro ⟨T,hbad,hgood⟩
  have hn : true ∉ T := fun ht => hsmall.not_ge (by simpa using hgood true ht)
  have hh : true ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
  have hm := Finset.single_le_sum (f := fun _ : Bool => (1 : ℝ)) (fun _ _ => zero_le_one) hh
  linarith

/-! ## Scalar estimates. All lengths here are real, including casts of integer lengths. -/

/-- The original weight at the real level, or the decoder's weight at its length. -/
def logWeight (x : ℝ) : ℝ := x / (log x) ^ 2

/-- Plateau comparator for the square row. -/
def squareMain (x : ℝ) : ℝ := 2 * x / log x

theorem logWeight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ logWeight x :=
  div_nonneg hx (sq_nonneg _)

theorem logWeight_pos {x : ℝ} (hx : 1 < x) : 0 < logWeight x :=
  div_pos (zero_lt_one.trans hx) (sq_pos_of_pos (log_pos hx))

private theorem le_log_of_exp {a x : ℝ} (h : exp a ≤ x) : a ≤ log x :=
  (le_log_iff_exp_le ((exp_pos a).trans_le h)).2 h

theorem round_lengths {ℓ M : ℝ} (hℓ : 2 ≤ ℓ) (hd : |M - ℓ| ≤ 1) :
    ℓ / 2 ≤ M ∧ M ≤ 2 * ℓ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  constructor <;> linarith

/-- Logarithms differ by at most one; no differentiability argument is needed. -/
theorem round_log {ℓ M : ℝ} (hℓ : 2 ≤ ℓ) (hd : |M - ℓ| ≤ 1) : |log M - log ℓ| ≤ 1 := by
  obtain ⟨hl,hu⟩ := round_lengths hℓ hd
  have hx : 0 < ℓ := by linarith
  have hy : 0 < M := by linarith
  have h₁ := log_le_log hy hu
  have h₂ := log_le_log hx (show ℓ ≤ 2 * M by linarith)
  rw [log_mul (by norm_num) hx.ne'] at h₁
  rw [log_mul (by norm_num) hy.ne'] at h₂
  have htwo := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem weight_oneway {x y : ℝ} (hy : 0 ≤ y) (hlx : 3 ≤ log x) (hly : 0 < log y)
    (hd : log y ≤ log x + 1) (hxy : x ≤ 2 * y) : logWeight x ≤ 4 * logWeight y := by
  have hsq : (log y) ^ 2 ≤ 2 * (log x) ^ 2 := by
    have h := pow_le_pow_left₀ hly.le hd 2
    nlinarith only [h, hlx, mul_nonneg (by linarith only [hlx] : 0 ≤ log x - 3)
      (by linarith only [hlx] : 0 ≤ log x)]
  unfold logWeight
  rw [← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hly)]
  calc
    x * log y ^ 2 ≤ (2 * y) * (2 * log x ^ 2) := mul_le_mul hxy hsq (sq_nonneg _) (by linarith)
    _ = _ := by ring

/-- Multiplicative comparison even when only the *real level* is known to exceed `e⁴`. -/
theorem round_weights {ℓ M : ℝ} (hℓ : exp 4 ≤ ℓ) (hd : |M - ℓ| ≤ 1) :
    (1/4 : ℝ) * logWeight ℓ ≤ logWeight M ∧ logWeight M ≤ 4 * logWeight ℓ := by
  have hl := le_log_of_exp hℓ
  have h₂ : 2 ≤ ℓ := by linarith only [add_one_le_exp 4, hℓ]
  obtain ⟨hm₁,hm₂⟩ := round_lengths h₂ hd
  obtain ⟨h₁,h₂'⟩ := abs_le.mp (round_log h₂ hd)
  have h := weight_oneway (x := ℓ) (y := M) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  exact ⟨by linarith only [h], weight_oneway (by linarith) (by linarith) (by linarith)
    (by linarith) hm₂⟩

theorem round_weight_ratio {ℓ M : ℝ} (hℓ : exp 4 ≤ ℓ) (hd : |M - ℓ| ≤ 1) :
    1/4 ≤ logWeight M / logWeight ℓ ∧ logWeight M / logWeight ℓ ≤ 4 := by
  have hw := logWeight_pos (show 1 < ℓ by linarith only [add_one_le_exp 4, hℓ])
  exact ⟨(le_div_iff₀ hw).2 (round_weights hℓ hd).1, (div_le_iff₀ hw).2 (round_weights hℓ hd).2⟩

private theorem squareMain_ordered {x y : ℝ} (hx : exp 1 ≤ x) (hxy : x ≤ y) :
    |squareMain y - squareMain x| ≤ 2 * |y - x| := by
  have hx₀ := (exp_pos _).trans_le hx
  have hy₀ := hx₀.trans_le hxy
  have hl := le_log_of_exp hx
  have hx' : 0 < log x := zero_lt_one.trans_le hl
  have hlog := log_le_log hx₀ hxy
  have hy' := hx'.trans_le hlog
  have h := log_div_self_antitoneOn hx (hx.trans hxy) hxy
  have hmono : x / log x ≤ y / log y := (div_le_div_iff₀ hx' hy').2 (by
    linarith only [(div_le_div_iff₀ hy₀ hx₀).mp h])
  have htop := div_le_div_of_nonneg_left hy₀.le hx' hlog
  have hsmall := div_le_self (sub_nonneg.mpr hxy) hl
  simp only [squareMain, mul_div_assoc]
  rw [abs_of_nonneg (by linarith only [hmono]), abs_of_nonneg (sub_nonneg.mpr hxy)]
  rw [sub_div] at hsmall
  linarith only [htop,hsmall]

/-- A Lipschitz-2 estimate on `[e,∞)` for the entire square comparator. -/
theorem squareMain_lipschitz {x y : ℝ} (hx : exp 1 ≤ x) (hy : exp 1 ≤ y) :
    |squareMain y - squareMain x| ≤ 2 * |y - x| := by
  rcases le_total x y with h | h
  · exact squareMain_ordered hx h
  · rw [abs_sub_comm (squareMain y), abs_sub_comm y]
    exact squareMain_ordered hy h

theorem round_squareMain {ℓ M : ℝ} (hℓ : exp 4 ≤ ℓ) (hd : |M - ℓ| ≤ 1) :
    |squareMain M - squareMain ℓ| ≤ 2 := by
  have hl := le_log_of_exp hℓ
  have h₂ : 2 ≤ ℓ := by linarith only [add_one_le_exp 4, hℓ]
  have hm : 0 < M := by linarith only [(round_lengths h₂ hd).1,h₂]
  have hlog : 1 ≤ log M := by linarith only [hl,(abs_le.mp (round_log h₂ hd)).1]
  have h := squareMain_lipschitz ((exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 4)).trans hℓ)
    ((le_log_iff_exp_le hm).1 hlog)
  linarith only [h,hd]

/-- Elementary effective logarithmic absorption, valid for any natural power. -/
theorem log_pow_le_rpow (k : ℕ) {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    (log x) ^ k ≤ ((k.factorial : ℝ) / a ^ k) * x ^ a := by
  have h := pow_div_factorial_le_exp _ (mul_nonneg (log_nonneg hx) ha.le) k
  rw [← rpow_def_of_pos (zero_lt_one.trans_le hx) a, mul_pow] at h
  calc
    log x ^ k ≤ x ^ a * (k.factorial : ℝ) / a ^ k :=
      (le_div_iff₀ (pow_pos ha k)).2 ((div_le_iff₀ (by positivity)).mp h)
    _ = _ := by ring

/-- Explicit onset for `K log(x)^k ≤ η x^a`, with arbitrarily small `η > 0`. -/
def logOnset (k : ℕ) (K η a : ℝ) : ℝ :=
  exp (max 1 (K * (((k+1).factorial : ℝ) / a ^ (k+1)) / η))

theorem absorb_log_pow (k : ℕ) {K η a x : ℝ} (hη : 0 < η) (ha : 0 < a)
    (hx : logOnset k K η a ≤ x) : K * (log x) ^ k ≤ η * x ^ a := by
  let F := ((k+1).factorial : ℝ) / a ^ (k+1)
  have hF : 0 < F := by dsimp [F]; positivity
  have hl : max 1 (K * F / η) ≤ log x := le_log_of_exp hx
  have h₁ : 1 ≤ x := (one_le_exp (zero_le_one.trans (le_max_left 1 (K * F / η)))).trans hx
  have hKF := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hl)
  apply le_of_mul_le_mul_right (a := F) _ hF
  calc
    K * log x ^ k * F = K * F * log x ^ k := by ring
    _ ≤ (log x * η) * log x ^ k := mul_le_mul_of_nonneg_right hKF (pow_nonneg (log_nonneg h₁) _)
    _ = η * log x ^ (k+1) := by ring
    _ ≤ η * (F * x ^ a) := mul_le_mul_of_nonneg_left (log_pow_le_rpow (k+1) h₁ ha) hη.le
    _ = _ := by ring

/-- Explicit uniform onset for linear-log levels. -/
theorem level_bound {K η ℓ : ℝ} (hK : 0 ≤ K) (hη : 0 < η)
    (hℓ : exp (max 1 (48 * K / η)) ≤ ℓ) : K * (1 + log ℓ) ≤ η * logWeight ℓ := by
  have ht : 1 ≤ log ℓ := (le_max_left _ _).trans (le_log_of_exp hℓ)
  have hon : logOnset 3 (2*K) η 1 ≤ ℓ := by
    unfold logOnset
    norm_num [Nat.factorial]
    convert hℓ using 1
    ring_nf
  have hb := absorb_log_pow 3 hη (by norm_num : (0:ℝ) < 1) hon
  rw [rpow_one] at hb
  unfold logWeight
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le ht))]
  calc
    K * (1 + log ℓ) * log ℓ ^ 2 ≤ K * (2 * log ℓ) * log ℓ ^ 2 := by gcongr; linarith
    _ = 2*K * log ℓ ^ 3 := by ring
    _ ≤ _ := hb

theorem one_add_log_le_weight {ℓ : ℝ} (hℓ : exp 48 ≤ ℓ) : 1 + log ℓ ≤ logWeight ℓ := by
  have h := level_bound (K := 1) zero_le_one one_pos (by norm_num; exact hℓ)
  simpa only [one_mul] using h

private theorem multiplier_cost {K ℓ M m : ℝ} (hd : |M - ℓ| ≤ 1)
    (hm : |m| ≤ K * (1 + log ℓ)) : |M*m - ℓ*m| ≤ K * (1 + log ℓ) := by
  rw [← sub_mul, abs_mul]
  simpa only [one_mul] using mul_le_mul hd hm (abs_nonneg m) zero_le_one

/-- The level used to compute `m` stays real: only the multiplier changes. -/
theorem round_multiplier {K ℓ M m : ℝ} (hK : 0 ≤ K) (hℓ : exp 48 ≤ ℓ)
    (hd : |M - ℓ| ≤ 1) (hm : |m| ≤ K * (1 + log ℓ)) : |M*m - ℓ*m| ≤ K * logWeight ℓ :=
  (multiplier_cost hd hm).trans (mul_le_mul_of_nonneg_left (one_add_log_le_weight hℓ) hK)

/-- Replacing `K` by any requested positive loss `η` just raises the explicit onset. -/
theorem round_multiplier_small {K η ℓ M m : ℝ} (hK : 0 ≤ K) (hη : 0 < η)
    (hℓ : exp (max 1 (48 * K / η)) ≤ ℓ) (hd : |M - ℓ| ≤ 1)
    (hm : |m| ≤ K * (1 + log ℓ)) : |M*m - ℓ*m| ≤ η * logWeight ℓ :=
  (multiplier_cost hd hm).trans (level_bound hK hη hℓ)

/-- Rounding a positive-node cutoff inside a slightly wider power band. -/
theorem round_lower_band {ℓ M w : ℝ} (hℓ : exp 100 ≤ ℓ) (hd : |M - ℓ| ≤ 1)
    (hl : ℓ ^ (0.44 : ℝ) ≤ w) (hu : w ≤ ℓ ^ (0.46 : ℝ)) :
    M ^ (0.43 : ℝ) ≤ w ∧ w ≤ M ^ (0.47 : ℝ) := by
  have hlog := le_log_of_exp hℓ
  have h₂ : 2 ≤ ℓ := by linarith only [add_one_le_exp 100, hℓ]
  have hℓ₀ : 0 < ℓ := by linarith
  have hM₀ : 0 < M := by linarith only [h₂,(round_lengths h₂ hd).1]
  obtain ⟨h₁,h₂'⟩ := abs_le.mp (round_log h₂ hd)
  constructor
  · apply le_trans _ hl
    rw [rpow_def_of_pos hM₀, rpow_def_of_pos hℓ₀, exp_le_exp]
    linarith only [hlog,h₂']
  · apply hu.trans
    rw [rpow_def_of_pos hM₀, rpow_def_of_pos hℓ₀, exp_le_exp]
    linarith only [hlog,h₁]

/-- At a negative passed node the old cutoff stays strictly ABOVE the new square. -/
theorem round_above_square {ℓ M q : ℝ} (hℓ : exp 100 ≤ ℓ) (hd : |M - ℓ| ≤ 1)
    (hq : ℓ ^ (0.54 : ℝ) ≤ q) : √M < q := by
  have hlog := le_log_of_exp hℓ
  have h₂ : 2 ≤ ℓ := by linarith only [add_one_le_exp 100, hℓ]
  have hℓ₀ : 0 < ℓ := by linarith
  have hM₀ : 0 < M := by linarith only [h₂,(round_lengths h₂ hd).1]
  apply lt_of_lt_of_le _ hq
  rw [sqrt_eq_rpow, rpow_def_of_pos hM₀, rpow_def_of_pos hℓ₀, exp_lt_exp]
  linarith only [hlog,(abs_le.mp (round_log h₂ hd)).2]

/-! ## Uniform interface at the passed-node scale -/

/-- `M` may be the cast of any actual interval length, not just a specified floor. -/
structure PassedScale (L B ℓ M : ℝ) : Prop where
  lo : L ^ B ≤ ℓ
  hi : ℓ ≤ L ^ (1.1 * B)
  close : |M - ℓ| ≤ 1

/-- A sufficient onset simultaneous for *all* `B ≥ 1` and for the usual `H = log L`. -/
theorem passed_onset {L B : ℝ} (hL : exp 100 ≤ L) (hB : 1 ≤ B) :
    exp 100 ≤ L ^ B ∧ 1 ≤ log L := by
  have hl : 1 ≤ L := by linarith only [add_one_le_exp 100,hL]
  have h := rpow_le_rpow_of_exponent_le hl hB
  rw [rpow_one] at h
  exact ⟨hL.trans h, by linarith only [le_log_of_exp hL]⟩

/-- Frequently used projections from a single passed scale. -/
structure RoundedNode (L B ℓ M : ℝ) : Prop where
  length : L ^ B / 2 ≤ M ∧ M ≤ 2 * L ^ (1.1 * B)
  weight_nonneg : 0 ≤ logWeight ℓ
  weights : (1/4 : ℝ) * logWeight ℓ ≤ logWeight M ∧ logWeight M ≤ 4 * logWeight ℓ
  square : |squareMain M - squareMain ℓ| ≤ logWeight ℓ
  multiplier {K m : ℝ} : 0 ≤ K → |m| ≤ K * (1 + log ℓ) → |M*m - ℓ*m| ≤ K * logWeight ℓ
  lower_band {w : ℝ} : ℓ ^ (0.44 : ℝ) ≤ w → w ≤ ℓ ^ (0.46 : ℝ) →
    M ^ (0.43 : ℝ) ≤ w ∧ w ≤ M ^ (0.47 : ℝ)
  above_square {q : ℝ} : ℓ ^ (0.54 : ℝ) ≤ q → √M < q

theorem PassedScale.rounded {L B ℓ M : ℝ} (h : PassedScale L B ℓ M) (hon : exp 100 ≤ L ^ B) :
    RoundedNode L B ℓ M := by
  have hl := hon.trans h.lo
  have h₄ := (exp_le_exp.mpr (by norm_num : (4:ℝ) ≤ 100)).trans hl
  have h₄₈ := (exp_le_exp.mpr (by norm_num : (48:ℝ) ≤ 100)).trans hl
  have h₂ : 2 ≤ ℓ := by linarith only [add_one_le_exp 100,hl]
  obtain ⟨hlM,huM⟩ := round_lengths h₂ h.close
  refine ⟨⟨?_,?_⟩, logWeight_nonneg (by linarith), round_weights h₄ h.close,
    (round_squareMain h₄ h.close).trans ?_, fun hK hm => round_multiplier hK h₄₈ h.close hm,
    round_lower_band hl h.close, round_above_square hl h.close⟩
  · linarith only [h.lo,hlM]
  · linarith only [h.hi,huM]
  · linarith only [le_log_of_exp hl,one_add_log_le_weight h₄₈]

/-- Family bridge. `H` is common to all rows, *not* `log (ℓ d)`. Both the floor
and the one-sided transfer cost here are in unscaled units `logWeight (ℓ d)`. -/
theorem passed_rows_of_le [DecidableEq ι] (D : Finset ι) (ℓ M err target : ι → ℝ)
    {L B H R K₁ K₂ K₃ C ε : ℝ} (hon : exp 100 ≤ L ^ B) (hH : 1 ≤ H) (hR : 0 < R) (hε : 0 < ε)
    (hn : ∀ d ∈ D, PassedScale L B (ℓ d) (M d)) (hs : ∑ d ∈ D, err d ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * logWeight (ℓ d) ≤ err d) (ht : ∑ d ∈ D, logWeight (ℓ d) ≤ K₃ * R)
    (hm : ∀ d ∈ D, target d ≤ err d + C * logWeight (ℓ d)) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, logWeight (ℓ d)) ≤ ε * R ∧
      ∀ d ∈ T, target d ≤ transferA (markovA K₁ K₂ K₃ ε) C (1/4) * H * logWeight (M d) := by
  have hr (d) (hd : d ∈ D) := (hn d hd).rounded hon
  obtain ⟨T,hTD,hbad,hgood⟩ := markov_good_unscaled D (fun d => logWeight (ℓ d)) err hH hR hε
    (fun d hd => (hr d hd).weight_nonneg) hs hf ht
  refine ⟨T,hTD,hbad,fun d hd => ?_⟩
  have hnd := hr d (hTD hd)
  have hc := mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hH))
    hnd.weight_nonneg
  have hmove := (hm d (hTD hd)).trans (add_le_add le_rfl hc)
  simpa only [transferA, abs_abs] using transfer_row (markovA_pos hε).le
    (by norm_num : (0:ℝ) < 1/4) (zero_le_one.trans hH) hnd.weight_nonneg (hgood d hd) hmove hnd.weights.1

/-- Positive lower-sieve row: the comparator is `M * m(ℓ,w)` with the **same real
level** as in the aggregate. Re-evaluating `m` at another level needs a separate
one-sided estimate, which can be included in `passed_rows_of_le`. -/
theorem passed_excess_rows [DecidableEq ι] (D : Finset ι) (ℓ M m S : ι → ℝ)
    {L B H R K₁ K₂ K₃ K ε : ℝ} (hon : exp 100 ≤ L ^ B) (hH : 1 ≤ H) (hR : 0 < R) (hε : 0 < ε)
    (hn : ∀ d ∈ D, PassedScale L B (ℓ d) (M d)) (hK : 0 ≤ K)
    (hm : ∀ d ∈ D, |m d| ≤ K * (1 + log (ℓ d))) (hs : ∑ d ∈ D, (S d - ℓ d*m d) ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * logWeight (ℓ d) ≤ S d - ℓ d*m d)
    (ht : ∑ d ∈ D, logWeight (ℓ d) ≤ K₃ * R) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, logWeight (ℓ d)) ≤ ε * R ∧
      ∀ d ∈ T, S d ≤ M d*m d + transferA (markovA K₁ K₂ K₃ ε) K (1/4) * H * logWeight (M d) := by
  obtain ⟨T,hTD,hbad,hgood⟩ := passed_rows_of_le D ℓ M (fun d => S d - ℓ d*m d)
    (fun d => S d - M d*m d) hon hH hR hε hn hs hf ht (C := K) (fun d hd => by
      linarith only [(abs_le.mp (((hn d hd).rounded hon).multiplier hK (hm d hd))).1])
  exact ⟨T,hTD,hbad,fun d hd => by linarith only [hgood d hd]⟩

/-- Negative passed row: the true square cutoff can only increase the count. `hmono`
requires just this one comparison of counts, not antitonicity on all real cutoffs. -/
theorem passed_square_rows [DecidableEq ι] (D : Finset ι) (ℓ M q S Ssq : ι → ℝ)
    {L B H R K₁ K₂ K₃ ε : ℝ} (hon : exp 100 ≤ L ^ B) (hH : 1 ≤ H) (hR : 0 < R) (hε : 0 < ε)
    (hn : ∀ d ∈ D, PassedScale L B (ℓ d) (M d)) (hq : ∀ d ∈ D, ℓ d ^ (0.54 : ℝ) ≤ q d)
    (hmono : ∀ d ∈ D, √(M d) ≤ q d → S d ≤ Ssq d)
    (hs : ∑ d ∈ D, (squareMain (ℓ d) - S d) ≤ K₁ * H * R)
    (hf : ∀ d ∈ D, -K₂ * logWeight (ℓ d) ≤ squareMain (ℓ d) - S d)
    (ht : ∑ d ∈ D, logWeight (ℓ d) ≤ K₃ * R) :
    ∃ T ⊆ D, (∑ d ∈ D \ T, logWeight (ℓ d)) ≤ ε * R ∧
      ∀ d ∈ T, squareMain (M d) - transferA (markovA K₁ K₂ K₃ ε) 1 (1/4) * H * logWeight (M d) ≤ Ssq d := by
  obtain ⟨T,hTD,hbad,hgood⟩ := passed_rows_of_le D ℓ M (fun d => squareMain (ℓ d) - S d)
    (fun d => squareMain (M d) - Ssq d) hon hH hR hε hn hs hf ht (C := 1) (fun d hd => by
      have hr := (hn d hd).rounded hon
      linarith only [(abs_le.mp hr.square).2,hmono d hd (hr.above_square (hq d hd)).le])
  exact ⟨T,hTD,hbad,fun d hd => by linarith only [hgood d hd]⟩

end

end Sec8.RowsBudget
