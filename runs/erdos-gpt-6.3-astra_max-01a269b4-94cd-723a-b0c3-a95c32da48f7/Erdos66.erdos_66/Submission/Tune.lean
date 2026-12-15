import Submission.ClockBase

/-! Choosing the tail bounds and accuracy parameters at each clock level. -/
namespace Erdos66.Clock
open Filter Real
open scoped Topology
noncomputable section

/-- With no lower bound on the mean parameter `U`, first choose the cutoff and
exponential tilt, then shrink `U` to absorb their cost. -/
theorem small_setup (β ε Z : ℝ) (hb : 0 < β) (he : 0 < ε) (hz : 0 < Z) (W : ℕ)
    (hw : 0 < W) : ∃ (U lam : ℝ) (K : ℕ), U ≤ ε ∧ TailSetup β ε Z U lam K W := by
  let K := ⌈100 * (Z + β) / β⌉₊
  let lam := 1000 * Z / ε
  have hk : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hl : 0 < lam := by unfold lam; positivity
  let C := lam * (K : ℝ) * W * exp (lam * K * W)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨min ε (ε / 1000 / C), lam, K, min_le_left .., hb, he, hz, by positivity,
    hl, hk, hw, (div_le_iff₀ hb).mp (Nat.le_ceil _), ?_, ?_⟩
  · exact (div_mul_cancel₀ _ he.ne').symm.le
  · exact (le_div_iff₀' hc).mp (min_le_right ..)

/-- For the fixed mean bound `200`, the square-root choice of accuracy makes
`lam * K * W` much smaller than the accuracy itself. -/
private lemma main_setup {β : ℝ} (hb : 0 < β) (he' : 10^13 * √β ≤ 1) :
    ∃ lam K, TailSetup β (10^13 * √β) (100 * β) 200 lam K 4 := by
  let ε := 10^13 * √β
  have he : 0 < ε := by unfold ε; positivity
  let lam := 100000 * β / ε
  have hl : 0 < lam := by unfold lam; positivity
  refine ⟨lam, 100000, hb, he, by positivity, by norm_num, hl, by decide, by decide, ?_, ?_, ?_⟩
  · push_cast
    linarith only [hb]
  · unfold lam
    rw [div_mul_cancel₀ _ he.ne']
    exact le_of_eq (by ring)
  · push_cast
    let x := lam * 100000 * 4
    have hx : x ≤ ε / 1000000 := by
      unfold x lam
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ he]
      unfold ε
      nlinarith only [hb, sq_sqrt hb.le]
    have hx1 : x ≤ 1 := by
      change ε ≤ 1 at he'
      linarith only [hx, he']
    have hexp : exp x ≤ 3 := (exp_le_exp.mpr hx1).trans exp_one_lt_three.le
    calc
      x * exp x * 200 ≤ ε / 1000000 * 3 * 200 := by gcongr
      _ ≤ ε / 1000 := by linarith only [he]

private lemma choose_radius {V : ℝ} (hv : 0 < V) :
    ∃ R : ℕ, 1 ≤ R ∧ 1000000 * exp (-(R:ℝ) / 8) ≤ V := by
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.atTop_div_const (by norm_num : (0:ℝ) < 8) tendsto_natCast_atTop_atTop)).const_mul
      1000000
  simp only [Function.comp_def, mul_zero, ← neg_div] at ht
  exact ((eventually_ge_atTop 1).and (ht.eventually_le_const hv)).exists

/-- For fixed width, both powers approach one as `η` decreases to zero. -/
private lemma choose_eta {δ : ℝ} (hd : 0 < δ) (L : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 1 - δ ≤ (1 - η)^L ∧ (1 + η)^L ≤ 1 + δ := by
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  have hlo : Tendsto (fun x : ℝ ↦ (1 - x)^L) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ht.const_sub 1).pow L
  have hhi : Tendsto (fun x : ℝ ↦ (1 + x)^L) (𝓝[>] 0) (𝓝 1) := by
    simpa using (ht.const_add 1).pow L
  refine Eventually.exists (f := 𝓝[>] (0:ℝ)) ?_
  filter_upwards [eventually_mem_nhdsWithin, ht.eventually_le_const zero_lt_one,
    hlo.eventually_const_le (sub_lt_self 1 hd), hhi.eventually_le_const (lt_add_of_pos_right 1 hd)]
    with η hη hη' hm hp
  exact ⟨hη, hη', hm, hp⟩

/-- Choose the small means before fixing `R`, and then fix the error and
exceptional-set parameters depending on `R` and the width. -/
private lemma make_scale (β : ℝ) (L : ℕ) (hb : 0 < β) (hb' : β ≤ 1/1000)
    (he' : 10^13 * √β ≤ 1) (hL : 1 ≤ L) :
    ∃ q : Scale, (q.β = β ∧ q.L = L) ∧ q.ε = 10^13 * √β := by
  let ε := 10^13 * √β
  have he : 0 < ε := by unfold ε; positivity
  have hw : 0 < 4 * 2^L := by positivity
  obtain ⟨U, lamU, KU, hu', hU⟩ := small_setup β ε (100 * β) hb he (by positivity) _ hw
  obtain ⟨V, lamV, KV, hv', hV⟩ := small_setup β ε 5 hb he (by norm_num) _ hw
  obtain ⟨R, hR, far⟩ := choose_radius hV.u
  let D := (R+1:ℝ) * 10000
  have hD : 0 < D := by unfold D; positivity
  let δ := min (1/1000) ((ε / D)^2)
  have hd : 0 < δ := by unfold δ; positivity
  have err : D * √δ ≤ ε :=
    (le_div_iff₀' hD).mp (sqrt_le_iff.mpr ⟨by positivity, min_le_right ..⟩)
  obtain ⟨η, hf, hf', flatLo, flatHi⟩ := choose_eta hd L
  let C := 100000 * (R+1:ℝ) * (L+1:ℝ)
  have hC : 0 < C := by unfold C; positivity
  let q : Scale := {
    β, ε, L, R, δ, η, ρ := U / C, U, V, hb, hb', he, he', hL, hR, hd
    hd' := min_le_left ..
    err, hf, hf', flatLo, flatHi
    hr := div_pos hU.u hC
    hU := hU.u
    hV := hV.u
    hv', hu'
    excep := (le_div_iff₀' hC).mp le_rfl
    far
    mainTail := main_setup hb he'
    badTail := ⟨lamU, KU, hU⟩
    midTail := ⟨lamV, KV, hV⟩ }
  exact ⟨q, ⟨rfl, rfl⟩, rfl⟩

theorem scales : Scales := by
  let ε (u : ℕ) := 10^13 * √(1 / (u : ℝ))
  have hb : Tendsto (fun u : ℕ ↦ (1:ℝ) / u) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have he : Tendsto ε atTop (𝓝 0) := by simpa [ε] using hb.sqrt.const_mul (10^13)
  have good : ∀ᶠ u in atTop, ∃ q : Scale, Shape q u ∧ q.ε = ε u := by
    filter_upwards [eventually_gt_atTop 0, hb.eventually_le_const (by norm_num : (0:ℝ) < 1/1000),
      he.eventually_le_const zero_lt_one] with u hu hβ hε
    exact make_scale (1 / (u:ℝ)) (width u) (by positivity) hβ hε
      (Nat.succ_le_of_lt (by unfold width; positivity))
  -- Freeze the finitely many earlier levels at the first available choice.
  obtain ⟨n, hn⟩ := eventually_atTop.1 good
  choose f hf hfε using fun u : ℕ ↦ hn (max u n) (le_max_right ..)
  refine ⟨f, he.congr' ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop n] with u hu
    rw [hfε, max_eq_left hu]
  · filter_upwards [eventually_ge_atTop n] with u hu
    simpa only [max_eq_left hu] using hf u

end
end Erdos66.Clock
