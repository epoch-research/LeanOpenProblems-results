import Submission.Chart5
/-! # An interval of forbidden scales for near-optimal selector-free planes -/
namespace Plane713
open SimpleGraph Finset Fintype Function Filter
open scoped Classical

/-- A table rounding statement with tolerance `ε` down to some finite-size cutoff `L`. -/
def TableRounding (ε : ℝ) (L : ℕ) : Prop :=
  ∀ d : ℕ, L ≤ d → ∀ T : AlmostTable d, (1-16*ε)*(d:ℝ)^2 ≤ #T.used →
    (#T.badTriples:ℝ) ≤ 64*ε*(d:ℝ)^3 → ∃ p : ℕ, (9/10:ℝ)*d ≤ 2^p ∧ (2:ℝ)^p ≤ (11/10:ℝ)*d

/-- Orders whose square-roots lie in multiplicative gaps between consecutive powers of two. -/
def gapOrder (k : ℕ) := (3*2^k)^2

/-- The allowed 10%-uncertainty window about the chosen order. -/
def InWindow (k M : ℕ) := 9 * gapOrder k ≤ 10*M ∧ 10*M ≤ 11*gapOrder k

theorem inWindow_self (k : ℕ) : InWindow k (gapOrder k) := by unfold InWindow; omega

theorem gapOrder_tendsto : Tendsto gapOrder atTop atTop := by
  exact (Filter.tendsto_atTop_mono (fun k ↦ show 2^k ≤ gapOrder k by
    dsimp [gapOrder]; nlinarith only [Nat.one_le_pow k 2 (by decide),Nat.mul_le_mul (Nat.one_le_pow k 2 (by decide)) (le_refl (2^k))])
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))))

private theorem sqrt_of_window {k M : ℕ} (h : InWindow k M) :
    (27/10:ℝ)*(2:ℝ)^k ≤ Real.sqrt M ∧ Real.sqrt M ≤ (33/10:ℝ)*(2:ℝ)^k := by
  obtain ⟨hl,hu⟩ := h
  have hl' : 9 * (3*(2:ℝ)^k)^2 ≤ 10*(M:ℝ) := by exact_mod_cast hl
  have hu' : 10*(M:ℝ) ≤ 11*(3*(2:ℝ)^k)^2 := by exact_mod_cast hu
  have hpos : 0 < (2:ℝ)^k := by positivity
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M)
  constructor
  · apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    nlinarith only [hsq,hl',sq_nonneg ((2:ℝ)^k)]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith only [hsq,hu',sq_nonneg ((2:ℝ)^k)]

private theorem not_pow_window {k d p : ℕ} {R ε : ℝ} (hε : ε≤1/200)
    (hr : (27/10:ℝ)*(2:ℝ)^k ≤ R ∧ R≤(33/10:ℝ)*(2:ℝ)^k)
    (hd : R≤d ∧ (d:ℝ)≤(1+4*ε)*R)
    (hp : (9/10:ℝ)*d ≤ (2:ℝ)^p ∧ (2:ℝ)^p ≤ (11/10:ℝ)*d) : False := by
  have hz : 0<(2:ℝ)^k := by positivity
  have hR : 0≤R := by linarith [hr.1]
  have hu : (d:ℝ)≤51/50*R := by nlinarith only [hd.2,mul_le_mul_of_nonneg_right hε hR]
  rcases le_or_gt p (k+1) with h|h
  · have hs : (2:ℝ)^p ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at hs
    linarith [hs,hr.1,hd.1,hp.1]
  · have hs : (2:ℝ)^(k+2) ≤ 2^p := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at hs; norm_num1 at hs
    linarith [hs,hr.2,hp.2]

/-- A complete nonempty window of orders where the normalized edge bound stays strictly
below the extremal quadrangle coefficient, assuming only the finite table-rounding theorem. -/
theorem gap_of_rounding {ε : ℝ} {L : ℕ} (hε : 0<ε) (hRound : TableRounding ε L) :
    ∃ γ : ℝ, 0<γ ∧ γ<1 ∧ ∃ K : ℕ, ∀ k≥K, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      LinearInc G → concreteNF.Free G → InWindow k (card V) →
        2*(#G.edgeFinset:ℝ) < (1-γ)*Real.sqrt (card V)^3 := by
  let η := min ε (1/200:ℝ)
  have hp : 0<η := lt_min hε (by norm_num)
  have hh : η≤1/200 := min_le_right ..
  have hε' : η≤ε := min_le_left ..
  have h01 : η^4 ≤ η := by simpa using pow_le_pow_of_le_one hp.le (by linarith : η ≤ 1) (show 1≤4 by decide)
  let γ : ℝ := η^4/16
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (max (L:ℝ) (100/η^4)) (by norm_num : (1:ℝ)<2)
  refine ⟨γ,by dsimp [γ]; positivity,by dsimp [γ]; linarith, K, ?_⟩
  intro k hk V _ G hlin hF hw
  have hr := sqrt_of_window hw
  have hmk : max (L:ℝ) (100/η^4) ≤ (2:ℝ)^k := hK.le.trans (pow_le_pow_right₀ (by norm_num) hk)
  have hRk : (2:ℝ)^k ≤ Real.sqrt (card V) := by linarith only [hr.1,pow_pos (by norm_num : (0:ℝ)<2) k]
  have hL : (L:ℝ) ≤ Real.sqrt (card V) := (le_max_left ..).trans (hmk.trans hRk)
  have hlarge : 100 ≤ η^4*Real.sqrt (card V) := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp ((le_max_right ..).trans (hmk.trans hRk))
  by_contra! he
  obtain ⟨d,hd,hd',T,hT,hB⟩ := chart_any_order hlin hF hp (by linarith) hlarge he
  obtain ⟨p,hp₁,hp₂⟩ := hRound d (by exact_mod_cast hL.trans hd) T
    (by nlinarith only [hT,mul_le_mul_of_nonneg_right hε' (sq_nonneg (d:ℝ))])
    (by nlinarith only [hB,mul_le_mul_of_nonneg_right hε' (pow_nonneg (Nat.cast_nonneg (α:=ℝ) d) 3)])
  exact not_pow_window hh hr ⟨hd,hd'⟩ ⟨hp₁,hp₂⟩

/-- Relate the four-cycle presentation used in Mathlib to the linear-incidence form. -/
theorem linear_of_cycle4_free {V : Type*} {G : SimpleGraph V} (h : (cycleGraph 4).Free G) : LinearInc G := by
  intro a b x y hab hax hbx hay hby
  by_contra hxy
  let f : Fin 4 → V := ![a,x,b,y]
  have hm : ∀ {i j}, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j ha; fin_cases i <;> fin_cases j <;> first | exfalso; exact (by decide : ¬_) ha | dsimp [f]; assumption | dsimp [f]; exact Adj.symm (by assumption)
  have hinj : Injective f := by
    have ha := hax.ne; have hb := hbx.ne; have hc := hay.ne; have hd := hby.ne
    intro i j he; fin_cases i <;> fin_cases j <;> first | rfl | dsimp [f] at he; grind
  exact h ⟨⟨⟨f,hm⟩, hinj⟩⟩
#print axioms gap_of_rounding
end Plane713
