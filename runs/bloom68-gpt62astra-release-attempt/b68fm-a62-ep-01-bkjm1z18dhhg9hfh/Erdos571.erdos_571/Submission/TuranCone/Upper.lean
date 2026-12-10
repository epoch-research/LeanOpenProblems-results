import Submission.TuranCone.Extend
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Ordinary Erdős–Simonovits densification, with reciprocal defect `σ`. -/
namespace TuranCone
open SimpleGraph Filter Asymptotics
variable {W : Type*}

/-- The ordinary extremal upper bound at reciprocal defect `σ`. -/
abbrev Upper (H : SimpleGraph W) (σ : ℝ) : Prop := IsBigO atTop
  (fun n : ℕ ↦ (extremalNumber n H : ℝ)) (fun n : ℕ ↦ (n : ℝ)^(2-1/σ))

/-- An upper bound passes from a graph to any graph it contains. -/
theorem upper_of_contained {W' : Type*} {F : SimpleGraph W'} {H : SimpleGraph W}
    (h : F ⊑ H) {σ : ℝ} (hu : Upper H σ) : Upper F σ := by
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp hu
  refine isBigO_iff'.mpr ⟨C,hC,?_⟩
  filter_upwards [hb] with n hn
  simpa only [Real.norm_eq_abs, Nat.abs_cast] using
    (show (extremalNumber n F : ℝ) ≤ C*‖(n : ℝ)^(2-1/σ)‖ from
      (Nat.cast_le.mpr h.extremalNumber_le).trans (by simpa only [Real.norm_eq_abs, Nat.abs_cast] using hn))

/-- The real-power calculation underlying the exponent step. -/
private lemma solve_scale {σ C n k E : ℝ} (hσ : 1 ≤ σ) (hC : 0 < C) (hn : 0 < n) (hk : 1 ≤ k)
    (hm : k^3 ≤ n*(E+k)) (he : E ≤ C*(2*k)^(2-1/σ)) :
    k ≤ (C*2^(2-1/σ)+1)^(σ/(σ+1)) * n^(σ/(σ+1)) := by
  let α := 2-1/σ
  let δ := σ/(σ+1)
  have hs : 0 < σ := by linarith
  have hd : 0 < δ := div_pos hs (by linarith)
  have hα : 1 ≤ α := by dsimp [α]; linarith [(div_le_one hs).mpr hσ]
  have hk₀ : 0 < k := by linarith
  have hlin : k ≤ k^α := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk hα
  have hexp : (1+1/σ) * δ = 1 := by dsimp [δ]; field_simp
  have h3 : k^(1+1/σ) * k^α = k^3 := by
    rw [← Real.rpow_add hk₀, show 1+1/σ+α = (3:ℝ) by dsimp [α]; ring]; norm_num
  have hstep : k^(1+1/σ) ≤ n*(C*2^α+1) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hk₀ α)
    calc _ = k^3 := h3
         _ ≤ _ := hm
         _ ≤ n*(C*(2*k)^α+k^α) := by gcongr
         _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hk₀.le]; ring
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hk₀.le _) hstep hd.le
  rw [← Real.rpow_mul hk₀.le, hexp, Real.rpow_one, Real.mul_rpow hn.le (by positivity), mul_comm] at hp
  exact hp

/-- **Ordinary coning upper bound.** The old graph has a specified proper
bicoloring and is preconnected (in particular a connected bipartite graph
qualifies). No coloring or degree condition is imposed on the extremal hosts. -/
theorem cone_isBigO {H : SimpleGraph W} {c : W → Bool} (hc : Proper H c) (hH : H.Preconnected)
    {σ : ℝ} (hσ : 1 ≤ σ) (hu : Upper H σ) : Upper (cone H c) (σ+1) := by
  classical
  obtain ⟨C,hC,hb⟩ := isBigO_iff'.mp hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  let δ := σ/(σ+1)
  let D := (C * 2^(2-1/σ) + 1)^δ
  let M := max N 1
  have hs : 0 < σ := by linarith
  have hδ : 0 ≤ δ := div_nonneg hs.le (by linarith)
  have heq : 2 - 1/(σ+1) = 1+δ := by dsimp [δ]; field_simp; ring
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine isBigO_iff.mpr ⟨8*((M:ℝ)+D+1), eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)]
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hpow := Real.one_le_rpow hnR hδ
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg (V := Fin n) _ (by positivity)).mpr
  intro G _ hf
  let k := G.edgeFinset.card / (8*n)
  have he : (G.edgeFinset.card : ℝ) ≤ 8*n*((k:ℝ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ G.edgeFinset.card (show 0 < 8*n by omega)).le
  have hbound : (k:ℝ) ≤ ((M:ℝ)+D)*(n:ℝ)^δ := by
    by_cases hk : M ≤ k
    · have hk1 : 1 ≤ k := (le_max_right ..).trans hk
      have hinput := hN (2*k) (le_trans ((le_max_left ..).trans hk) (by omega))
      simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ (2:ℝ)*k by positivity) _),
        Nat.cast_mul, Nat.cast_ofNat] at hinput
      have hm := finite_cone_bound G hc hH hf (Fintype.card_fin n) hn hk1 (k := k)
        (by rw [mul_comm (8*n) k]; exact Nat.div_mul_le_self ..)
      have hp : (k:ℝ) ≤ D*(n:ℝ)^δ := solve_scale (E := (extremalNumber (2*k) H : ℝ)) hσ hC hn₀ (by exact_mod_cast hk1) (by exact_mod_cast hm) hinput
      exact hp.trans (by gcongr; linarith [M.cast_nonneg (α := ℝ)])
    · have hsmall : (k:ℝ) ≤ M := by exact_mod_cast (le_of_not_ge hk)
      calc _ ≤ (M:ℝ) := hsmall
           _ ≤ (M:ℝ)+D := by linarith
           _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow
  rw [heq, Real.rpow_add hn₀, Real.rpow_one]
  calc _ ≤ _ := he
       _ ≤ (8*(n:ℝ))*(((M:ℝ)+D)*(n:ℝ)^δ + (n:ℝ)^δ) := by gcongr
       _ = _ := by ring

/-- The one-step result with mathlib's bundled bicoloring and literal big-O
statement. Either proper bicoloring of the connected input can be used. -/
theorem ordinary_cone_upper {H : SimpleGraph W} (hH : H.Connected) (c : H.Coloring Bool)
    {σ : ℝ} (hσ : 1 ≤ σ)
    (hu : IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(2-1/σ))) :
    IsBigO atTop (fun n : ℕ ↦ (extremalNumber n (cone H c) : ℝ))
      (fun n : ℕ ↦ (n:ℝ)^(2-1/(σ+1))) :=
  cone_isBigO (fun _ _ e ↦ c.valid e) hH.preconnected hσ hu

end TuranCone
