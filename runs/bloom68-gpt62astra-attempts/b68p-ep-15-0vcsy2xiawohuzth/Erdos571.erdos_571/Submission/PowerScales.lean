import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-! Lower bounds for extremal numbers from witnesses at geometric scales. -/

namespace Erdos571.Power

open Filter SimpleGraph

/-- Padding a host by isolated vertices cannot create a copy of a graph without isolates. -/
private theorem free_map_of_no_isolates {V W U : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (hH : ∀ v, ∃ w, H.Adj v w) (hf : H.Free G) (e : W ↪ U) : H.Free (G.map e) := by
  rintro ⟨f⟩
  have hpre (v : V) : ∃ x, e x = f v := by
    obtain ⟨w, hvw⟩ := hH v
    obtain ⟨x, _, _, hx, _⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hvw)
    exact ⟨x, hx⟩
  choose g hg using hpre
  apply hf
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro v w hvw
    apply (map_adj_apply (f := e)).mp
    simpa only [hg, Copy.toHom_apply] using f.toHom.map_adj hvw
  · intro v w h
    exact f.injective ((hg v).symm.trans ((congrArg e h).trans (hg w)))

/-- For a forbidden graph without isolates the extremal number is monotone in host size. -/
theorem extremalNumber_monotone_of_no_isolates {V : Type*} {H : SimpleGraph V}
    (hH : ∀ v, ∃ w, H.Adj v w) : Monotone (fun n ↦ extremalNumber n H) := by
  classical
  intro m n hmn
  let e := Fin.castLEEmb hmn
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G inst hf
  calc
    G.edgeFinset.card = (G.map e).edgeFinset.card := by
      convert! (card_edgeFinset_map e G).symm
    _ ≤ extremalNumber n H := by
      simpa only [Fintype.card_fin] using
        card_edgeFinset_le_extremalNumber (free_map_of_no_isolates hH hf e)

/-- Choose the last scale not exceeding `n`. The threshold ensures that this scale
is admissible, and the gap to the next one is a factor of `p ^ b`. -/
private theorem exists_power_scale {b p D n : ℕ} (hb : 0 < b) (hp : 2 ≤ p)
    (hn : 2 * (p ^ b) ^ (D + 1) ≤ n) :
    ∃ s : ℕ, s ≠ 0 ∧ D < p ^ s ∧
      2 * (p ^ s) ^ b ≤ n ∧ n < (2 * p ^ b) * (p ^ s) ^ b := by
  have hbase : 1 < p ^ b := one_lt_pow₀ hp hb.ne'
  let s := Nat.log (p ^ b) (n / 2)
  have hmin : (p ^ b) ^ (D + 1) ≤ n / 2 := by omega
  have hs : D < s := Nat.le_log_of_pow_le hbase hmin
  have hpos : 0 < (p ^ b) ^ (D + 1) := pow_pos (zero_lt_one.trans hbase) _
  have hlo : (p ^ b) ^ s ≤ n / 2 := Nat.pow_log_le_self _ (hpos.trans_le hmin).ne'
  have hhi : n / 2 < p ^ b * (p ^ b) ^ s := by
    simpa only [s, pow_succ'] using Nat.lt_pow_succ_log_self hbase (n / 2)
  refine ⟨s, by omega, hs.le.trans_lt (Nat.lt_pow_self hp), ?_, ?_⟩
  · rw [pow_right_comm p s b]
    omega
  · rw [pow_right_comm p s b, Nat.mul_assoc]
    omega

/-- A monotone function bounded below by `q ^ c` at `2 * q ^ b`, for all sufficiently
large powers `q` of a fixed base, grows at least as fast as `n ^ (c / b)`. -/
theorem isBigO_of_power_scales {f : ℕ → ℕ} (hf : Monotone f) {b c p D : ℕ}
    (hb : 0 < b) (hp : 2 ≤ p)
    (h : ∀ s : ℕ, s ≠ 0 → D < p ^ s → (p ^ s) ^ c ≤ f (2 * (p ^ s) ^ b)) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (n : ℝ) ^ ((c : ℝ) / (b : ℝ)))
      (fun n : ℕ ↦ (f n : ℝ)) := by
  let C : ℕ := 2 * p ^ b
  let r : ℝ := (c : ℝ) / (b : ℝ)
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨(C : ℝ) ^ r, eventually_atTop.mpr ⟨2 * (p ^ b) ^ (D + 1), fun n hn ↦ ?_⟩⟩
  obtain ⟨s, hs, hD, hlo, hhi⟩ := exists_power_scale hb hp hn
  let q := p ^ s
  have he : q ^ c ≤ f n := (h s hs hD).trans (hf hlo)
  have hnq : (n : ℝ) ≤ (C : ℝ) * (q : ℝ) ^ b := by exact_mod_cast hhi.le
  have hpow : ((q : ℝ) ^ b) ^ r = (q : ℝ) ^ c := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q),
      show (b : ℝ) * r = c from mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'),
      Real.rpow_natCast]
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc
    (n : ℝ) ^ r ≤ ((C : ℝ) * (q : ℝ) ^ b) ^ r :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hnq hr
    _ = (C : ℝ) ^ r * (q : ℝ) ^ c := by
      rw [Real.mul_rpow (Nat.cast_nonneg C) (pow_nonneg (Nat.cast_nonneg q) b), hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast he)
      (Real.rpow_nonneg (Nat.cast_nonneg C) _)

/-- Power-scale extremal witnesses give a lower bound of exponent `(a+2d)/(a+d)`
for all sufficiently large host sizes. -/
theorem isBigO_extremalNumber_of_power_scales {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hH : ∀ v, ∃ w, H.Adj v w) {a d p D : ℕ} (ha : 0 < a) (hp : 2 ≤ p)
    (h : ∀ s : ℕ, s ≠ 0 → D < p ^ s →
      (p ^ s) ^ (a + 2 * d) ≤ extremalNumber (2 * (p ^ s) ^ (a + d)) H) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ ↦ (n : ℝ) ^ (((a + 2 * d : ℕ) : ℝ) / ((a + d : ℕ) : ℝ)))
      (fun n : ℕ ↦ (extremalNumber n H : ℝ)) :=
  isBigO_of_power_scales (extremalNumber_monotone_of_no_isolates hH) (by omega) hp h

end Erdos571.Power
