import FormalConjecturesUtil

/-! # Numerical tilts for a two-stage Chernoff bound

Converts a cumulant bound `((exp (b*((exp (B*t)-1)/B))-1)/b)*μ` for a
nonnegative sum into explicit moderate-deviation and large-upper-tail rates.
Works for both signs of the tilt. Does not assume a probability implementation.
-/
namespace Erdos66.Slots
open Real

/-- First-order exponential cumulant with bounded increment. -/
noncomputable def Psi (B t : ℝ) : ℝ := (exp (B*t)-1)/B

private lemma exp_sub_one_quadratic {z : ℝ} (hz : |z| ≤ 1) :
    exp z - 1 ≤ z + z^2 := by
  have h := (abs_le.mp (Real.exp_bound hz (n:=2) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial, sq_abs] at h
  nlinarith [sq_nonneg z]

private lemma abs_exp_sub_one_le {z : ℝ} (hz : |z| ≤ 1) :
    |exp z - 1| ≤ 2 * |z| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [Real.add_one_le_exp z, neg_abs_le z, abs_nonneg z]
  · have hsq : z^2 ≤ |z| := by rw [← sq_abs]; nlinarith [mul_nonneg (abs_nonneg z) (sub_nonneg.mpr hz)]
    linarith [exp_sub_one_quadratic hz, le_abs_self z]

private lemma psi_small {B t : ℝ} (hB : 0<B) (h : |B*t| ≤ 1) :
    Psi B t ≤ t + B*t^2 := by
  rw [Psi, div_le_iff₀ hB]
  linarith [show (B*t)^2 = B^2*t^2 by ring, exp_sub_one_quadratic h]

private lemma psi_small_abs {B t : ℝ} (hB : 0<B) (h : |B*t| ≤ 1) :
    |Psi B t| ≤ 2*|t| := by
  have h' := abs_exp_sub_one_le h
  rw [Psi, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  simpa [abs_mul,abs_of_pos hB,mul_left_comm,mul_assoc,mul_comm] using h'

/-- Quadratic cumulant at small signed tilts, with explicit constants independent of `b`. -/
theorem psi_nested_small {b B t : ℝ} (hb : 0 < b) (hbB : b ≤ B) (ht : |B*t| ≤ 1/2) :
    Psi b (Psi B t) ≤ t + 5 * B*t^2 := by
  have hB := hb.trans_le hbB
  have ht' : |B*t| ≤ 1 := ht.trans (by norm_num)
  have hh := psi_small_abs hB ht'
  have h' : |b * Psi B t| ≤ 1 := by
    rw [abs_mul, abs_of_pos hb]
    calc
      b * |Psi B t| ≤ B * (2*|t|) := mul_le_mul hbB hh (abs_nonneg _) hB.le
      _ = 2*|B*t| := by rw [abs_mul,abs_of_pos hB]; ring
      _ ≤ 1 := by linarith
  have hs : (Psi B t)^2 ≤ 4*t^2 := by
    rw [←sq_abs t, ←sq_abs (Psi B t)]
    nlinarith [mul_self_le_mul_self (abs_nonneg _) hh]
  calc
    _ ≤ Psi B t + b*(Psi B t)^2 := psi_small hb h'
    _ ≤ t + B*t^2 + B*(4*t^2) := add_le_add (psi_small hB ht')
      (mul_le_mul hbB hs (sq_nonneg _) hB.le)
    _ = _ := by ring

/-- Upper-tail conversion with absolute tolerance `ε·L` relative to a *bound* `L ≥ μ`
rather than to the (possibly very small) actual mean. Tilt is `ε/(10B)`. -/
theorem psi_nested_upper {b B L μ ε : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hμ : 0 ≤ μ)
    (hL : μ ≤ L) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    Psi b (Psi B (ε/(10*B))) * μ - (ε/(10*B))*(μ+ε*L) ≤ -(ε^2*L)/(20*B) := by
  have hB := hb.trans_le hbB
  let t := ε/(10*B)
  have ht₀ : B*t = ε/10 := by dsimp [t]; field_simp
  have ht : |B*t| ≤ 1/2 := by rw [ht₀,abs_of_nonneg (by positivity)]; linarith
  calc
    _ ≤ (t + 5*B*t^2)*μ - t*(μ+ε*L) := by gcongr; exact psi_nested_small hb hbB ht
    _ = 5*B*t^2*μ - t*ε*L := by ring
    _ ≤ 5*B*t^2*L - t*ε*L := by gcongr
    _ = _ := by dsimp [t]; field_simp; ring

/-- Lower-tail conversion with the same absolute tolerance and negative tilt. -/
theorem psi_nested_lower {b B L μ ε : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hμ : 0 ≤ μ)
    (hL : μ ≤ L) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    Psi b (Psi B (-(ε/(10*B)))) * μ - (-(ε/(10*B)))*(μ-ε*L) ≤ -(ε^2*L)/(20*B) := by
  have hB := hb.trans_le hbB
  let t := -(ε/(10*B))
  have ht₀ : B*t = -(ε/10) := by dsimp [t]; field_simp
  have ht : |B*t| ≤ 1/2 := by rw [ht₀,abs_neg,abs_of_nonneg (by positivity)]; linarith
  calc
    _ ≤ (t + 5*B*t^2)*μ - t*(μ-ε*L) := by gcongr; exact psi_nested_small hb hbB ht
    _ = 5*B*t^2*μ + t*ε*L := by ring
    _ ≤ 5*B*t^2*L + t*ε*L := by gcongr
    _ = _ := by dsimp [t]; field_simp; ring

/-- Rare-tail rate from the nested cumulant: if the conditional-column mean cap is tiny,
the full logarithmic gain `log(x/m)` is retained at threshold `x≥m≥μ`. -/
theorem psi_nested_rare {b B μ m x : ℝ} (hb : 0 < b) (hB : 0 < B) (hm : 0 < m)
    (hμ : 0 ≤ μ) (hμm : μ ≤ m) (hmx : m ≤ x) (htiny : b*x ≤ B*m) :
    Psi b (Psi B (log (x/m)/B)) * μ - (log (x/m)/B)*x ≤
      -(x/B)*(log (x/m)-2) := by
  have hx := hm.trans_le hmx
  let t := log (x/m)/B
  have hBt : Psi B t = ((x/m)-1)/B := by
    rw [Psi, show B*t = log (x/m) by dsimp [t]; field_simp, exp_log (by positivity)]
  have hpt : 0 ≤ Psi B t := by rw [hBt]; exact div_nonneg (sub_nonneg.mpr ((one_le_div hm).mpr hmx)) hB.le
  have hpt' : Psi B t ≤ x/(m*B) := by rw [hBt, ←div_div]; gcongr; linarith
  have ht : |b * Psi B t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hb.le hpt)]
    calc
      _ ≤ b*(x/(m*B)) := by gcongr
      _ ≤ 1 := by rw [←mul_div_assoc, div_le_one (mul_pos hm hB)]; nlinarith
  have hpp := (le_abs_self (Psi b (Psi B t))).trans (psi_small_abs hb ht)
  rw [abs_of_nonneg hpt] at hpp
  calc
    _ ≤ (2*(x/(m*B)))*μ - t*x := by gcongr; exact hpp.trans (by gcongr)
    _ ≤ (2*(x/(m*B)))*m - t*x := by gcongr
    _ = _ := by dsimp [t]; field_simp; ring

/-- Summing uniform exponential estimates over tests costs additive exponent `H`
when there are at most `exp H` distinct signatures. -/
theorem sum_of_signature_budget {τ : Type*} (T : Finset τ) (cost : τ → ℝ)
    {H C A : ℝ} (hc : ∀ t ∈ T, cost t ≤ exp (-A)) (hT : (T.card : ℝ) ≤ exp H)
    (hA : C + H ≤ A) : ∑ t ∈ T, cost t ≤ exp (-C) := by
  calc
    _ ≤ ∑ _t ∈ T, exp (-A) := Finset.sum_le_sum hc
    _ = (T.card:ℝ) * exp (-A) := by simp
    _ ≤ exp H * exp (-A) := by gcongr
    _ ≤ _ := by rw [←exp_add]; exact exp_le_exp.mpr (by linarith)

end Erdos66.Slots
