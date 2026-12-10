import Submission.Proof.EdgeModel
import Submission.Proof.EdgeExitGeometry
import Submission.Proof.SharpCap

/-! # An absolute gap bound down to length two

For large lengths put `b = max s (256 * log (log T))` and `X = T^(1/b)`.
Both counts are dominated by their counts at the common prime prefix through
`sqrt X`. Only there do we compare model to actual by the high seed, and only
the actual count there needs a Selberg cap. For bounded lengths we instead
use the unsieved row and the total parity mass.

`exists_crude_gap_bound` is uniform in the width, sign, cut parameter and row.
`crude_gap_le_root` and `crude_gap_le_child` use the same `crudeGapConst` for
an inclusive root and a strict interior child. Even the prime at the *floor*
of a nonintegral cut may be omitted in `crude_gap_le`.
-/

namespace Erdos970.Research.Brun.Edge
open Finset Filter Real
noncomputable section

/-- Positivity before or after any exclusions, not just at the two extremal signs. -/
theorem Model.sifted_nonneg {σ h T : ℝ} (hσ : |σ| ≤ 1) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (P : Finset ℕ) : 0 ≤ Model.sifted σ h T P := by
  unfold Model.sifted Model.rowMass
  exact sum_nonneg fun n _ => Parity.parityWeight_nonneg hσ hh hT n

/-- Extra labels only discard nonnegative parity weights. -/
theorem Model.sifted_antitone {σ h T : ℝ} (hσ : |σ| ≤ 1) (hh : 0 ≤ h) (hT : 0 ≤ T) :
    Antitone (Model.sifted σ h T) := by
  intro Q P hQP
  unfold Model.sifted Model.rowMass
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hi, hk, hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi, hk, fun q hq => hp q (hQP hq)⟩
  · exact fun n _ _ => Parity.parityWeight_nonneg hσ hh hT n

private theorem liv_card_antitone (d : ℕ) (a : ℤ) (m : ℕ) :
    Antitone (fun P => ((liv P d a m).card : ℝ)) := by
  intro Q P hQP
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  obtain ⟨hi, hd, hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hi, hd, fun q hq => hp q (hQP hq)⟩

/-- A common upper bound at a subpool bounds the absolute difference at the
larger pool. No monotonicity of the *difference* is needed. -/
private theorem abs_gap_le_of_prefix {σ h T U : ℝ} {P Q : Finset ℕ} {d m : ℕ} {a : ℤ}
    (hσ : |σ| ≤ 1) (hh : 0 ≤ h) (hT : 0 ≤ T) (hQP : Q ⊆ P)
    (ha : ((liv Q d a m).card : ℝ) ≤ U) (hm : Model.sifted σ h T Q ≤ U) :
    |Model.gap σ h T P d a m| ≤ U := by
  rw [Model.gap, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (Model.sifted_nonneg hσ hh hT P)).trans ((liv_card_antitone d a m hQP).trans ha),
    (sub_le_self _ (Nat.cast_nonneg _)).trans ((Model.sifted_antitone hσ hh hT hQP).trans hm)⟩

private def baseParam (T s : ℝ) : ℝ := 1 + s + 256 * log (max 2 (log T))

private theorem one_le_baseParam (T : ℝ) {s : ℝ} (hs : 2 ≤ s) : 1 ≤ baseParam T s := by
  have h := log_nonneg (one_le_two.trans (le_max_left 2 (log T)))
  unfold baseParam
  linarith only [hs, h]

/-- The integer part of the upper cut need not be included. A prime `q`
through `sqrt X` has `q + 1 ≤ q² ≤ X`, even if `X` is not integral. -/
private theorem mini_subset_strict {X z : ℝ} (hX : 0 ≤ X) (hz : X ≤ z) :
    Nat.primesLE ⌊sqrt X⌋₊ ⊆ Nat.primesBelow ⌊z⌋₊ := by
  intro q hq
  obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp hq
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hp.two_le
  have hsucc : (q : ℝ) + 1 ≤ (q : ℝ)^2 := by nlinarith only [hq₂, sq_nonneg ((q : ℝ) - 1)]
  have hsq := (pow_le_pow_left₀ (Nat.cast_nonneg q) ((Nat.le_floor_iff (sqrt_nonneg X)).mp hle) 2).trans_eq
    (sq_sqrt hX)
  exact Nat.mem_primesBelow.mpr ⟨Nat.le_floor (by simpa only [Nat.cast_succ] using hsucc.trans (hsq.trans hz)), hp⟩

/-- With `X = T^(1/b)`, the boundary term of the sharp cap costs at most
quadratically in `b`; we do not require a lower bound on `log X`. -/
private theorem cap_at_power {T b : ℝ} (hT : 1 < T) (hL : 1 ≤ log T) (hb : 1 ≤ b) :
    2*T / log (T^(1/b)) + 256*T^(1/b) / log (T^(1/b))^2 ≤ 258*b^2*primaryUnit T := by
  have hT₀ := zero_lt_one.trans hT
  have hX := rpow_le_self_of_one_le hT.le (div_le_self zero_le_one hb : 1/b ≤ 1)
  have hG : 0 ≤ primaryUnit T := div_nonneg hT₀.le (log_pos hT).le
  have hF : T / log T^2 ≤ primaryUnit T :=
    div_le_div_of_nonneg_left hT₀.le (log_pos hT) (le_self_pow₀ hL (by decide))
  calc
    _ ≤ 2*T / log (T^(1/b)) + 256*T / log (T^(1/b))^2 := by gcongr
    _ = 2*b*primaryUnit T + (256*b^2)*(T/log T^2) := by
      simp only [log_rpow hT₀, one_div_mul_eq_div, div_pow, div_div_eq_mul_div, primaryUnit]; ring
    _ ≤ 2*b^2*primaryUnit T + (256*b^2)*primaryUnit T := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_self_pow₀ hb (by decide)) (by norm_num)) hG)
      (mul_le_mul_of_nonneg_left hF (by positivity))
    _ = _ := by ring

private theorem eventually_crude_gap : ∀ᶠ T : ℝ in atTop,
    ∀ {s h σ : ℝ} {P : Finset ℕ} {d m : ℕ} {a : ℤ}, 2 ≤ s → 0 < h → |σ| ≤ 1 →
      Nat.primesBelow ⌊T^(1/s)⌋₊ ⊆ P → 0 < d → (∀ q ∈ P, d.Coprime q) → (m : ℝ)/d = T →
      |Model.gap σ h T P d a m| ≤ 260 * baseParam T s ^ 2 * primaryUnit T +
        Parity.massBudget * (1 + log T) * T / h^3 := by
  filter_upwards [Model.high_seed_sifted, eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually_ge_atTop 2] with T hseed hT hL
  intro s h σ P d m a hs hh hσ hP hd hc hlen
  let V := 256 * log (log T)
  let b := max s V
  have hV : 0 < V := mul_pos (by norm_num) (log_pos (one_lt_two.trans_le hL))
  have hbs : s ≤ b := le_max_left ..
  have hbV : V ≤ b := le_max_right ..
  have hb₁ := one_le_two.trans (hs.trans hbs)
  have hb : b ≤ baseParam T s := by
    rw [show baseParam T s = 1 + s + V by simp only [baseParam, V, max_eq_right hL]]
    exact max_le (by linarith only [hV]) (by linarith only [hs])
  let X := T ^ (1 / b)
  have hX : 1 < X := one_lt_rpow hT (one_div_pos.mpr (zero_lt_one.trans_le hb₁))
  have hXs : X ≤ T^(1/s) := rpow_le_rpow_of_exponent_le hT.le
    (one_div_le_one_div_of_le (by linarith only [hs]) hbs)
  have hXV : X ≤ bracketCutoff T := rpow_le_rpow_of_exponent_le hT.le (one_div_le_one_div_of_le hV hbV)
  let Q := Nat.primesLE ⌊sqrt X⌋₊
  have hQP : Q ⊆ P := (mini_subset_strict (zero_lt_one.trans hX).le hXs).trans hP
  have hQseed : Q ⊆ Nat.primesLE ⌊bracketCutoff T⌋₊ := Nat.primesLE_mono
    (Nat.floor_mono ((sqrt_lt_self_iff.mpr hX).le.trans hXV))
  have hcQ (q) (hq : q ∈ Q) := hc q (hQP hq)
  have he := hseed hQseed hd hcQ a m hlen hσ hh
  have hcap := Sharp.sharp_row_cap (s := Q) (fun _ => Nat.prime_of_mem_primesLE) hX (fun _ hq => hq) hd hcQ a m
  rw [hlen] at hcap
  have hT₀ := zero_lt_one.trans hT
  have hG : 0 ≤ primaryUnit T := div_nonneg hT₀.le (log_pos hT).le
  have hL₁ := one_le_two.trans hL
  have hsaving : 2*T / log T^6 ≤ 2*b^2*primaryUnit T := calc
    _ ≤ 2*T / log T := div_le_div_of_nonneg_left (by positivity) (log_pos hT) (le_self_pow₀ hL₁ (by decide))
    _ = 2*primaryUnit T := by unfold primaryUnit; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hb₁)) hG
  calc
    _ ≤ ((liv Q d a m).card : ℝ) + Model.seedError h T := abs_gap_le_of_prefix hσ hh.le hT₀.le hQP
      (le_add_of_nonneg_right ((abs_nonneg _).trans he)) (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp he).2)
    _ ≤ 258*b^2*primaryUnit T + (2*b^2*primaryUnit T + Parity.massBudget / h^3 * T * (1+log T)) :=
      add_le_add (hcap.trans (cap_at_power hT hL₁ hb₁)) (add_le_add hsaving le_rfl)
    _ = 260*b^2*primaryUnit T + Parity.massBudget * (1+log T) * T / h^3 := by ring
    _ ≤ _ := by gcongr

/-- Before the uniform seed is available we do not use any information on the cut. -/
private theorem total_gap_bound {T h σ : ℝ} {P : Finset ℕ} {d m : ℕ} {a : ℤ}
    (hT : 1 ≤ T) (hh : 1 ≤ h) (hσ : |σ| ≤ 1) (hd : 0 < d) (hlen : (m : ℝ)/d = T) :
    |Model.gap σ h T P d a m| ≤ (2 + Parity.massBudget) * T := by
  have he := approx_empty d hd (by simp) a m
  simp only [vol, prod_empty, hlen, mul_one, mul_zero, zero_add] at he
  have ha : ((liv ∅ d a m).card : ℝ) ≤ T+1 := sub_le_iff_le_add'.mp (abs_sub_le_iff.mp he).1
  have hT₀ := zero_le_one.trans hT
  have hM := Parity.massBudget_pos.le
  apply abs_gap_le_of_prefix hσ (zero_le_one.trans hh) hT₀ (empty_subset P)
  · nlinarith only [ha, hT, mul_nonneg hM hT₀]
  · rw [Model.sifted_empty]
    refine (Parity.mass_bounds hσ (zero_lt_one.trans_le hh) hT).2.trans ?_
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_right (by linarith only [div_le_self hM (one_le_pow₀ hh : 1 ≤ h^3)]) hT₀

/-- **Uniform strong-induction base.** Only the strict prefix through the floor
is required. Extra labels, even non-prime ones, are harmless. There is no
upper restriction on `s`, and no width restriction involving `log T`. -/
theorem exists_crude_gap_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {T s h σ : ℝ} {P : Finset ℕ} {d m : ℕ} {a : ℤ}, 2 ≤ T → 2 ≤ s → 1 ≤ h → |σ| ≤ 1 →
      Nat.primesBelow ⌊T^(1/s)⌋₊ ⊆ P → 0 < d → (∀ q ∈ P, d.Coprime q) → (m : ℝ)/d = T →
      |Model.gap σ h T P d a m| ≤ C * (1 + s + 256 * log (max 2 (log T)))^2 * primaryUnit T +
        C * (1 + log T) * T / h^3 := by
  obtain ⟨T₀, hlarge⟩ := eventually_atTop.mp eventually_crude_gap
  let C := max (max 260 Parity.massBudget) ((2 + Parity.massBudget) * log T₀)
  have h260 : 260 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hM : Parity.massBudget ≤ C := (le_max_right ..).trans (le_max_left ..)
  have hC := (by norm_num : (0 : ℝ) < 260).trans_le h260
  refine ⟨C, hC, ?_⟩
  intro T s h σ P d m a hT hs hh hσ hP hd hc hlen
  change _ ≤ C * baseParam T s ^ 2 * primaryUnit T + _
  have hT₁ := one_lt_two.trans_le hT
  have hTpos := zero_lt_one.trans hT₁
  have hhpos := zero_lt_one.trans_le hh
  have hL := log_pos hT₁
  have hG : 0 ≤ primaryUnit T := div_nonneg hTpos.le hL.le
  by_cases ht : T₀ ≤ T
  · refine (hlarge T ht hs hhpos hσ hP hd hc hlen).trans ?_
    gcongr
  · have hlog := log_le_log hTpos (lt_of_not_ge ht).le
    have hcoeff : (2 + Parity.massBudget) * log T ≤ C :=
      (mul_le_mul_of_nonneg_left hlog (by linarith only [Parity.massBudget_pos])).trans (le_max_right ..)
    calc
      _ ≤ (2 + Parity.massBudget) * T := total_gap_bound hT₁.le hh hσ hd hlen
      _ = ((2 + Parity.massBudget) * log T) * primaryUnit T := by unfold primaryUnit; field_simp
      _ ≤ (C * baseParam T s ^ 2) * primaryUnit T := mul_le_mul_of_nonneg_right
        (hcoeff.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ (one_le_baseParam T hs)))) hG
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- One absolute constant shared by root and recursive invocations. -/
def crudeGapConst : ℝ := Classical.choose exists_crude_gap_bound

theorem crudeGapConst_pos : 0 < crudeGapConst := (Classical.choose_spec exists_crude_gap_bound).1

/-- Fixed-constant interface; take `P = Nat.primesBelow ⌊T^(1/s)⌋₊` with `hP := le_rfl`
to drop the endpoint of the floored prefix. -/
theorem crude_gap_le {T s h σ : ℝ} {P : Finset ℕ} {d m : ℕ} {a : ℤ}
    (hT : 2 ≤ T) (hs : 2 ≤ s) (hh : 1 ≤ h) (hσ : |σ| ≤ 1) (hP : Nat.primesBelow ⌊T^(1/s)⌋₊ ⊆ P)
    (hd : 0 < d) (hc : ∀ q ∈ P, d.Coprime q) (hlen : (m : ℝ)/d = T) :
    |Model.gap σ h T P d a m| ≤ crudeGapConst * (1 + s + 256 * log (max 2 (log T)))^2 * primaryUnit T +
      crudeGapConst * (1 + log T) * T / h^3 :=
  (Classical.choose_spec exists_crude_gap_bound).2 hT hs hh hσ hP hd hc hlen

/-- Real strict-containment condition, with no requirement on a prime equal to the cut. -/
theorem crude_gap_le_of_prime_lt {T s h σ : ℝ} {P : Finset ℕ} {d m : ℕ} {a : ℤ}
    (hT : 2 ≤ T) (hs : 2 ≤ s) (hh : 1 ≤ h) (hσ : |σ| ≤ 1)
    (hP : ∀ q : ℕ, q.Prime → (q : ℝ) < T^(1/s) → q ∈ P)
    (hd : 0 < d) (hc : ∀ q ∈ P, d.Coprime q) (hlen : (m : ℝ)/d = T) :
    |Model.gap σ h T P d a m| ≤ crudeGapConst * (1 + s + 256 * log (max 2 (log T)))^2 * primaryUnit T +
      crudeGapConst * (1 + log T) * T / h^3 := by
  apply crude_gap_le hT hs hh hσ _ hd hc hlen
  intro q hq
  obtain ⟨hlt, hp⟩ := Nat.mem_primesBelow.mp hq
  exact hP q hp ((Nat.cast_lt.mpr hlt).trans_le (Nat.floor_le (rpow_nonneg (by linarith only [hT]) _)))

/-- Inclusive root at the exact real cut. -/
theorem crude_gap_le_root {T s h σ : ℝ} {d m : ℕ} {a : ℤ}
    (hT : 2 ≤ T) (hs : 2 ≤ s) (hh : 1 ≤ h) (hσ : |σ| ≤ 1) (hd : 0 < d)
    (hc : ∀ q ∈ Nat.primesLE ⌊T^(1/s)⌋₊, d.Coprime q) (hlen : (m : ℝ)/d = T) :
    |Model.gap σ h T (Nat.primesLE ⌊T^(1/s)⌋₊) d a m| ≤
      crudeGapConst * (1 + s + 256 * log (max 2 (log T)))^2 * primaryUnit T +
      crudeGapConst * (1 + log T) * T / h^3 :=
  crude_gap_le_of_prime_lt hT hs hh hσ (fun _ hp hlt => Nat.mem_primesLE.mpr ⟨Nat.le_floor hlt.le, hp⟩) hd hc hlen

/-- Strict integer prefix with an arbitrary row conductor. Equality in `hcut` suffices:
there is no missing-endpoint correction. -/
theorem crude_gap_le_primesBelow {T s h σ : ℝ} {p d m : ℕ} {a : ℤ}
    (hT : 2 ≤ T) (hs : 2 ≤ s) (hh : 1 ≤ h) (hσ : |σ| ≤ 1) (hcut : T^(1/s) ≤ (p : ℝ))
    (hd : 0 < d) (hc : ∀ q ∈ Nat.primesBelow p, d.Coprime q) (hlen : (m : ℝ)/d = T) :
    |Model.gap σ h T (Nat.primesBelow p) d a m| ≤
      crudeGapConst * (1 + s + 256 * log (max 2 (log T)))^2 * primaryUnit T +
      crudeGapConst * (1 + log T) * T / h^3 :=
  crude_gap_le hT hs hh hσ (Nat.primesBelow_mono (Nat.floor_le_of_le hcut)) hd hc hlen

/-- At the child's own length and parameter the real cut is exactly the first hit prime. -/
theorem child_cut_eq_prime {T : ℝ} {p : ℕ} (hT : 1 < T) (hp : p.Prime) (hv : 0 < childParam T p) :
    (T / p) ^ (1 / childParam T p) = (p : ℝ) := by
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have ht := div_pos (zero_lt_one.trans hT) hp₀
  apply log_injOn_pos (rpow_pos_of_pos ht _) hp₀
  rw [log_rpow ht, log_child_length hT hp]
  field_simp

/-- Strict child with the parent's length equation. The sign `σ` is the
*child* sign; there is no factor depending on the conductor in the model. -/
theorem crude_gap_le_child {T h σ : ℝ} {p d m : ℕ} {a : ℤ}
    (hT : 1 < T) (hp : p.Prime) (hv : 2 ≤ childParam T p) (hh : 1 ≤ h) (hσ : |σ| ≤ 1)
    (hd : 0 < d) (hc : ∀ q ∈ Nat.primesBelow p, (d*p).Coprime q) (hlen : (m : ℝ)/d = T) :
    |Model.gap σ h (T/p) (Nat.primesBelow p) (d*p) a m| ≤
      crudeGapConst * (1 + childParam T p + 256 * log (max 2 (log (T/p))))^2 * primaryUnit (T/p) +
      crudeGapConst * (1 + log (T/p)) * (T/p) / h^3 := by
  have hv₁ := one_le_two.trans hv
  have ht := (Nat.ofNat_le_cast.mpr hp.two_le : (2 : ℝ) ≤ p).trans (prime_le_child_length hT hp hv₁)
  exact crude_gap_le_primesBelow ht hv hh hσ (child_cut_eq_prime hT hp (zero_lt_one.trans_le hv₁)).le
    (Nat.mul_pos hd hp.pos) hc (Model.child_length hlen p)

end
end Erdos970.Research.Brun.Edge
