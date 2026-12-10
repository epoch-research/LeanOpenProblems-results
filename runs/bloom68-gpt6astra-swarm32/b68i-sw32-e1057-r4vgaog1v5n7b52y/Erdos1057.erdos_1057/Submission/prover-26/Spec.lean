import FormalConjecturesUtil

/-!
# Erdős Problem 1057

*References:*
- [erdosproblems.com/1057](https://www.erdosproblems.com/1057)
- [AGP94] Alford, W. R. and Granville, Andrew and Pomerance, Carl, There are infinitely many
  Carmichael numbers. Ann. of Math. (2) (1994), 703--722.
- [Er56c] Erdős, P., On pseudoprimes and Carmichael numbers. Publ. Math. Debrecen (1956),
  201--206.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [Ha08] Harman, Glyn, Watt's mean value theorem and Carmichael numbers. Int. J. Number Theory
  (2008), 241--248.
- [Li22] J. D. Lichtman, Primes in arithmetic progressions to large moduli and shifted primes
  without large prime factors. arXiv:2211.09641 (2022).
- [Po89] Pomerance, Carl, Two methods in elementary analytic number theory. (1989), 135--161.
-/

open Nat Real Filter Set
open scoped Topology Asymptotics

namespace Erdos1057

/--
Let $C(x)$ count the number of Carmichael numbers in the interval $[1,x]$.
-/
noncomputable def carmichaelCounting (x : ℝ) : ℝ :=
  ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)

/- Elementary counting bounds and the exact lower-bound criterion. -/

lemma carmichael_pos {n : ℕ} (hn : IsCarmichael n) : 1 < n :=
  (hn 1 (by omega) (by simp)).2.2

lemma finite_count_set (x : ℝ) :
    {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.Finite := by
  apply (Set.finite_Iic ⌊x⌋₊).subset
  intro n hn
  exact Nat.le_floor hn.2

lemma count_nonneg (x : ℝ) : 0 ≤ carmichaelCounting x := by
  unfold carmichaelCounting
  positivity

lemma count_le (x : ℝ) (hx : 0 ≤ x) : carmichaelCounting x ≤ x := by
  have hsub : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆ Set.Icc 1 ⌊x⌋₊ := by
    intro n hn
    exact ⟨(carmichael_pos hn.1).le, Nat.le_floor hn.2⟩
  have hcard := Set.ncard_le_ncard hsub
  simp only [Set.ncard_Icc_nat, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx)

lemma count_zero_or_one_le (x : ℝ) : carmichaelCounting x = 0 ∨ 1 ≤ carmichaelCounting x := by
  unfold carmichaelCounting
  rcases Nat.eq_zero_or_pos {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

lemma log_count_nonneg (x : ℝ) : 0 ≤ log (carmichaelCounting x) := by
  rcases count_zero_or_one_le x with h | h
  · simp [h]
  · exact Real.log_nonneg h

lemma log_ratio_le (x : ℝ) (hx : 1 < x) : log (carmichaelCounting x) / log x ≤ 1 := by
  rcases count_zero_or_one_le x with h | h
  · simp [h]
  · have hlog := Real.log_le_log (by linarith : 0 < carmichaelCounting x) (count_le x (by linarith))
    exact (div_le_one (Real.log_pos hx)).2 hlog

lemma logarithmic_order_of_lower_bounds {f : ℝ → ℝ}
    (hu : ∀ᶠ x in atTop, f x ≤ x)
    (hl : ∀ a : ℝ, a < 1 → ∀ᶠ x in atTop, x ^ a ≤ f x) :
    Tendsto (fun x ↦ log (f x) / log x) atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    filter_upwards [hl b hb, eventually_gt_atTop (1 : ℝ)] with x hlx hx
    have hxp : 0 < x := by linarith
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hxp b) hlx
    rw [Real.log_rpow hxp] at hlog
    have hratio : b ≤ log (f x) / log x := (le_div_iff₀ (Real.log_pos hx)).2 hlog
    exact hab.trans_le hratio
  · intro a ha
    filter_upwards [hu, hl 0 (by norm_num), eventually_gt_atTop (1 : ℝ)] with x hux hlx hx
    simp only [Real.rpow_zero] at hlx
    have hlog := Real.log_le_log (by linarith : 0 < f x) hux
    have hratio : log (f x) / log x ≤ 1 := (div_le_one (Real.log_pos hx)).2 hlog
    exact hratio.trans_lt ha

lemma count_log_order_of_lower_bounds
    (hl : ∀ a : ℝ, a < 1 → ∀ᶠ x in atTop, x ^ a ≤ carmichaelCounting x) :
    Tendsto (fun x ↦ log (carmichaelCounting x) / log x) atTop (𝓝 1) := by
  apply logarithmic_order_of_lower_bounds _ hl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact count_le x hx

lemma count_lower_bounds_of_log_order
    (h : Tendsto (fun x ↦ log (carmichaelCounting x) / log x) atTop (𝓝 1)) :
    ∀ a : ℝ, a < 1 → ∀ᶠ x in atTop, x ^ a ≤ carmichaelCounting x := by
  intro a ha
  have hpos := (tendsto_order.mp h).1 0 (by norm_num)
  have hlow := (tendsto_order.mp h).1 a ha
  filter_upwards [hpos, hlow, eventually_gt_atTop (1 : ℝ)] with x hposx hlowx hx
  have hxp : 0 < x := by linarith
  have hcp : 0 < carmichaelCounting x := by
    rcases count_zero_or_one_le x with hc | hc
    · simp [hc] at hposx
    · linarith
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hxp a) hcp).mp
  rw [Real.log_rpow hxp]
  exact ((lt_div_iff₀ (Real.log_pos hx)).mp hlowx).le

lemma count_log_order_iff_lower_bounds :
    Tendsto (fun x ↦ log (carmichaelCounting x) / log x) atTop (𝓝 1) ↔
      ∀ a : ℝ, a < 1 → ∀ᶠ x in atTop, x ^ a ≤ carmichaelCounting x :=
  ⟨count_lower_bounds_of_log_order, count_log_order_of_lower_bounds⟩

lemma carmichaelCounting_monotone : Monotone carmichaelCounting := by
  intro x y hxy
  unfold carmichaelCounting
  exact_mod_cast Set.ncard_le_ncard
    (show {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} ⊆
      {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ y} from
      fun _ hn ↦ ⟨hn.1, hn.2.trans hxy⟩) (finite_count_set y)

lemma carmichaelCounting_floor (x : ℝ) (hx : 0 ≤ x) :
    carmichaelCounting x = carmichaelCounting (⌊x⌋₊ : ℝ) := by
  have hs : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} =
      {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ (⌊x⌋₊ : ℝ)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Nat.cast_le]
    rw [Nat.le_floor_iff hx]
  unfold carmichaelCounting
  rw [hs]

lemma log_floor_ratio_tendsto :
    Tendsto (fun x : ℝ ↦ log (⌊x⌋₊ : ℝ) / log x) atTop (𝓝 1) := by
  have he := (Asymptotics.isEquivalent_nat_floor (R := ℝ)).log tendsto_id
  exact (Asymptotics.isEquivalent_iff_tendsto_one
    (Real.tendsto_log_atTop.eventually_ne_atTop 0)).mp he

lemma count_log_order_iff_nat :
    Tendsto (fun x : ℝ ↦ log (carmichaelCounting x) / log x) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ ↦ log (carmichaelCounting n) / log (n : ℝ)) atTop (𝓝 1) := by
  constructor
  · intro h
    exact h.comp tendsto_natCast_atTop_atTop
  · intro h
    have hp := (h.comp tendsto_nat_floor_atTop).mul log_floor_ratio_tendsto
    have heq : (fun x : ℝ ↦
        (log (carmichaelCounting (⌊x⌋₊ : ℝ)) / log (⌊x⌋₊ : ℝ)) *
        (log (⌊x⌋₊ : ℝ) / log x)) =ᶠ[atTop]
        (fun x : ℝ ↦ log (carmichaelCounting x) / log x) := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hfl : (2 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hflr : (1 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 < ⌊x⌋₊)
      have hlog : log (⌊x⌋₊ : ℝ) ≠ 0 := (Real.log_pos hflr).ne'
      rw [carmichaelCounting_floor x (by linarith)]
      field_simp
    simpa using hp.congr' heq

lemma count_log_order_iff_nat_lower_bounds :
    Tendsto (fun x : ℝ ↦ log (carmichaelCounting x) / log x) atTop (𝓝 1) ↔
      ∀ a : ℝ, a < 1 → ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ a ≤ carmichaelCounting n := by
  constructor
  · intro h a ha
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (count_lower_bounds_of_log_order h a ha)
  · intro hl
    apply count_log_order_iff_nat.mpr
    rw [tendsto_order]
    have hgt : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 1)
    constructor
    · intro a ha
      obtain ⟨b, hab, hb⟩ := exists_between ha
      filter_upwards [hl b hb, hgt] with n hln hn
      have hnp : 0 < (n : ℝ) := by linarith
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hnp b) hln
      rw [Real.log_rpow hnp] at hlog
      exact hab.trans_le ((le_div_iff₀ (Real.log_pos hn)).2 hlog)
    · intro a ha
      filter_upwards [hgt] with n hn
      exact (log_ratio_le n hn).trans_lt ha

lemma count_log_order_failure_iff :
    ¬ Tendsto (fun x : ℝ ↦ log (carmichaelCounting x) / log x) atTop (𝓝 1) ↔
      ∃ a : ℝ, a < 1 ∧ ∃ᶠ x in atTop, carmichaelCounting x < x ^ a := by
  rw [count_log_order_iff_lower_bounds]
  simp only [not_forall, not_eventually, not_le, exists_prop]

/--
Is it true that $C(x)=x^{1-o(1)}$?

This is discussed in problem A13 of Guy's collection [Gu04].
-/
theorem erdos_1057 :
    Tendsto (fun x ↦ Real.log (carmichaelCounting x) / Real.log x) atTop (𝓝 1) := by
  sorry

end Erdos1057

theorem Erdos1057.erdos_1057.disproof : ¬ (type_of% @Erdos1057.erdos_1057) := sorry
