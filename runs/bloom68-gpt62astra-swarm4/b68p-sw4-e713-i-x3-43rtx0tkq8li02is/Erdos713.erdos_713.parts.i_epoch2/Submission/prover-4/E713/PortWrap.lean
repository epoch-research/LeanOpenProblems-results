import Submission.E713.PortData
import Mathlib

/-! # From sharp dart bounds and peak orders to failure of a pure power

The lower bound is about ordinary edges; the upper bound and the peak obstruction
are about darts. We pass between them using actual extremizers at every order.
-/

open Filter SimpleGraph Asymptotics
open scoped Classical Topology

namespace E713.Port

/-- The normalizer for ordinary edges, in the two formats used for the bounds. -/
theorem rpow_three_halves_natCast (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- Adapter for `binary_frequently_extremal_gt`: no division at order zero matters. -/
theorem frequently_high_iff_div (f : ℕ → ℝ) (b : ℝ) :
    (∃ᶠ n : ℕ in atTop, b * (n : ℝ) * Real.sqrt n < f n) ↔
      ∃ᶠ n : ℕ in atTop, b < f n / (n : ℝ) ^ (3 / 2 : ℝ) := by
  apply frequently_congr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hn' _), rpow_three_halves_natCast, mul_assoc]

/-- A frequent lower coefficient one and an eventual upper coefficient one pin down
both parameters of any putative pure power relative to the reference power `n^s`. -/
theorem purePower_rigidity {f : ℕ → ℝ} {s α c : ℝ} (hc : 0 < c)
    (power : IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α))
    (high : ∀ b : ℝ, 0 < b → b < 1 → ∃ᶠ n : ℕ in atTop, b < f n / (n : ℝ) ^ s)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n / (n : ℝ) ^ s < 1 + ε) :
    α = s ∧ c = 1 ∧ Tendsto (fun n : ℕ => f n / (n : ℝ) ^ s) atTop (𝓝 1) := by
  let R (n : ℕ) := f n / (n : ℝ) ^ s
  have hR : IsEquivalent atTop R (fun n : ℕ => c * (n : ℝ) ^ (α - s)) := by
    refine (power.div (IsEquivalent.refl (u := fun n : ℕ => (n : ℝ) ^ s))).congr_right ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change c * (n : ℝ) ^ α / (n : ℝ) ^ s = c * (n : ℝ) ^ (α - s)
    rw [Real.rpow_sub (Nat.cast_pos.mpr hn), mul_div_assoc]
  have hα : α = s := by
    rcases lt_trichotomy α s with h | e | h
    · exfalso
      have hdecay : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - s)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_sub] using
          (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      have hzero : Tendsto R atTop (𝓝 0) :=
        hR.symm.tendsto_nhds (by simpa only [mul_zero] using hdecay.const_mul c)
      have hh := ge_of_tendsto_of_frequently hzero
        ((high (1 / 2) (by norm_num) (by norm_num)).mono fun _ hn => hn.le)
      norm_num at hh
    · exact e
    · exfalso
      have hlarge : Tendsto R atTop atTop := hR.symm.tendsto_atTop <|
        Tendsto.const_mul_atTop hc ((tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop)
      obtain ⟨n, h₁, h₂⟩ := ((upper 1 zero_lt_one).and (hlarge.eventually_gt_atTop 2)).exists
      change R n < 1 + 1 at h₁
      linarith
  have hlim : Tendsto R atTop (𝓝 c) := by
    apply hR.symm.tendsto_nhds
    simp only [hα, sub_self, Real.rpow_zero, mul_one]
    exact tendsto_const_nhds
  have hc₁ : c = 1 := by
    apply le_antisymm
    · exact le_of_forall_pos_le_add fun ε hε =>
        le_of_tendsto hlim ((upper ε hε).mono fun _ hn => hn.le)
    · by_contra! hlt
      have hh := ge_of_tendsto_of_frequently hlim
        ((high ((c + 1) / 2) (by linarith) (by linarith)).mono fun _ hn => hn.le)
      linarith
  exact ⟨hα, hc₁, hc₁ ▸ hlim⟩

/-- Existence, including at order zero: `F ≠ ⊥` makes the empty graph `F`-free. -/
theorem exists_free_maximizer {V : Type*} (F : SimpleGraph V) (hF : F ≠ ⊥) (n : ℕ) :
    ∃ X : SimpleGraph (Fin n), F.Free X ∧ X.edgeFinset.card = extremalNumber n F := by
  obtain ⟨X, _, hX⟩ := exists_isExtremal_free (V := Fin n) hF
  obtain ⟨hfree, hsize⟩ := isExtremal_free_iff.mp hX
  refine ⟨X, hfree, ?_⟩
  simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_fin] using hsize

/-- An order-`n` graph attaining the extremal number has normalized dart count
exactly twice the normalized extremal number. -/
theorem dart_ratio_of_maximizer {V : Type*} {F : SimpleGraph V} {n : ℕ}
    (X : SimpleGraph (Fin n)) (hsize : X.edgeFinset.card = extremalNumber n F) :
    (Darts X : ℝ) / ((n : ℝ) * Real.sqrt n) =
      2 * ((extremalNumber n F : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by
  rw [Darts, X.sum_degrees_eq_twice_card_edges, hsize, Nat.cast_mul, Nat.cast_ofNat,
    rpow_three_halves_natCast, mul_div_assoc]

/-- Transport the finite counterexample data to the `Fin q` of the universal claim. -/
theorem overFin_witness_data {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hbip : F.IsBipartite) (htwo : 2 ≤ F.edgeFinset.card) :
    (F.overFin rfl).IsBipartite ∧ 2 ≤ (F.overFin rfl).edgeFinset.card ∧
      ∀ n, extremalNumber n (F.overFin rfl) = extremalNumber n F := by
  let e := F.overFinIso rfl
  refine ⟨(colorable_congr e).mp hbip, ?_, fun _ => (extremalNumber_congr_right e).symm⟩
  rwa [← e.card_edgeFinset_eq]

/-- The ratios at the intermediate orders jump from at most `1/2` to at least `2`,
according as `k ≥ i + 1` or `k ≤ i`. Thus they miss a fixed neighborhood of one. -/
theorem midpoint_ratio_gap (i k : ℕ) :
    2 * (4 : ℝ) ^ i / 4 ^ k ∉ Set.Ioo (3 / 4 : ℝ) (3 / 2) := by
  rintro ⟨hlo, hhi⟩
  have hk : 0 < (4 : ℝ) ^ k := by positivity
  rcases le_or_gt k i with h | h
  · have hpow : (4 : ℝ) ^ k ≤ 4 ^ i := pow_le_pow_right₀ (by norm_num) h
    have hlt := (div_lt_iff₀ hk).mp hhi
    linarith
  · have hpow : (4 : ℝ) ^ (i + 1) ≤ 4 ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hpow
    have hlt := (lt_div_iff₀ hk).mp hlo
    linarith

/-- No choice of integer scales can approximate the intermediate orders `8 * 4^i`. -/
theorem midpoint_not_peak (k : ℕ → ℕ) :
    ¬ Tendsto (fun i : ℕ => ((8 * 4 ^ i : ℕ) : ℝ) / (4 * (4 : ℝ) ^ (k i))) atTop (𝓝 1) := by
  intro h
  obtain ⟨i, hi⟩ := (h.eventually (Ioo_mem_nhds
    (show (3 / 4 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 3 / 2 by norm_num))).exists
  apply midpoint_ratio_gap i (k i)
  have heq : ((8 * 4 ^ i : ℕ) : ℝ) / (4 * (4 : ℝ) ^ (k i)) =
      2 * (4 : ℝ) ^ i / 4 ^ (k i) := by
    push_cast
    rw [← div_div]
    ring
  rwa [← heq]

/-- **Final disproof bridge.** A finite bipartite graph with the frequent high bound,
sharp dart upper bound and scale obstruction at dart-density two contradicts the
universal pure-power assertion. No uniformity in the scale witness `k` is needed. -/
theorem disproof_of_peaks {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hbip : F.IsBipartite) (htwo : 2 ≤ F.edgeFinset.card)
    (high : ∀ c : ℝ, 0 < c → c < 1 → ∃ᶠ n : ℕ in atTop,
      c * (n : ℝ) * Real.sqrt n < (extremalNumber n F : ℝ))
    (sharp : ∀ {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))), Tendsto n atTop atTop →
      (∀ i, F.Free (G i)) → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        (Darts (G i) : ℝ) / (n i * Real.sqrt (n i)) < 2 + ε)
    (obstruction : ∀ {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))), Tendsto n atTop atTop →
      (∀ i, F.Free (G i)) →
      Tendsto (fun i => (Darts (G i) : ℝ) / (n i * Real.sqrt (n i))) atTop (𝓝 2) →
      ∃ k : ℕ → ℕ, Tendsto (fun i => (n i : ℝ) / (4 * (4 : ℝ) ^ (k i))) atTop (𝓝 1)) :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α) := by
  intro hall
  obtain ⟨hB, hcard, hex⟩ := overFin_witness_data F hbip htwo
  obtain ⟨α, c, _, hc, hp⟩ := hall (Fintype.card V) (F.overFin rfl) hB hcard
  let f (n : ℕ) : ℝ := extremalNumber n F
  have power : IsEquivalent atTop f (fun n : ℕ => c * (n : ℝ) ^ α) := by
    simpa only [hex, f] using hp
  have hne : F ≠ ⊥ := edgeFinset_nonempty.mp (Finset.card_pos.mp (by omega))
  choose X hfree hsize using exists_free_maximizer F hne
  have ratio (n : ℕ) : (Darts (X n) : ℝ) / (n * Real.sqrt n) =
      2 * (f n / (n : ℝ) ^ (3 / 2 : ℝ)) := dart_ratio_of_maximizer (X n) (hsize n)
  have upper (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, f n / (n : ℝ) ^ (3 / 2 : ℝ) < 1 + ε := by
    filter_upwards [sharp (n := fun n => n) X tendsto_id hfree (2 * ε) (by positivity)] with n hn
    change (Darts (X n) : ℝ) / (n * Real.sqrt n) < 2 + 2 * ε at hn
    rw [ratio] at hn
    linarith only [hn]
  obtain ⟨_, _, hlim⟩ := purePower_rigidity hc power
    (fun b hb hb' => (frequently_high_iff_div f b).mp (high b hb hb')) upper
  have hdarts : Tendsto (fun n : ℕ => (Darts (X n) : ℝ) / (n * Real.sqrt n)) atTop (𝓝 2) := by
    simpa only [ratio, mul_one] using hlim.const_mul 2
  let n (i : ℕ) := 8 * 4 ^ i
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono (f := fun i : ℕ => 4 ^ i) (fun i => ?_)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))
    dsimp [n]
    omega
  obtain ⟨k, hk⟩ := obstruction (fun i => X (n i)) hn (fun i => hfree (n i)) (hdarts.comp hn)
  exact midpoint_not_peak k hk

end E713.Port
