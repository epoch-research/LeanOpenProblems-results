import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

/-!
# Accumulating marked-parent credit on dyads (f185 §1)

The indices being unioned are **parents**, not sites. For `j ∈ window L A` the
scale is exactly `dyad j = 2^j`, including either endpoint of `[L^A,L^(2*A)]`
when it is a power of two. Parent bands are open on the left and closed on the
right in `H/d`. A marked count may vary with `j`; its majorant need only be a
function of the parent at the given length and start. Nothing about the origin
of those counts, or the disjointness of sets of sites, is assumed.
-/

namespace Erdos970.Dyads3

open Finset Filter Real
noncomputable section

/-- The real scale at dyadic exponent `j`. -/
abbrev dyad (j : ℕ) : ℝ := (2 : ℝ) ^ j

/-- All natural dyadic exponents in the closed power window; see `mem_window`. -/
def window (L A : ℝ) : Finset ℕ :=
  Icc ⌈logb 2 (L ^ A)⌉₊ ⌊logb 2 (L ^ (2 * A))⌋₊

theorem mem_window {L A : ℝ} {j : ℕ} (hL : 1 ≤ L) (hA : 0 ≤ A) :
    j ∈ window L A ↔ L ^ A ≤ dyad j ∧ dyad j ≤ L ^ (2 * A) := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hu : 0 ≤ logb 2 (L ^ (2 * A)) :=
    logb_nonneg one_lt_two (one_le_rpow hL (by positivity))
  rw [window, mem_Icc, Nat.ceil_le, Nat.le_floor_iff hu,
    logb_le_iff_le_rpow one_lt_two (rpow_pos_of_pos hpos A),
    le_logb_iff_rpow_le one_lt_two (rpow_pos_of_pos hpos (2 * A)), rpow_natCast]

/-- Rounding costs at most what is lost by counting only `n < j ≤ 2*n`,
where `n = ⌊log₂(L^A)⌋`. No asymptotic sum estimate is used. -/
theorem floor_logb_le_card_window {L A : ℝ} (hL : 1 ≤ L) (hA : 0 ≤ A) :
    ⌊logb 2 (L ^ A)⌋₊ ≤ (window L A).card := by
  let x := logb 2 (L ^ A)
  have hx : 0 ≤ x := logb_nonneg one_lt_two (one_le_rpow hL hA)
  have hu : logb 2 (L ^ (2 * A)) = 2 * x := by
    dsimp [x]
    rw [logb_rpow_eq_mul_logb_of_pos (zero_lt_one.trans_le hL),
      logb_rpow_eq_mul_logb_of_pos (zero_lt_one.trans_le hL)]
    ring
  have hceil := Nat.ceil_le_floor_add_one x
  have htwice : 2 * ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.le_floor (by
    push_cast
    linarith [Nat.floor_le hx])
  rw [window, Nat.card_Icc, hu]
  change ⌊x⌋₊ ≤ ⌊2 * x⌋₊ + 1 - ⌈x⌉₊
  omega

/-- A convenient linear lower bound for the number of *actual powers of two*. -/
theorem card_window_lower {L A : ℝ} (hL : 2 ≤ L) (hA : 1 ≤ A) :
    A * log L / (2 * log 2) ≤ ((window L A).card : ℝ) := by
  have hp : 0 < L := zero_lt_two.trans_le hL
  have hbase : 1 ≤ logb 2 L := by
    simpa only [logb_self_eq_one one_lt_two] using
      logb_le_logb_of_le one_lt_two zero_lt_two hL
  have hx : 1 ≤ logb 2 (L ^ A) := by
    rw [logb_rpow_eq_mul_logb_of_pos hp]
    exact one_le_mul_of_one_le_of_one_le hA hbase
  calc
    A * log L / (2 * log 2) = logb 2 (L ^ A) / 2 := by
      rw [logb_rpow_eq_mul_logb_of_pos hp, Real.logb]
      ring
    _ ≤ (⌊logb 2 (L ^ A)⌋₊ : ℝ) := (Nat.div_two_lt_floor hx).le
    _ ≤ _ := Nat.cast_le.mpr (floor_logb_le_card_window (one_le_two.trans hL) (zero_le_one.trans hA))

/-- The half-open band on `H/d`, with *real*, not natural, division. -/
def InBand (H : ℕ) (Q : ℝ) (s : Finset ℕ) : Prop :=
  ∀ d ∈ s, Q < (H : ℝ) / d ∧ (H : ℝ) / d ≤ 2 * Q

private theorem twice_dyad_le {i j : ℕ} (h : i < j) : 2 * dyad i ≤ dyad j := by
  simpa only [dyad, pow_succ, mul_comm] using
    pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt h)

theorem pairwiseDisjoint_of_band {H : ℕ} {J : Finset ℕ} {S : ℕ → Finset ℕ}
    (h : ∀ j ∈ J, InBand H (dyad j) (S j)) : (J : Set ℕ).PairwiseDisjoint S := by
  intro i hi j hj hij
  refine Finset.disjoint_left.mpr fun {d} hdi hdj => ?_
  obtain ⟨hi₁, hi₂⟩ := h i hi d hdi
  obtain ⟨hj₁, hj₂⟩ := h j hj d hdj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hi₂.trans (twice_dyad_le hlt)).not_gt hj₁
  · exact (hj₂.trans (twice_dyad_le hgt)).not_gt hi₁

/-- The owner at the shared endpoint `H/d = 2^(j+1)` is `j`, not `j+1`. -/
def owner (H d : ℕ) : ℕ := ⌈logb 2 ((H : ℝ) / d)⌉₊ - 1

theorem owner_eq {H d j : ℕ} (hlo : dyad j < (H : ℝ) / d)
    (hhi : (H : ℝ) / d ≤ 2 * dyad j) : owner H d = j := by
  have hp : 0 < (H : ℝ) / d := (pow_pos two_pos j).trans hlo
  have lo : j < ⌈logb 2 ((H : ℝ) / d)⌉₊ := Nat.lt_ceil.mpr <|
    (lt_logb_iff_rpow_lt one_lt_two hp).mpr (by simpa only [rpow_natCast] using hlo)
  have hi : ⌈logb 2 ((H : ℝ) / d)⌉₊ ≤ j + 1 := Nat.ceil_le.mpr <|
    (logb_le_iff_le_rpow one_lt_two hp).mpr (by simpa only [rpow_natCast, pow_succ, mul_comm] using hhi)
  unfold owner
  omega

/-- Count the dyad-specific marks separately on each parent. -/
def markedSum (J : Finset ℕ) (S : ℕ → Finset ℕ) (G : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ J, ∑ d ∈ S j, G j d

/-- The marked sum is literally a sum on the parent union, with its unique dyad's observable. -/
theorem markedSum_eq_sum_owner {H : ℕ} {J : Finset ℕ} {S : ℕ → Finset ℕ} (G : ℕ → ℕ → ℝ)
    (h : ∀ j ∈ J, InBand H (dyad j) (S j)) :
    markedSum J S G = ∑ d ∈ J.biUnion S, G (owner H d) d := by
  rw [sum_biUnion (pairwiseDisjoint_of_band h)]
  exact sum_congr rfl fun j hj => sum_congr rfl fun d hd => by
    rw [owner_eq (h j hj d hd).1 (h j hj d hd).2]

/-- A common parent majorant only needs to dominate the marks on the contributing rows. -/
theorem markedSum_le_sum_biUnion {H : ℕ} {J : Finset ℕ} {S : ℕ → Finset ℕ}
    {G : ℕ → ℕ → ℝ} {M : ℕ → ℝ} (h : ∀ j ∈ J, InBand H (dyad j) (S j))
    (hM : ∀ j ∈ J, ∀ d ∈ S j, G j d ≤ M d) :
    markedSum J S G ≤ ∑ d ∈ J.biUnion S, M d := by
  rw [sum_biUnion (pairwiseDisjoint_of_band h)]
  exact sum_le_sum fun j hj => sum_le_sum (hM j hj)

/-- Physical input on a single scale. `marks` allows the pointwise bound, or the
same lower bound for the reciprocal-weighted mean of **nonnegative** marks.
`G` is supplied anew on each scale, but `M` will be fixed across scales. -/
structure Row (c : ℝ) (H : ℕ) (Q : ℝ) (s : Finset ℕ) (G M : ℕ → ℝ) : Prop where
  band : InBand H Q s
  mass : c * log Q / (log H) ^ 2 ≤ ∑ d ∈ s, (1 : ℝ) / d
  marks : (∀ d ∈ s, c * Q / log Q ≤ G d) ∨
    ((∀ d ∈ s, 0 ≤ G d) ∧
      (c * Q / log Q) * (∑ d ∈ s, (1 : ℝ) / d) ≤ ∑ d ∈ s, G d / d)
  major : ∀ d ∈ s, G d ≤ M d

/-- The mass and the marks buy the same amount on every scale, even for the mean input. -/
theorem Row.marked_lower {H : ℕ} {c Q : ℝ} {s : Finset ℕ} {G M : ℕ → ℝ}
    (h : Row c H Q s G M) (hc : 0 < c) (hQ : 1 < Q) (hL : 0 < log H) :
    (c ^ 2 / 2) * (H : ℝ) / (log H) ^ 2 ≤ ∑ d ∈ s, G d := by
  have hp := zero_lt_one.trans hQ
  have hlog := log_pos hQ
  have hm : 0 ≤ c * Q / log Q := by positivity
  have havg : (∀ d ∈ s, 0 ≤ G d) ∧
      (c * Q / log Q) * (∑ d ∈ s, (1 : ℝ) / d) ≤ ∑ d ∈ s, G d / d := by
    rcases h.marks with hpt | hmean
    · refine ⟨fun d hd => hm.trans (hpt d hd), ?_⟩
      rw [mul_sum]
      apply sum_le_sum
      intro d hd
      simpa only [mul_one_div] using div_le_div_of_nonneg_right (hpt d hd) (Nat.cast_nonneg d)
    · exact hmean
  calc
    (c ^ 2 / 2) * (H : ℝ) / (log H) ^ 2 =
        (H / (2 * Q)) * ((c * Q / log Q) * (c * log Q / (log H) ^ 2)) := by
      field_simp
    _ ≤ (H / (2 * Q)) * (∑ d ∈ s, G d / d) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left h.mass hm).trans havg.2
    _ = ∑ d ∈ s, (H / (2 * Q)) * (G d / d) := mul_sum ..
    _ ≤ ∑ d ∈ s, G d := by
      apply sum_le_sum
      intro d hd
      calc
        _ = G d * (((H : ℝ) / d) / (2 * Q)) := by ring
        _ ≤ G d * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (h.band d hd).2) (havg.1 d hd)
        _ = G d := mul_one _

/-- Uniform input within one window. Only dyadic `Q` occur here. Given input
indexed by all real scales, restrict it with `fun j => ... (dyad j)`. -/
def OnDyads (c A : ℝ) (H : ℕ) (S : ℕ → Finset ℕ) (G : ℕ → ℕ → ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, (log H) ^ A ≤ dyad j → dyad j ≤ (log H) ^ (2 * A) →
    Row c H (dyad j) (S j) (G j) M

/-- Restrict an all-real-scales estimate to the powers of two, without changing the data. -/
theorem OnDyads.of_all_scales {c A : ℝ} {H : ℕ} {S : ℝ → Finset ℕ} {G : ℝ → ℕ → ℝ} {M : ℕ → ℝ}
    (h : ∀ Q ∈ Set.Icc ((log H) ^ A) ((log H) ^ (2 * A)), Row c H Q (S Q) (G Q) M) :
    OnDyads c A H (fun j => S (dyad j)) (fun j => G (dyad j)) M :=
  fun j hlo hhi => h (dyad j) ⟨hlo, hhi⟩

/-- The normalization on which an arbitrary absolute coefficient is wanted. -/
def creditUnit (H : ℕ) : ℝ := (H : ℝ) * log (log H) / (log H) ^ 2

/-- Both inequalities are retained: a lower bound for the actual marks, and
an upper bound for those same marks using the common parent credit. `bands`
records why the sets are disjoint; `owner_lower` evaluates `G` on the union. -/
structure Payment (B A : ℝ) (H : ℕ) (S : ℕ → Finset ℕ) (G : ℕ → ℕ → ℝ) (M : ℕ → ℝ) : Prop where
  bands : ∀ j ∈ window (log H) A, InBand H (dyad j) (S j)
  lower : B * creditUnit H ≤ markedSum (window (log H) A) S G
  upper : markedSum (window (log H) A) S G ≤ ∑ d ∈ (window (log H) A).biUnion S, M d

theorem Payment.disjoint {B A : ℝ} {H : ℕ} {S : ℕ → Finset ℕ} {G : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (h : Payment B A H S G M) : ((window (log H) A : Finset ℕ) : Set ℕ).PairwiseDisjoint S :=
  pairwiseDisjoint_of_band h.bands

theorem Payment.owner_lower {B A : ℝ} {H : ℕ} {S : ℕ → Finset ℕ} {G : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (h : Payment B A H S G M) :
    B * creditUnit H ≤ ∑ d ∈ (window (log H) A).biUnion S, G (owner H d) d :=
  h.lower.trans_eq (markedSum_eq_sum_owner G h.bands)

theorem Payment.union_lower {B A : ℝ} {H : ℕ} {S : ℕ → Finset ℕ} {G : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (h : Payment B A H S G M) : B * creditUnit H ≤ ∑ d ∈ (window (log H) A).biUnion S, M d :=
  h.lower.trans h.upper

/-- Aggregation interface if the local argument already delivers an absolute
credit `ρ*H/L²` per dyad, with no pointwise bound or mean left to unpack. -/
theorem window_payment_of_credit {A ρ : ℝ} {H : ℕ} {S : ℕ → Finset ℕ} {G : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (hρ : 0 ≤ ρ) (hA : 1 ≤ A) (hL : 2 ≤ log H)
    (hband : ∀ j ∈ window (log H) A, InBand H (dyad j) (S j))
    (hcredit : ∀ j ∈ window (log H) A, ρ * (H : ℝ) / (log H) ^ 2 ≤ ∑ d ∈ S j, G j d)
    (hmajor : ∀ j ∈ window (log H) A, ∀ d ∈ S j, G j d ≤ M d) :
    Payment (ρ / (2 * log 2) * A) A H S G M := by
  let J := window (log H) A
  refine ⟨hband, ?_, markedSum_le_sum_biUnion hband hmajor⟩
  calc
    _ = (A * log (log H) / (2 * log 2)) * (ρ * (H : ℝ) / (log H) ^ 2) := by unfold creditUnit; ring
    _ ≤ (J.card : ℝ) * (ρ * (H : ℝ) / (log H) ^ 2) :=
      mul_le_mul_of_nonneg_right (card_window_lower hL hA) (by positivity)
    _ = ∑ _j ∈ J, ρ * (H : ℝ) / (log H) ^ 2 := by simp
    _ ≤ markedSum J S G := sum_le_sum hcredit

/-- Fixed-length, fixed-exponent bound, with an absolute coefficient linear in `A`. -/
theorem window_payment {A c : ℝ} {H : ℕ} {S : ℕ → Finset ℕ} {G : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (hc : 0 < c) (hA : 1 ≤ A) (hL : 2 ≤ log H) (hrows : OnDyads c A H S G M) :
    Payment (c ^ 2 / (4 * log 2) * A) A H S G M := by
  have hmem (j : ℕ) (hj : j ∈ window (log H) A) :=
    (mem_window (one_le_two.trans hL) (zero_le_one.trans hA)).mp hj
  have hrow (j : ℕ) (hj : j ∈ window (log H) A) := hrows j (hmem j hj).1 (hmem j hj).2
  rw [show c ^ 2 / (4 * log 2) = (c ^ 2 / 2) / (2 * log 2) by ring]
  refine window_payment_of_credit (by positivity) hA hL (fun j hj => (hrow j hj).band) ?_
    (fun j hj => (hrow j hj).major)
  intro j hj
  apply (hrow j hj).marked_lower hc _ (zero_lt_two.trans_le hL)
  exact (one_lt_rpow (one_lt_two.trans_le hL) (zero_lt_one.trans_le hA)).trans_le (hmem j hj).1

/-- Fix `A` *after* specifying the required target `B`. The threshold in `H`
for the implication precedes the choice of *all* the data. -/
theorem eventually_at_exponent {B A c : ℝ} (hc : 0 < c) (hA : 1 ≤ A)
    (hB : B ≤ c ^ 2 / (4 * log 2) * A) :
    ∀ᶠ H : ℕ in atTop, ∀ (S : ℕ → Finset ℕ) (G : ℕ → ℕ → ℝ) (M : ℕ → ℝ),
      OnDyads c A H S G M → Payment B A H S G M := by
  have ht : Tendsto (fun H : ℕ => log H) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 2] with H hL S G M hrows
  have h := window_payment hc hA hL hrows
  have hu : 0 ≤ creditUnit H := by
    have := log_nonneg (one_le_two.trans hL)
    unfold creditUnit
    positivity
  exact ⟨h.bands, (mul_le_mul_of_nonneg_right hB hu).trans h.lower, h.upper⟩

/-- Quantitative elimination of the target: works for every sufficiently large
fixed `A`, and only then takes the large-`H` limit. -/
theorem eventually_all_families {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ H : ℕ in atTop, ∀ (S : ℕ → Finset ℕ) (G : ℕ → ℕ → ℝ) (M : ℕ → ℝ),
      OnDyads c A H S G M → Payment B A H S G M := by
  have hp : 0 < c ^ 2 / (4 * log 2) := by have := log_pos (one_lt_two : (1 : ℝ) < 2); positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_id.const_mul_atTop hp).eventually_ge_atTop B]
    with A hA hB
  exact eventually_at_exponent hc hA hB

section Family

variable {c : ℝ} {S : ℝ → ℕ → ℤ → ℕ → Finset ℕ} {G : ℝ → ℕ → ℤ → ℕ → ℕ → ℝ}
  {M : ℕ → ℤ → ℕ → ℝ}

/-- The hypothesis uses a single absolute `c`. Windows, good parent families
and marks may depend on `A`, `H` and the signed start; localizing a mark to
its parent majorant does not change the start. Both `H` thresholds precede `a`. -/
theorem eventually_payment (hc : 0 < c)
    (hrows : ∀ᶠ A : ℝ in atTop, ∀ᶠ H : ℕ in atTop, ∀ a : ℤ,
      OnDyads c A H (S A H a) (G A H a) (M H a)) (B : ℝ) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ H : ℕ in atTop, ∀ a : ℤ,
      Payment B A H (S A H a) (G A H a) (M H a) := by
  filter_upwards [eventually_all_families hc B, hrows] with A hpay hA
  filter_upwards [hpay, hA] with H hp hH a
  exact hp _ _ _ (hH a)

/-- Direct parent-union version: the exponent is fixed before the length or start. -/
theorem exists_exponent_union (hc : 0 < c)
    (hrows : ∀ᶠ A : ℝ in atTop, ∀ᶠ H : ℕ in atTop, ∀ a : ℤ,
      OnDyads c A H (S A H a) (G A H a) (M H a)) (B : ℝ) :
    ∃ A : ℝ, ∀ᶠ H : ℕ in atTop, ∀ a : ℤ,
      B * creditUnit H ≤ ∑ d ∈ (window (log H) A).biUnion (S A H a), M H a d := by
  obtain ⟨A, hA⟩ := (eventually_payment hc hrows B).exists
  exact ⟨A, hA.mono fun H hH a => (hH a).union_lower⟩

end Family

/-- When the physical input only gives witnesses *per dyad*, they can be chosen
after the length and start are known. Even a cofinal set of good exponents
suffices; use `.frequently` for an eventual input. -/
theorem exists_exponent_of_local_exists {c : ℝ} {M : ℕ → ℤ → ℕ → ℝ} (hc : 0 < c)
    (hrows : ∃ᶠ A : ℝ in atTop, ∀ᶠ H : ℕ in atTop, ∀ (a : ℤ) (j : ℕ),
      (log H) ^ A ≤ dyad j → dyad j ≤ (log H) ^ (2 * A) →
        ∃ (s : Finset ℕ) (g : ℕ → ℝ), Row c H (dyad j) s g (M H a)) (B : ℝ) :
    ∃ A : ℝ, ∀ᶠ H : ℕ in atTop, ∀ a : ℤ, ∃ (S : ℕ → Finset ℕ) (G : ℕ → ℕ → ℝ),
      OnDyads c A H S G (M H a) ∧ Payment B A H S G (M H a) := by
  obtain ⟨A, hA, hpay⟩ := (hrows.and_eventually (eventually_all_families hc B)).exists
  refine ⟨A, ?_⟩
  filter_upwards [hA, hpay] with H hH hp a
  choose! S G hSG using hH a
  exact ⟨S, G, hSG, hp S G _ hSG⟩

end
end Erdos970.Dyads3
