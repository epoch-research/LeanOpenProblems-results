import Submission.R970.TransferAudit14
import Submission.R970.SourceLift14
import Submission.R970.Pair14

/-!
# Global dirty-prefix purge (f167)

All tests use one physical prime phase and one dictionary of canonical rationals.
We count **distinct prefixes**, not occurrences of prefixes in boxes. The finite
count has no interval restriction on the prefixes. The large-height threshold is
independent of all finite data; in fact it works simultaneously for all `A ≥ 1`.
-/

namespace Erdos970.Dirty14
open Filter Real
open scoped Classical
noncomputable section

/-- The literal physical economy test on the original row. -/
abbrev Economical (H : ℝ) (m : ℕ) (rm : ℤ) (B : ℚ) : Prop :=
  ((SourceLift14.row B m rm).den : ℝ) * (1 + |(B : ℝ)| / H) ≤ H ^ (1/1000 : ℝ)

/-- Agreement of a signed row representative with the physical phase. -/
abbrev Coherent (a : ℕ → ℤ) (m : ℕ) (rm : ℤ) : Prop :=
  ∀ p ∈ m.primeFactors, rm ≡ a p [ZMOD (p : ℤ)]

/-- The cutoff is real and the inequality at each prime is strict. -/
abbrev Rough (w : ℝ) (m : ℕ) : Prop := ∀ p ∈ m.primeFactors, w < (p : ℝ)

/-- Two *different* dictionary members pass the full economy test. -/
def Dirty (H : ℝ) (D : Finset ℚ) (r : ℕ → ℤ) (m : ℕ) : Prop :=
  ∃ B ∈ D, ∃ B' ∈ D, B ≠ B' ∧ Economical H m (r m) B ∧ Economical H m (r m) B'

/-- The single discard set to use in all boxes and tests. -/
def dirtyPrefixes (H : ℝ) (M : Finset ℕ) (D : Finset ℚ) (r : ℕ → ℤ) : Finset ℕ :=
  M.filter (Dirty H D r)

@[simp] theorem mem_dirtyPrefixes {H : ℝ} {M : Finset ℕ} {D : Finset ℚ} {r : ℕ → ℤ} {m : ℕ} :
    m ∈ dirtyPrefixes H M D r ↔ m ∈ M ∧ Dirty H D r m := Finset.mem_filter

/-! ## The fixed-pair charge -/

private theorem defect_pos (m : ℕ) (a : ℕ → ℤ) (B : ℚ) : 0 < SourceLift14.defect m a B :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

/-- The part outside the cross determinant is paid by the two *physical* miss products. -/
theorem outside_le_product_of_defects (m : ℕ) (a : ℕ → ℤ) (B B' : ℚ) :
    TransferAudit14.outside m (Pair14.crossDet B B').natAbs ≤
      SourceLift14.defect m a B * SourceLift14.defect m a B' :=
  Nat.le_of_dvd (Nat.mul_pos (defect_pos ..) (defect_pos ..))
    (TransferAudit14.outside_dvd_defects m a B.num B.den B'.num B'.den)

theorem defect_le_of_economical {H : ℝ} {m : ℕ} {rm : ℤ} {a : ℕ → ℤ} {B : ℚ}
    (hH : 0 < H) (hs : Squarefree m) (ha : Coherent a m rm) (he : Economical H m rm B) :
    (SourceLift14.defect m a B : ℝ) ≤ H ^ (1/1000 : ℝ) := calc
  _ ≤ ((SourceLift14.row B m rm).den : ℝ) := by
    rw [SourceLift14.row_den_eq_den_mul_defect B rm a hs ha]
    exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ B.den_pos)
  _ ≤ _ * (1 + |(B : ℝ)| / H) := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hH.le))
  _ ≤ _ := he

/-- A literal residual bound for a pair, with no exceptional denominator primes. -/
theorem outside_le_of_economical {H : ℝ} {m : ℕ} {rm : ℤ} {a : ℕ → ℤ} {B B' : ℚ}
    (hH : 0 < H) (hs : Squarefree m) (ha : Coherent a m rm)
    (hB : Economical H m rm B) (hB' : Economical H m rm B') :
    (TransferAudit14.outside m (Pair14.crossDet B B').natAbs : ℝ) ≤ H ^ (1/500 : ℝ) := calc
  _ ≤ (SourceLift14.defect m a B : ℝ) * SourceLift14.defect m a B' := by
    exact_mod_cast outside_le_product_of_defects m a B B'
  _ ≤ H ^ (1/1000 : ℝ) * H ^ (1/1000 : ℝ) := mul_le_mul
    (defect_le_of_economical hH hs ha hB) (defect_le_of_economical hH hs ha hB')
    (Nat.cast_nonneg _) (rpow_nonneg hH.le _)
  _ = _ := by rw [← rpow_add hH]; norm_num

/-- Uniform count of subsets of rough determinant primes, from the product of
those primes, not from an assumed divisor-function estimate. -/
theorem rough_subsets_le_exp {N : ℕ} {w V : ℝ} (hN : N ≠ 0) (hw : 1 < w) (hV : (N : ℝ) ≤ V) :
    (2 : ℝ) ^ (TransferAudit14.detPrimes N ⌊w⌋₊).card ≤ exp (log 2 * log V / log w) := by
  let k := (TransferAudit14.detPrimes N ⌊w⌋₊).card
  have hw0 := zero_lt_one.trans hw
  have hpow : w ^ k ≤ V := calc
    _ ≤ ((⌊w⌋₊ : ℝ) + 1) ^ k := pow_le_pow_left₀ hw0.le (Nat.lt_floor_add_one w).le _
    _ ≤ (N : ℝ) := by exact_mod_cast TransferAudit14.rough_power_le N ⌊w⌋₊ hN
    _ ≤ V := hV
  have hk := log_le_log (pow_pos hw0 k) hpow
  rw [log_pow] at hk
  apply (log_le_iff_le_exp (pow_pos (by norm_num : (0 : ℝ) < 2) k)).mp
  rw [log_pow]
  apply (le_div_iff₀ (log_pos hw)).mpr
  linarith only [mul_le_mul_of_nonneg_left hk (log_pos (by norm_num : (1 : ℝ) < 2)).le]

/-- Number of prefixes charged to a specified ordered pair of distinct sources. -/
theorem pair_card_le (M : Finset ℕ) (a r : ℕ → ℤ) {B B' : ℚ} {H w V : ℝ}
    (hH : 0 < H) (hw : 1 < w) (hne : B ≠ B')
    (hB : (Pair14.height B : ℝ) ≤ V) (hB' : (Pair14.height B' : ℝ) ≤ V)
    (hs : ∀ m ∈ M, Squarefree m) (hrough : ∀ m ∈ M, Rough w m)
    (ha : ∀ m ∈ M, Coherent a m (r m))
    (he : ∀ m ∈ M, Economical H m (r m) B ∧ Economical H m (r m) B') :
    (M.card : ℝ) ≤ exp (log 2 * log (2 * V^2) / log w) * (H ^ (1/500 : ℝ) + 1) := by
  let N := (Pair14.crossDet B B').natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr (Pair14.crossDet_eq_zero_iff.not.mpr hne)
  have hV : (N : ℝ) ≤ 2 * V^2 := by
    simpa only [N, Nat.cast_natAbs, Int.cast_abs] using Pair14.abs_crossDet_le hB hB'
  have henc := TransferAudit14.card_dirty M (N := N) (w := ⌊w⌋₊) (B := ⌊H ^ (1/500 : ℝ)⌋₊) hN hs
    (fun m hm p hp => (Nat.floor_lt (zero_lt_one.trans hw).le).mpr (hrough m hm p hp))
    (fun m hm => Nat.le_floor (outside_le_of_economical hH (hs m hm) (ha m hm) (he m hm).1 (he m hm).2))
  calc
    _ ≤ (2 : ℝ) ^ (TransferAudit14.detPrimes N ⌊w⌋₊).card * ((⌊H ^ (1/500 : ℝ)⌋₊ : ℝ) + 1) := by
      exact_mod_cast henc
    _ ≤ _ := mul_le_mul (rough_subsets_le_exp hN hw hV)
      (add_le_add_left (Nat.floor_le (rpow_nonneg hH.le _)) _) (by positivity) (exp_pos _).le

/-! ## One union over all pairs in the dictionary -/

/-- Explicit bound on the actual global discard set. No hypothesis on the size
of `M` (in any interval), and no factor for boxes, tests, or dyads. -/
theorem card_dirty_le (M : Finset ℕ) (D : Finset ℚ) (a r : ℕ → ℤ) {H w V : ℝ}
    (hH : 0 < H) (hw : 1 < w) (hV : ∀ B ∈ D, (Pair14.height B : ℝ) ≤ V)
    (hs : ∀ m ∈ M, Squarefree m) (hrough : ∀ m ∈ M, Rough w m)
    (ha : ∀ m ∈ M, Coherent a m (r m)) :
    ((dirtyPrefixes H M D r).card : ℝ) ≤
      (D.card : ℝ)^2 * exp (log 2 * log (2 * V^2) / log w) * (H ^ (1/500 : ℝ) + 1) := by
  let hit (t : ℚ × ℚ) := M.filter fun m => Economical H m (r m) t.1 ∧ Economical H m (r m) t.2
  let cap := exp (log 2 * log (2 * V^2) / log w) * (H ^ (1/500 : ℝ) + 1)
  have hcover : dirtyPrefixes H M D r ⊆ D.offDiag.biUnion hit := by
    intro m hm
    obtain ⟨hm, B, hB, B', hB', hne, he, he'⟩ := mem_dirtyPrefixes.mp hm
    exact Finset.mem_biUnion.mpr ⟨(B, B'), Finset.mem_offDiag.mpr ⟨hB, hB', hne⟩,
      Finset.mem_filter.mpr ⟨hm, he, he'⟩⟩
  have hp (t : ℚ × ℚ) (ht : t ∈ D.offDiag) : ((hit t).card : ℝ) ≤ cap := by
    obtain ⟨hB, hB', hne⟩ := Finset.mem_offDiag.mp ht
    exact pair_card_le _ a r hH hw hne (hV _ hB) (hV _ hB')
      (fun m hm => hs m (Finset.mem_filter.mp hm).1)
      (fun m hm => hrough m (Finset.mem_filter.mp hm).1)
      (fun m hm => ha m (Finset.mem_filter.mp hm).1) (fun _ hm => (Finset.mem_filter.mp hm).2)
  have hd : (D.offDiag.card : ℝ) ≤ (D.card : ℝ)^2 := by
    exact_mod_cast (show D.offDiag.card ≤ D.card ^ 2 by rw [Finset.offDiag_card, pow_two]; omega)
  calc
    _ ≤ ((∑ t ∈ D.offDiag, (hit t).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
    _ = ∑ t ∈ D.offDiag, ((hit t).card : ℝ) := Nat.cast_sum ..
    _ ≤ ∑ _ ∈ D.offDiag, cap := Finset.sum_le_sum hp
    _ = D.offDiag.card * cap := by simp [nsmul_eq_mul]
    _ ≤ (D.card : ℝ)^2 * cap := mul_le_mul_of_nonneg_right hd (by dsimp [cap]; positivity)
    _ = _ := (mul_assoc ..).symm

/-! ## Paying for the pairs and their determinant-prime subsets -/

private theorem eventually_polylog_le (C : ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ H : ℝ in atTop, (log H)^C ≤ H^s := by
  have hp := (isLittleO_log_rpow_rpow_atTop C hs).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (0 : ℝ), tendsto_log_atTop.eventually_ge_atTop 0, hp]
    with H hH hL hp
  change ‖(log H)^C‖ ≤ 1 * ‖H^s‖ at hp
  simpa only [Real.norm_of_nonneg (rpow_nonneg hL C), Real.norm_of_nonneg (rpow_nonneg hH s),
    one_mul] using hp

private theorem eventually_rough_factor_le {s : ℝ} (hs : 0 < s) :
    ∀ᶠ H : ℝ in atTop, ∀ A : ℝ, 1 ≤ A →
      exp (log 2 * log (2 * (H^3)^2) / log ((log H)^A)) ≤ H^s := by
  have hll := (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (7 * log 2 / s)
  filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_atTop.eventually_gt_atTop 1, hll]
    with H hH hL hll
  intro A hA
  have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hH
  have hw : log H ≤ (log H)^A := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL.le hA
  have hdet : 2 * (H^3)^2 ≤ H^7 := calc
    _ ≤ H * (H^3)^2 := mul_le_mul_of_nonneg_right hH (sq_nonneg _)
    _ = _ := by ring
  have hlog := log_le_log (by positivity) hdet
  rw [log_pow] at hlog
  have hpay := (div_le_iff₀ hs).mp (hll.trans (log_le_log (zero_lt_one.trans hL) hw))
  rw [rpow_def_of_pos hH0, exp_le_exp]
  apply (div_le_iff₀ (log_pos (hL.trans_le hw))).mpr
  calc
    _ ≤ log 2 * (7 * log H) := mul_le_mul_of_nonneg_left hlog (log_pos (by norm_num)).le
    _ = log H * (7 * log 2) := by ring
    _ ≤ log H * (log ((log H)^A) * s) := mul_le_mul_of_nonneg_left hpay (zero_lt_one.trans hL).le
    _ = _ := by ring

/-- Uniform statement at one height. `M` can be the union of all prefixes of
all boxes; there is no hypothesis on its cardinality or on any of its slices. -/
abbrev CountAt (H C e : ℝ) : Prop :=
  ∀ (A : ℝ), 1 ≤ A → ∀ (M : Finset ℕ) (D : Finset ℚ) (a r : ℕ → ℤ),
    (∀ B ∈ D, (Pair14.height B : ℝ) ≤ H^3) → (D.card : ℝ) ≤ (log H)^C →
    (∀ m ∈ M, Squarefree m) → (∀ m ∈ M, Rough ((log H)^A) m) →
    (∀ m ∈ M, Coherent a m (r m)) → ((dirtyPrefixes H M D r).card : ℝ) ≤ H^e

/-- In fact the exponent is `0.002 + ε` for *every* fixed `ε > 0`.
The threshold precedes even `A`, and in particular precedes `D, M, a, r`. -/
theorem eventually_card_dirty_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, CountAt H C (1/500 + ε) := by
  let s := ε/4
  have hs : 0 < s := div_pos hε (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_polylog_le C hs, eventually_rough_factor_le hs,
    (tendsto_rpow_atTop hs).eventually_ge_atTop 2] with H hH hL hpoly hrough htwo
  intro A hA M D a r hV hD hsq hw ha
  have hH0 := zero_lt_one.trans_le hH
  have hcut : 1 < (log H)^A := hL.trans_le (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hL.le hA)
  have hplus : H ^ (1/500 : ℝ) + 1 ≤ H ^ (1/500 : ℝ) * H^s := calc
    _ ≤ H ^ (1/500 : ℝ) + H ^ (1/500 : ℝ) := add_le_add le_rfl (one_le_rpow hH (by norm_num))
    _ = H ^ (1/500 : ℝ) * 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htwo (rpow_nonneg hH0.le _)
  calc
    _ ≤ _ := card_dirty_le M D a r hH0 hcut hV hsq hw ha
    _ ≤ (H^s)^2 * H^s * (H ^ (1/500 : ℝ) * H^s) := mul_le_mul (mul_le_mul
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hD.trans hpoly) 2) (hrough A hA)
      (exp_pos _).le (sq_nonneg _)) hplus (by positivity) (by positivity)
    _ = H^(1/500 + ε) := by
      simp only [pow_two, ← rpow_add hH0]
      congr 1; dsimp only [s]; ring

/-- Literal `H^0.003` count for the global squarefree rough purge. -/
theorem eventually_card_dirty (C : ℝ) : ∀ᶠ H : ℝ in atTop, CountAt H C (3/1000) := by
  simpa only [show (1/500 + 1/1000 : ℝ) = 3/1000 by norm_num] using
    eventually_card_dirty_le C (show (0 : ℝ) < 1/1000 by norm_num)

/-- Natural-height interface to the same uniform real-power bound. -/
theorem eventually_card_dirty_nat (C : ℝ) : ∀ᶠ H : ℕ in atTop, CountAt H C (3/1000) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_card_dirty C)

/-- All admissible prefixes in the example slab, endpoints inclusive. -/
def prefixSlab (H A : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈H ^ (11/20 : ℝ)⌉₊ ⌊H ^ (7/10 : ℝ)⌋₊).filter fun m =>
    Squarefree m ∧ Rough ((log H)^A) m

@[simp] theorem mem_prefixSlab {H A : ℝ} {m : ℕ} (hH : 0 ≤ H) : m ∈ prefixSlab H A ↔
    H ^ (11/20 : ℝ) ≤ m ∧ (m : ℝ) ≤ H ^ (7/10 : ℝ) ∧ Squarefree m ∧ Rough ((log H)^A) m := by
  simp only [prefixSlab, Finset.mem_filter, Finset.mem_Icc, Nat.ceil_le,
    Nat.le_floor_iff (rpow_nonneg hH _), and_assoc]

/-- Count the entire slab, not a chosen list or a per-dyad family. -/
theorem eventually_card_dirty_slab (C : ℝ) : ∀ᶠ H : ℝ in atTop,
    ∀ (A : ℝ), 1 ≤ A → ∀ (D : Finset ℚ) (a r : ℕ → ℤ),
    (∀ B ∈ D, (Pair14.height B : ℝ) ≤ H^3) → (D.card : ℝ) ≤ (log H)^C →
    (∀ m ∈ prefixSlab H A, Coherent a m (r m)) →
    ((dirtyPrefixes H (prefixSlab H A) D r).card : ℝ) ≤ H ^ (3/1000 : ℝ) := by
  filter_upwards [eventually_card_dirty C] with H h
  intro A hA D a r hV hD ha
  exact h A hA _ D a r hV hD (fun _ hm => (Finset.mem_filter.mp hm).2.1)
    (fun _ hm => (Finset.mem_filter.mp hm).2.2) ha

/-! ## The canonical source on every surviving prefix -/

/-- The whole clean-prefix selection is made before any terminal or test is chosen. -/
def economicalSources (H : ℝ) (D : Finset ℚ) (r : ℕ → ℤ) (m : ℕ) : Finset ℚ :=
  D.filter (Economical H m (r m))

@[simp] theorem mem_economicalSources {H : ℝ} {D : Finset ℚ} {r : ℕ → ℤ} {m : ℕ} {B : ℚ} :
    B ∈ economicalSources H D r m ↔ B ∈ D ∧ Economical H m (r m) B := Finset.mem_filter

theorem not_dirty_iff {H : ℝ} {D : Finset ℚ} {r : ℕ → ℤ} {m : ℕ} :
    ¬ Dirty H D r m ↔ (economicalSources H D r m).card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · intro hc B hB B' hB'
    obtain ⟨hd, he⟩ := mem_economicalSources.mp hB
    obtain ⟨hd', he'⟩ := mem_economicalSources.mp hB'
    exact Classical.byContradiction fun hne => hc ⟨B, hd, B', hd', hne, he, he'⟩
  · rintro hu ⟨B, hB, B', hB', hne, he, he'⟩
    exact hne (hu B (mem_economicalSources.mpr ⟨hB, he⟩) B' (mem_economicalSources.mpr ⟨hB', he'⟩))

theorem card_sources_le_one_of_survives {H : ℝ} {D : Finset ℚ} {r : ℕ → ℤ} {M : Finset ℕ} {m : ℕ}
    (hm : m ∈ M) (hc : m ∉ dirtyPrefixes H M D r) : (economicalSources H D r m).card ≤ 1 :=
  not_dirty_iff.mp fun h => hc (mem_dirtyPrefixes.mpr ⟨hm, h⟩)

/-- `some B` exactly for a singleton economical set; `none` on an empty set and
also on a discarded dirty prefix. No tie-breaking among sources is needed. -/
def source? (H : ℝ) (D : Finset ℚ) (r : ℕ → ℤ) (m : ℕ) : Option ℚ :=
  if h : ∃ B, economicalSources H D r m = {B} then some h.choose else none

theorem source?_eq_some_iff_singleton {H : ℝ} {D : Finset ℚ} {r : ℕ → ℤ} {m : ℕ} {B : ℚ} :
    source? H D r m = some B ↔ economicalSources H D r m = {B} := by
  rw [source?]
  split
  · rename_i h
    constructor
    · intro he
      exact h.choose_spec.trans (congrArg (fun q : ℚ => ({q} : Finset ℚ)) (Option.some.inj he))
    · intro he
      exact congrArg some (Finset.singleton_inj.mp (h.choose_spec.symm.trans he))
  · rename_i h
    exact ⟨nofun, fun he => (h ⟨B, he⟩).elim⟩

/-- Client-facing characterization on `M` minus the one global discard set. -/
theorem source?_eq_some_iff {H : ℝ} {D : Finset ℚ} {r : ℕ → ℤ} {M : Finset ℕ} {m : ℕ} {B : ℚ}
    (hm : m ∈ M) (hc : m ∉ dirtyPrefixes H M D r) :
    source? H D r m = some B ↔ B ∈ D ∧ Economical H m (r m) B := by
  rw [source?_eq_some_iff_singleton, Finset.eq_singleton_iff_unique_mem, ← mem_economicalSources]
  exact ⟨And.left, fun hB => ⟨hB, fun x hx =>
    Finset.card_le_one.mp (card_sources_le_one_of_survives hm hc) x hx B hB⟩⟩

theorem source?_eq_none_iff {H : ℝ} {D : Finset ℚ} {r : ℕ → ℤ} {M : Finset ℕ} {m : ℕ}
    (hm : m ∈ M) (hc : m ∉ dirtyPrefixes H M D r) :
    source? H D r m = none ↔ ¬ ∃ B ∈ D, Economical H m (r m) B := by
  constructor
  · rintro hn ⟨B, hB, he⟩
    have hbad := hn.symm.trans ((source?_eq_some_iff hm hc).mpr ⟨hB, he⟩)
    cases hbad
  · intro h
    by_contra hn
    obtain ⟨B, hB⟩ := Option.ne_none_iff_exists.mp hn
    exact h ⟨B, (source?_eq_some_iff hm hc).mp hB.symm⟩

/-- Even if another box uses a different coherent lift at this prefix, it has
exactly the same economy predicate, not just the same set of prime fits. -/
theorem economical_iff_of_coherent {H : ℝ} {m : ℕ} {r s : ℤ} {a : ℕ → ℤ} (B : ℚ)
    (hsq : Squarefree m) (hr : Coherent a m r) (hs : Coherent a m s) :
    Economical H m r B ↔ Economical H m s B := by
  unfold Economical
  rw [SourceLift14.row_den_eq_den_mul_defect B r a hsq hr,
    SourceLift14.row_den_eq_den_mul_defect B s a hsq hs]

/-- A witness obtained in any box with a coherent representative identifies the
same `Option ℚ` at this `m`; neither the box nor its tests index the map. -/
theorem source?_eq_some_iff_of_coherent {H : ℝ} {D : Finset ℚ} {r a : ℕ → ℤ} {M : Finset ℕ}
    {m : ℕ} {s : ℤ} {B : ℚ} (hm : m ∈ M) (hc : m ∉ dirtyPrefixes H M D r)
    (hsq : Squarefree m) (hr : Coherent a m (r m)) (hs : Coherent a m s) :
    source? H D r m = some B ↔ B ∈ D ∧ Economical H m s B := by
  rw [source?_eq_some_iff hm hc, economical_iff_of_coherent B hsq hr hs]

/-! ## Leaves and slab mass -/

/-- Actual leaf integers with `d=m*P*g`: count a prefix's leaves across *all*
boxes by terminal and combined short-factor product. No unique encoding needed. -/
theorem card_le_of_leaf_factorizations (F : Finset ℕ) (m : ℕ) {Z G : ℝ} (hZ : 0 ≤ Z) (hG : 0 ≤ G)
    (hf : ∀ d ∈ F, ∃ P g : ℕ, 0 < P ∧ (P : ℝ) ≤ Z ∧ 0 < g ∧ (g : ℝ) ≤ G ∧ d = m*P*g) :
    (F.card : ℝ) ≤ Z * G := by
  let U := Finset.Ioc 0 ⌊Z⌋₊ ×ˢ Finset.Ioc 0 ⌊G⌋₊
  let f (t : ℕ × ℕ) := m * t.1 * t.2
  have hsub : F ⊆ U.image f := by
    intro d hd
    obtain ⟨P, g, hp, hP, hg, hG', rfl⟩ := hf d hd
    exact Finset.mem_image.mpr ⟨(P, g), Finset.mem_product.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hp, Nat.le_floor hP⟩, Finset.mem_Ioc.mpr ⟨hg, Nat.le_floor hG'⟩⟩, rfl⟩
  calc
    _ ≤ (U.card : ℝ) := Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_image_le)
    _ = (⌊Z⌋₊ : ℝ) * (⌊G⌋₊ : ℝ) := by simp [U]
    _ ≤ _ := mul_le_mul (Nat.floor_le hZ) (Nat.floor_le hG) (Nat.cast_nonneg _) hZ

/-- Finite product-card incidence bound. Fibres count actual leaves (use tagged
leaves if multiplicities are intended), not just the leaves of one box at `m`. -/
theorem card_incidence_le {ι κ : Type*} [DecidableEq κ] (L : Finset ι) (S : Finset κ) (pref : ι → κ)
    {K : ℝ} (hf : ∀ m ∈ S, ((L.filter fun x => pref x = m).card : ℝ) ≤ K) :
    ((L.filter fun x => pref x ∈ S).card : ℝ) ≤ S.card * K := calc
  _ = ∑ m ∈ S, ((L.filter fun x => pref x = m).card : ℝ) := by
    exact_mod_cast (Finset.sum_card_fiberwise_eq_card_filter L S pref).symm
  _ ≤ ∑ _ ∈ S, K := Finset.sum_le_sum hf
  _ = _ := by simp [nsmul_eq_mul]

/-- Loss from removing every leaf incident with a discarded prefix, for any
real weight with the stated upper bound on the removed leaves. -/
theorem weighted_incidence_le {ι κ : Type*} [DecidableEq κ] (L : Finset ι) (S : Finset κ)
    (pref : ι → κ) (v : ι → ℝ) {K W : ℝ}
    (hf : ∀ m ∈ S, ((L.filter fun x => pref x = m).card : ℝ) ≤ K) (hW : 0 ≤ W)
    (hv : ∀ x ∈ L, pref x ∈ S → v x ≤ W) :
    (∑ x ∈ L with pref x ∈ S, v x) ≤ S.card * K * W := calc
  _ ≤ ∑ _ ∈ L.filter (fun x => pref x ∈ S), W :=
    Finset.sum_le_sum fun x hx => hv x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  _ = ((L.filter fun x => pref x ∈ S).card : ℝ) * W := by simp [nsmul_eq_mul]
  _ ≤ _ := mul_le_mul_of_nonneg_right (card_incidence_le L S pref hf) hW

/-- `T` carries the short axes' subpower overhead; at weight one this is the
`H^0.433 * T` leaf-count bound. Take `S := dirtyPrefixes H M D r`. -/
theorem weighted_loss_le {ι : Type*} (L : Finset ι) (S : Finset ℕ) (pref : ι → ℕ) (v : ι → ℝ)
    {H T W : ℝ} (hH : 0 < H) (hS : (S.card : ℝ) ≤ H ^ (3/1000 : ℝ)) (hT : 0 ≤ T)
    (hf : ∀ m ∈ S, ((L.filter fun x => pref x = m).card : ℝ) ≤ H ^ (43/100 : ℝ) * T)
    (hW : 0 ≤ W) (hv : ∀ x ∈ L, pref x ∈ S → v x ≤ W) :
    (∑ x ∈ L with pref x ∈ S, v x) ≤ H ^ (433/1000 : ℝ) * T * W := calc
  _ ≤ _ := weighted_incidence_le L S pref v hf hW hv
  _ ≤ H ^ (3/1000 : ℝ) * (H ^ (43/100 : ℝ) * T) * W := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hS (mul_nonneg (rpow_nonneg hH.le _) hT)) hW
  _ = _ := by rw [← mul_assoc, ← rpow_add hH]; norm_num

universe u
/-- A relative slab estimate, with both geometric/mass inputs explicit. For
`X ≤ d ≤ 2X` take `v d = Y/d`, for instance `Y=1` or `Y=H`. A subpower
short-factor count eventually costs at most `H^0.01`. If `X ≥ H/(log H)^K`
and total mass is at least `Y/(log H)^J`, the loss fraction is at most `H^-0.5`. -/
theorem eventually_slab_weighted_loss (K J : ℝ) : ∀ᶠ H : ℝ in atTop,
    ∀ (ι : Type u) (L : Finset ι) (S : Finset ℕ) (pref : ι → ℕ) (v : ι → ℝ) (X Y : ℝ),
    (S.card : ℝ) ≤ H ^ (3/1000 : ℝ) →
    (∀ m ∈ S, ((L.filter fun x => pref x = m).card : ℝ) ≤ H ^ (43/100 : ℝ) * H ^ (1/100 : ℝ)) →
    0 ≤ Y → H / (log H)^K ≤ X → (∀ x ∈ L, pref x ∈ S → v x ≤ Y/X) →
    Y / (log H)^J ≤ ∑ x ∈ L, v x →
    (∑ x ∈ L with pref x ∈ S, v x) ≤ H ^ (-1/2 : ℝ) * ∑ x ∈ L, v x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_polylog_le (J+K) (show (0 : ℝ) < 1/100 by norm_num)] with H hH hL hpoly
  intro ι L S pref v X Y hS hf hY hX hv hmass
  have hH0 := zero_lt_one.trans_le hH
  have hK := rpow_pos_of_pos hL K
  have hJ := rpow_pos_of_pos hL J
  have hX0 := (div_pos hH0 hK).trans_le hX
  have hfrac : H ^ (433/1000 : ℝ) * H ^ (1/100 : ℝ) / X ≤ H ^ (-1/2 : ℝ) / (log H)^J := by
    apply (div_le_div_iff₀ hX0 hJ).mpr
    apply (mul_le_mul_iff_left₀ hK).mp
    calc
      _ = (H ^ (433/1000 : ℝ) * H ^ (1/100 : ℝ)) * (log H)^(J+K) := by rw [rpow_add hL]; ring
      _ ≤ (H ^ (433/1000 : ℝ) * H ^ (1/100 : ℝ)) * H ^ (1/100 : ℝ) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = H ^ (453/1000 : ℝ) := by rw [← rpow_add hH0, ← rpow_add hH0]; norm_num
      _ ≤ H ^ (1/2 : ℝ) := rpow_le_rpow_of_exponent_le hH (by norm_num)
      _ = H ^ (-1/2 : ℝ) * H := by rw [← rpow_add_one hH0.ne']; norm_num
      _ ≤ H ^ (-1/2 : ℝ) * (X * (log H)^K) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hK).mp hX) (rpow_nonneg hH0.le _)
      _ = _ := by ring
  calc
    _ ≤ _ := weighted_loss_le L S pref v hH0 hS (rpow_nonneg hH0.le _) hf (div_nonneg hY hX0.le) hv
    _ = Y * (H ^ (433/1000 : ℝ) * H ^ (1/100 : ℝ) / X) := by ring
    _ ≤ Y * (H ^ (-1/2 : ℝ) / (log H)^J) := mul_le_mul_of_nonneg_left hfrac hY
    _ = H ^ (-1/2 : ℝ) * (Y / (log H)^J) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (rpow_nonneg hH0.le _)

/-- Translate a relative loss bound into a lower bound on the retained slab mass. -/
theorem retained_mass_ge {ι κ : Type*} [DecidableEq κ] (L : Finset ι) (S : Finset κ)
    (pref : ι → κ) (v : ι → ℝ) {δ : ℝ}
    (hloss : (∑ x ∈ L with pref x ∈ S, v x) ≤ δ * ∑ x ∈ L, v x) :
    (1-δ) * (∑ x ∈ L, v x) ≤ ∑ x ∈ L with pref x ∉ S, v x := by
  linarith only [hloss, Finset.sum_filter_add_sum_filter_not L (fun x => pref x ∈ S) v]

/-- End-to-end harmonic slab purge. The prefix set is formed from the actual
leaves, not counted per box. A leaf factors as `pref d * P * g`, where only the
size of the *product* `g` of the short axes matters. The total mass lower bound
is an input from slab construction; it does not follow from prefix counting. -/
theorem eventually_retained_harmonic_mass (C K J : ℝ) : ∀ᶠ H : ℝ in atTop,
    ∀ (A : ℝ), 1 ≤ A → ∀ (D : Finset ℚ) (a r : ℕ → ℤ) (L : Finset ℕ) (pref : ℕ → ℕ) (X Y : ℝ),
    (∀ B ∈ D, (Pair14.height B : ℝ) ≤ H^3) → (D.card : ℝ) ≤ (log H)^C →
    (∀ d ∈ L, Squarefree (pref d) ∧ Rough ((log H)^A) (pref d) ∧ Coherent a (pref d) (r (pref d))) →
    (∀ d ∈ L, ∃ P g : ℕ, 0 < P ∧ (P : ℝ) ≤ H ^ (43/100 : ℝ) ∧ 0 < g ∧
      (g : ℝ) ≤ H ^ (1/100 : ℝ) ∧ d = pref d * P * g) →
    0 ≤ Y → H / (log H)^K ≤ X → (∀ d ∈ L, X ≤ (d : ℝ)) →
    Y / (log H)^J ≤ ∑ d ∈ L, Y/d →
    (1 - H ^ (-1/2 : ℝ)) * (∑ d ∈ L, Y/d) ≤ ∑ d ∈ L with ¬Dirty H D r (pref d), Y/d := by
  filter_upwards [eventually_card_dirty C, eventually_slab_weighted_loss K J,
    eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_gt_atTop 0] with H hcount hloss hH hlog
  intro A hA D a r L pref X Y hV hD hprefix hprod hY hX hd hmass
  let M := L.image pref
  let S := dirtyPrefixes H M D r
  have hM (m : ℕ) (hm : m ∈ M) : Squarefree m ∧ Rough ((log H)^A) m ∧ Coherent a m (r m) := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
    exact hprefix d hd
  have hS := hcount A hA M D a r hV hD (fun m h => (hM m h).1)
    (fun m h => (hM m h).2.1) (fun m h => (hM m h).2.2)
  have hX0 := (div_pos hH (rpow_pos_of_pos hlog K)).trans_le hX
  have hrel := hloss ℕ L S pref (fun d => Y/d) X Y hS (fun m _ =>
    card_le_of_leaf_factorizations _ m (rpow_nonneg hH.le _) (rpow_nonneg hH.le _) (by
      intro d h
      obtain ⟨hL, rfl⟩ := Finset.mem_filter.mp h
      exact hprod d hL)) hY hX (fun d h _ => div_le_div_of_nonneg_left hY hX0 (hd d h)) hmass
  refine (retained_mass_ge L S pref _ hrel).trans_eq ?_
  refine Finset.sum_congr (Finset.filter_congr fun d hd => ?_) (fun _ _ => rfl)
  simp only [S, mem_dirtyPrefixes, M, Finset.mem_image_of_mem pref hd, true_and]

end
end Erdos970.Dirty14
