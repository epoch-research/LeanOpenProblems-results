import Submission.Proof.BVVaughan30
import Submission.Proof.BVChars30

/-!
# End of the finite high-conductor Vaughan bound

`DyadBound` is an input on the actual product-cutoff blocks, for a fixed family
of row-dependent prefix endpoints. The Vaughan cutoff is `4 * Q^4`, where `Q`
is the **upper** conductor. In particular, the Type I estimates below need no
bilinear hypothesis. All rows are primitive; restricting to `1 < level r` is
essential only for Type I.

* `dyadBound_of_energy` accepts the full square-root version of the box bound.
* `sum_psi_le` gives the unweighted `O(Y logWeight(Y)^7)` bound for `Q^13 ≤ Y`;
  `sum_psi_le_dilated` keeps the literal Type I error `Y` for `(2*Q)^12 ≤ Y`.
* `sum_psi_div_level_dyadic_le` and `sum_psi_div_level_logTail_le` normalize by
  the actual conductor. `sum_psiMax_dyadic_le` groups finite maxima by modulus.
-/

namespace BVMeanWrapper30

open Finset BVChars30 BVVaughan30
open scoped BigOperators

noncomputable section

/-- The upper conductor, not the lower end of a conductor shell, sets the cutoff. -/
abbrev cutoff (Q : ℕ) : ℕ := 4 * Q ^ 4

/-- A common positive logarithmic weight for every prefix up to `Y`. -/
abbrev logWeight (Y : ℕ) : ℝ := 1 + Real.log ((Y : ℝ) + 2)

/-- The conductor of this primitive-character row. -/
abbrev level {Q : ℕ} (r : Row Q) : ℕ := r.1.val + 1

/-- All primitive rows except level one. -/
def nonprincipalRows (Q : ℕ) : Finset (Row Q) := univ.filter fun r ↦ 1 < level r

/-- Simplified finite bilinear hypothesis. Only occupied dyads meeting the
lower product condition are tested. No common endpoint across rows is required. -/
def DyadBound (K Q Y : ℕ) (t : Row Q → ℕ) : Prop :=
  ∀ i j : ℕ, (dyad (cutoff Q) Y i).Nonempty → (dyad (cutoff Q) Y j).Nonempty →
    2 ^ i * 2 ^ j ≤ Y →
    (∑ r : Row Q, ‖typeIIBlock r.2.val (cutoff Q) (t r) Y i j‖) ≤
      (K : ℝ) * logWeight Y ^ 5 * (2 : ℝ) ^ i * (2 : ℝ) ^ j

theorem one_le_logWeight (Y : ℕ) : 1 ≤ logWeight Y := by
  apply le_add_of_nonneg_right
  exact Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) Y])

private theorem log_nat_le {n Y : ℕ} (hn : n ≤ Y) :
    Real.log n ≤ Real.log ((Y : ℝ) + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simpa only [Nat.cast_zero, Real.log_zero] using (le_add_iff_nonneg_right 1).mp
      (one_le_logWeight Y)
  · apply Real.log_le_log (Nat.cast_pos.mpr h)
    have : (n : ℝ) ≤ Y := by exact_mod_cast hn
    linarith

/-- Real upper bound for the *number* of dyad indices on one axis. -/
theorem log2_count_le (Y : ℕ) : ((Y.log2 + 1 : ℕ) : ℝ) ≤ 2 * logWeight Y := by
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (Real.log2_le_logb Y)
  have h' := (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) Y.log2)).trans h
  push_cast
  unfold logWeight
  linarith only [h', log_nat_le (le_refl Y)]

/-- The unsimplified input, with the large-squares and coefficient energies
kept separate. `dyadBound_of_energy` performs the reduction to `DyadBound`. -/
def EnergyDyadBound (C Q Y : ℕ) (t : Row Q → ℕ) : Prop :=
  ∀ i j : ℕ, (dyad (cutoff Q) Y i).Nonempty → (dyad (cutoff Q) Y j).Nonempty →
    2 ^ i * 2 ^ j ≤ Y →
    (∑ r : Row Q, ‖typeIIBlock r.2.val (cutoff Q) (t r) Y i j‖) ≤
      (C : ℝ) * logWeight Y * Real.sqrt ((2 : ℝ) ^ i + (Q : ℝ) ^ 4) *
        Real.sqrt ((2 : ℝ) ^ j + (Q : ℝ) ^ 4) *
        Real.sqrt (∑ m ∈ dyad (cutoff Q) Y i, ‖a (cutoff Q) m‖ ^ 2) *
        Real.sqrt (∑ n ∈ dyad (cutoff Q) Y j, ‖b (cutoff Q) n‖ ^ 2)

/-- A nonempty clipped dyad starts at scale at least `Q^4`, even when it
straddles the Vaughan cutoff. -/
theorem conductor_le_scale {Q Y i : ℕ} (hi : (dyad (cutoff Q) Y i).Nonempty) :
    Q ^ 4 ≤ 2 ^ i := by
  obtain ⟨m, hm⟩ := hi
  rw [dyad_eq_Ioc] at hm
  obtain ⟨hl, hr⟩ := mem_Ioc.mp hm
  have hlo : cutoff Q < m := (le_max_left ..).trans_lt hl
  have hhi : m ≤ 2 ^ (i+1) - 1 := hr.trans (min_le_right ..)
  unfold cutoff at hlo
  rw [pow_succ] at hhi
  omega

private theorem a_energy_le (U Y i : ℕ) :
    (∑ m ∈ dyad U Y i, ‖a U m‖ ^ 2) ≤ (2 * (2 : ℝ) ^ i) * logWeight Y ^ 3 := by
  let M := min (2 ^ (i+1)) Y
  have hsub : dyad U Y i ⊆ Ioc 0 M := by
    intro m hm
    rw [dyad_eq_Ioc] at hm
    obtain ⟨hl, hr⟩ := mem_Ioc.mp hm
    apply mem_Ioc.mpr
    dsimp [M]; omega
  have hM : (M : ℝ) ≤ ((2 ^ (i+1) : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
  have hlog : 1 + Real.log M ≤ logWeight Y := add_le_add_right (log_nat_le (min_le_right _ _)) _
  have hpos : 0 ≤ 1 + Real.log M := by linarith only [Real.log_natCast_nonneg M]
  refine (sum_norm_a_sq_le U M _ hsub).trans ?_
  calc
    _ ≤ ((2 ^ (i+1) : ℕ) : ℝ) * logWeight Y ^ 3 := by gcongr
    _ = _ := by push_cast; ring

private theorem sqrt_pair_le {M X E W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    (hX : 0 ≤ X) (hXM : X ≤ 2 * M) (hE : E ≤ 2 * M * W ^ 2) :
    Real.sqrt X * Real.sqrt E ≤ 2 * M * W := by
  rw [← Real.sqrt_mul hX, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    X * E ≤ X * (2 * M * W ^ 2) := mul_le_mul_of_nonneg_left hE hX
    _ ≤ (2 * M) * (2 * M * W ^ 2) := mul_le_mul_of_nonneg_right hXM (by positivity)
    _ = _ := by ring

/-- The energy form on the true product-cutoff boxes suffices as-is. No new
analytic input, nor any enlargement of `U`, is needed to remove the radicals. -/
theorem dyadBound_of_energy {C Q Y : ℕ} {t : Row Q → ℕ} (hb : EnergyDyadBound C Q Y t) :
    DyadBound (4 * C) Q Y t := by
  intro i j hi hj hij
  let M : ℝ := (2 : ℝ) ^ i
  let N : ℝ := (2 : ℝ) ^ j
  let L := logWeight Y
  let Ea := ∑ m ∈ dyad (cutoff Q) Y i, ‖a (cutoff Q) m‖ ^ 2
  let Eb := ∑ n ∈ dyad (cutoff Q) Y j, ‖b (cutoff Q) n‖ ^ 2
  have hM : 0 ≤ M := by positivity
  have hN : 0 ≤ N := by positivity
  have hL : 1 ≤ L := one_le_logWeight Y
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hi' : (Q : ℝ) ^ 4 ≤ M := by dsimp only [M]; exact_mod_cast conductor_le_scale hi
  have hj' : (Q : ℝ) ^ 4 ≤ N := by dsimp only [N]; exact_mod_cast conductor_le_scale hj
  have ha : Real.sqrt (M + (Q : ℝ) ^ 4) * Real.sqrt Ea ≤ 2 * M * L ^ 2 := by
    apply sqrt_pair_le hM (sq_nonneg _) (by positivity) (by linarith only [hi'])
    refine (a_energy_le (cutoff Q) Y i).trans ?_
    change 2 * M * L ^ 3 ≤ 2 * M * (L ^ 2) ^ 2
    rw [← pow_mul]
    gcongr; norm_num
  have hb' : Real.sqrt (N + (Q : ℝ) ^ 4) * Real.sqrt Eb ≤ 2 * N * L := by
    apply sqrt_pair_le hN hL0 (by positivity) (by linarith only [hj'])
    have he : Eb ≤ N * (Real.log Y) ^ 2 := by
      dsimp only [Eb, N]; exact_mod_cast dyad_b_energy_le (cutoff Q) Y j
    have hlog : Real.log Y ≤ L := by
      dsimp [L, logWeight]; linarith only [log_nat_le (le_refl Y)]
    have := Real.log_natCast_nonneg Y
    refine he.trans (mul_le_mul (by linarith only [hN]) (pow_le_pow_left₀ this hlog 2)
      (sq_nonneg _) (by positivity))
  calc
    _ ≤ _ := hb i j hi hj hij
    _ = (C : ℝ) * L * (Real.sqrt (M + (Q : ℝ) ^ 4) * Real.sqrt Ea) *
          (Real.sqrt (N + (Q : ℝ) ^ 4) * Real.sqrt Eb) := by dsimp only [L, M, N, Ea, Eb]; ring
    _ ≤ (C : ℝ) * L * (2 * M * L ^ 2) * (2 * N * L) := by gcongr
    _ = (4 * C : ℕ) * L ^ 4 * M * N := by push_cast; ring
    _ ≤ (4 * C : ℕ) * L ^ 5 * M * N := by gcongr; norm_num

private theorem block_sum_le {K Q Y : ℕ} {t : Row Q → ℕ} (ht : ∀ r, t r ≤ Y)
    (hb : DyadBound K Q Y t) (i j : ℕ) :
    (∑ r : Row Q, ‖typeIIBlock r.2.val (cutoff Q) (t r) Y i j‖) ≤
      (K : ℝ) * logWeight Y ^ 5 * Y := by
  have hL : 0 ≤ logWeight Y := zero_le_one.trans (one_le_logWeight Y)
  have h0 : 0 ≤ (K : ℝ) * logWeight Y ^ 5 * Y := by positivity
  by_cases hi : (dyad (cutoff Q) Y i).Nonempty
  · by_cases hj : (dyad (cutoff Q) Y j).Nonempty
    · by_cases hp : 2 ^ i * 2 ^ j ≤ Y
      · refine (hb i j hi hj hp).trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hp
      · have hz (r : Row Q) : typeIIBlock r.2.val (cutoff Q) (t r) Y i j = 0 :=
          typeIIBlock_eq_zero _ _ _ _ _ _ ((ht r).trans_lt (lt_of_not_ge hp))
        simpa only [hz, norm_zero, sum_const_zero] using h0
    · simpa [typeIIBlock, not_nonempty_iff_eq_empty.mp hj] using h0
  · simpa [typeIIBlock, not_nonempty_iff_eq_empty.mp hi] using h0

/-- Sum the Type II terms over all rows. There are at most `(2 * logWeight Y)^2`
blocks; empty blocks and blocks entirely above all prefixes cost zero. -/
theorem sum_typeII_le {K Q Y : ℕ} {t : Row Q → ℕ} (ht : ∀ r, t r ≤ Y)
    (hb : DyadBound K Q Y t) :
    (∑ r : Row Q, ‖typeII r.2.val (cutoff Q) (t r) Y‖) ≤
      4 * (K : ℝ) * logWeight Y ^ 7 * Y := by
  let I := range (Y.log2 + 1)
  let B (r : Row Q) (i j : ℕ) := typeIIBlock r.2.val (cutoff Q) (t r) Y i j
  have hL : 0 ≤ logWeight Y := zero_le_one.trans (one_le_logWeight Y)
  calc
    _ ≤ ∑ r : Row Q, ∑ i ∈ I, ∑ j ∈ I, ‖B r i j‖ := by
      refine sum_le_sum fun r _ ↦ ?_
      rw [typeII_eq_sum_dyadic]
      exact (norm_sum_le ..).trans (sum_le_sum fun _ _ ↦ norm_sum_le ..)
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ r : Row Q, ‖B r i j‖ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ _i ∈ I, ∑ _j ∈ I, (K : ℝ) * logWeight Y ^ 5 * Y :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ block_sum_le ht hb i j
    _ = ((Y.log2 + 1 : ℕ) : ℝ) ^ 2 * ((K : ℝ) * logWeight Y ^ 5 * Y) := by
      simp [I, pow_two, mul_assoc]
    _ ≤ (2 * logWeight Y) ^ 2 * ((K : ℝ) * logWeight Y ^ 5 * Y) := by
      gcongr
      exact log2_count_le Y
    _ = _ := by ring

/-- Uniform Type I total: the `Q²` rows times a per-row `28 Q⁹ log Y`.
Only primitive rows of conductor greater than one enter the sum. -/
theorem sum_typeI_le {Q Y : ℕ} (hQ : 1 ≤ Q) {t : Row Q → ℕ} (ht : ∀ r, t r ≤ Y) :
    (∑ r ∈ nonprincipalRows Q, ‖psi r.2.val (t r) - typeII r.2.val (cutoff Q) (t r) Y‖) ≤
      28 * (Q : ℝ) ^ 11 * Real.log Y := by
  have hQr : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hlog := Real.log_natCast_nonneg Y
  have hcard : ((nonprincipalRows Q).card : ℝ) ≤ (Q : ℝ) ^ 2 := by
    exact_mod_cast ((nonprincipalRows Q).card_le_univ.trans (card_row_le Q))
  calc
    _ ≤ ∑ _r ∈ nonprincipalRows Q, 28 * (Q : ℝ) ^ 9 * Real.log Y := by
      refine sum_le_sum fun r hr ↦ ?_
      have hq : 1 < level r := (mem_filter.mp hr).2
      have hle : (level r : ℝ) ≤ Q := by exact_mod_cast r.1.isLt
      refine (norm_twistSum_sub_typeII_le r.2.val (cutoff Q) (ht r)
        (fun s _ ↦ primitive_interval_Ioc 0 s hq r.2.val r.2.property)).trans ?_
      apply mul_le_mul_of_nonneg_right _ hlog
      calc
        _ ≤ (cutoff Q : ℝ) + 2 * (cutoff Q : ℝ) * Q + (cutoff Q : ℝ) ^ 2 * Q := by gcongr
        _ = 4 * (Q : ℝ) ^ 4 + 8 * (Q : ℝ) ^ 5 + 16 * (Q : ℝ) ^ 9 := by
          simp only [cutoff, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]; ring
        _ ≤ 4 * (Q : ℝ) ^ 9 + 8 * (Q : ℝ) ^ 9 + 16 * (Q : ℝ) ^ 9 := by gcongr <;> norm_num
        _ = _ := by ring
    _ = ((nonprincipalRows Q).card : ℝ) * (28 * (Q : ℝ) ^ 9 * Real.log Y) := by simp
    _ ≤ (Q : ℝ) ^ 2 * (28 * (Q : ℝ) ^ 9 * Real.log Y) := by gcongr
    _ = _ := by ring

private theorem pow_eleven_mul_log_le {X Y : ℕ} (hXY : X ^ 12 ≤ Y) :
    (X : ℝ) ^ 11 * Real.log Y ≤ 12 * Y := by
  let z : ℝ := (Y : ℝ) ^ (12 : ℝ)⁻¹
  have hz : 0 ≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hz12 : z ^ 12 = Y := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide : 12 ≠ 0)
  have hx : (X : ℝ) ≤ z := by
    apply le_of_pow_le_pow_left₀ (by decide : (12 : ℕ) ≠ 0) hz
    rw [hz12]; exact_mod_cast hXY
  have hlog : Real.log Y ≤ 12 * z := calc
    _ ≤ z / (12 : ℝ)⁻¹ := Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num)
    _ = _ := by rw [div_inv_eq_mul, mul_comm]
  calc
    _ ≤ z ^ 11 * (12 * z) := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hx _)
      hlog (Real.log_natCast_nonneg _) (pow_nonneg hz _)
    _ = 12 * z ^ 12 := by ring
    _ = _ := by rw [hz12]

/-- With a factor of two in the size condition the *whole* Type I total is at
most `Y`, without even a logarithm on the right. -/
theorem sum_typeI_le_Y {Q Y : ℕ} (hQ : 1 ≤ Q) (hsize : (2 * Q) ^ 12 ≤ Y)
    {t : Row Q → ℕ} (ht : ∀ r, t r ≤ Y) :
    (∑ r ∈ nonprincipalRows Q, ‖psi r.2.val (t r) - typeII r.2.val (cutoff Q) (t r) Y‖) ≤
      (Y : ℝ) := by
  refine (sum_typeI_le hQ ht).trans ?_
  have h := pow_eleven_mul_log_le hsize
  norm_num [Nat.cast_mul, mul_pow] at h
  linarith only [h, Nat.cast_nonneg (α := ℝ) Y]

private theorem sum_psi_split (Q Y : ℕ) (t : Row Q → ℕ) :
    (∑ r ∈ nonprincipalRows Q, ‖psi r.2.val (t r)‖) ≤
      (∑ r ∈ nonprincipalRows Q, ‖psi r.2.val (t r) - typeII r.2.val (cutoff Q) (t r) Y‖) +
        ∑ r : Row Q, ‖typeII r.2.val (cutoff Q) (t r) Y‖ := by
  calc
    _ ≤ ∑ r ∈ nonprincipalRows Q, (‖psi r.2.val (t r) - typeII r.2.val (cutoff Q) (t r) Y‖ +
          ‖typeII r.2.val (cutoff Q) (t r) Y‖) := sum_le_sum fun _ _ ↦ norm_le_norm_sub_add ..
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add_right
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ norm_nonneg _)

/-- Unweighted primitive-character mean value. For `K = 1000` the constant is
`4028` and the exponent of the single logarithmic weight is seven. -/
theorem sum_psi_le {K Q Y : ℕ} (hQ : 2 ≤ Q) (hsize : Q ^ 13 ≤ Y) {t : Row Q → ℕ}
    (ht : ∀ r, t r ≤ Y) (hb : DyadBound K Q Y t) :
    (∑ r ∈ nonprincipalRows Q, ‖psi r.2.val (t r)‖) ≤
      (4 * (K : ℝ) + 28) * logWeight Y ^ 7 * Y := by
  have hQ1 : 1 ≤ Q := by omega
  have hpow : (Q : ℝ) ^ 11 ≤ Y := by
    exact_mod_cast (pow_le_pow_right₀ hQ1 (by decide : 11 ≤ 13)).trans hsize
  have hlog : Real.log Y ≤ logWeight Y ^ 7 := by
    refine le_trans ?_ (le_self_pow₀ (one_le_logWeight Y) (by decide : (7 : ℕ) ≠ 0))
    unfold logWeight
    linarith only [log_nat_le (le_refl Y)]
  have := Real.log_natCast_nonneg Y
  calc
    _ ≤ _ := sum_psi_split Q Y t
    _ ≤ 28 * (Q : ℝ) ^ 11 * Real.log Y + 4 * (K : ℝ) * logWeight Y ^ 7 * Y :=
      add_le_add (sum_typeI_le hQ1 ht) (sum_typeII_le ht hb)
    _ ≤ 28 * (Y : ℝ) * logWeight Y ^ 7 + 4 * (K : ℝ) * logWeight Y ^ 7 * Y := by gcongr
    _ = _ := by ring

/-- Alternative endpoint in the dilated range: the Type I error costs only `Y`. -/
theorem sum_psi_le_dilated {K Q Y : ℕ} (hQ : 1 ≤ Q) (hsize : (2 * Q) ^ 12 ≤ Y)
    {t : Row Q → ℕ} (ht : ∀ r, t r ≤ Y) (hb : DyadBound K Q Y t) :
    (∑ r ∈ nonprincipalRows Q, ‖psi r.2.val (t r)‖) ≤
      (Y : ℝ) + 4 * (K : ℝ) * logWeight Y ^ 7 * Y :=
  (sum_psi_split Q Y t).trans (add_le_add (sum_typeI_le_Y hQ hsize ht) (sum_typeII_le ht hb))

/-- Finite normalization bridge. Discarding rows below `H` and dividing the
remaining nonnegative contributions by their *own* conductors gains `1/H`. -/
theorem sum_div_level_le {Q : ℕ} (F : Row Q → ℝ) (hF : ∀ r, 0 ≤ F r) {H : ℝ} (hH : 1 ≤ H) :
    (∑ r ∈ univ.filter (fun r : Row Q ↦ H < (level r : ℝ)), F r / (level r : ℝ)) ≤
      (∑ r ∈ nonprincipalRows Q, F r) / H := by
  let S := univ.filter (fun r : Row Q ↦ H < (level r : ℝ))
  have hH0 := zero_lt_one.trans_le hH
  have hsub : S ⊆ nonprincipalRows Q := by
    intro r hr
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact_mod_cast hH.trans_lt (mem_filter.mp hr).2
  calc
    _ ≤ ∑ r ∈ S, F r / H := sum_le_sum fun r hr ↦
      div_le_div_of_nonneg_left (hF r) hH0 (mem_filter.mp hr).2.le
    _ = (∑ r ∈ S, F r) / H := (sum_div ..).symm
    _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hF r) hH0.le

/-- All primitive characters of conductors `H < q ≤ Q`, with weight `1/q`.
The lower threshold may be real, e.g. a power of `logWeight Y`. -/
theorem sum_psi_div_level_le {K Q Y : ℕ} (hQ : 2 ≤ Q) (hsize : Q ^ 13 ≤ Y)
    {t : Row Q → ℕ} (ht : ∀ r, t r ≤ Y) (hb : DyadBound K Q Y t) {H : ℝ} (hH : 1 ≤ H) :
    (∑ r ∈ univ.filter (fun r : Row Q ↦ H < (level r : ℝ)),
      ‖psi r.2.val (t r)‖ / (level r : ℝ)) ≤ (4 * (K : ℝ) + 28) * logWeight Y ^ 7 * Y / H :=
  (sum_div_level_le _ (fun _ ↦ norm_nonneg _) hH).trans
    (div_le_div_of_nonneg_right (sum_psi_le hQ hsize ht hb) (zero_le_one.trans hH))

/-- On the dyadic conductor shell `(R,2R]` the gain is `1/R`. The bilinear
hypothesis is at upper conductor `2R` and hence at cutoff `4 * (2R)^4`. -/
theorem sum_psi_div_level_dyadic_le {K R Y : ℕ} (hR : 1 ≤ R) (hsize : (2 * R) ^ 13 ≤ Y)
    {t : Row (2 * R) → ℕ} (ht : ∀ r, t r ≤ Y) (hb : DyadBound K (2 * R) Y t) :
    (∑ r ∈ univ.filter (fun r : Row (2 * R) ↦ R < level r),
      ‖psi r.2.val (t r)‖ / (level r : ℝ)) ≤ (4 * (K : ℝ) + 28) * logWeight Y ^ 7 * Y / R := by
  simpa only [Nat.cast_lt] using sum_psi_div_level_le (by omega) hsize ht hb (Nat.one_le_cast.mpr hR)

/-- Global high-conductor tail: if `logWeight Y ^ (A+7) < q ≤ D`, the `1/q`
normalization saves `A` powers of the log after paying for the Vaughan blocks. -/
theorem sum_psi_div_level_logTail_le {K D Y : ℕ} (hD : 2 ≤ D) (hsize : D ^ 13 ≤ Y)
    {t : Row D → ℕ} (ht : ∀ r, t r ≤ Y) (hb : DyadBound K D Y t) (A : ℕ) :
    (∑ r ∈ univ.filter (fun r : Row D ↦ logWeight Y ^ (A + 7) < (level r : ℝ)),
      ‖psi r.2.val (t r)‖ / (level r : ℝ)) ≤ (4 * (K : ℝ) + 28) * Y / logWeight Y ^ A := by
  refine (sum_psi_div_level_le hD hsize ht hb (one_le_pow₀ (one_le_logWeight Y))).trans_eq ?_
  have hL := (zero_lt_one.trans_le (one_le_logWeight Y)).ne'
  rw [pow_add]
  field_simp

/-- Exact reindexing by conductor, followed by the primitive characters at that
conductor. The interval is open on the left, closed on the right. -/
theorem sum_rows_eq_sum_levels (Q H : ℕ)
    (F : (q : ℕ) → {χ : DirichletCharacter ℂ q // χ.IsPrimitive} → ℝ) :
    (∑ r ∈ univ.filter (fun r : Row Q ↦ H < level r), F (level r) r.2) =
      ∑ q ∈ Ioc H Q, ∑ χ, F q χ := by
  let G (q : ℕ) := ∑ χ, F q χ
  rw [sum_filter, Fintype.sum_sigma]
  calc
    _ = ∑ i : Fin Q, if H < i.val + 1 then G (i.val + 1) else 0 := by
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases h : H < i.val + 1 <;> simp [level, h, G]
    _ = ∑ i ∈ range Q, if H < i + 1 then G (i + 1) else 0 :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if H < i + 1 then G (i + 1) else 0) Q
    _ = ∑ q ∈ Ioc 0 Q, if H < q then G q else 0 := by
      rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]; simp [Nat.add_comm 1]
    _ = _ := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext q
      simp only [mem_filter, mem_Ioc]; omega

/-- Maximum twisted ψ-norm over the *finite* family `0 ≤ s ≤ Y`. -/
def psiMax {q : ℕ} (χ : DirichletCharacter ℂ q) (Y : ℕ) : ℝ :=
  (range (Y + 1)).sup' nonempty_range_add_one fun s ↦ ‖psi χ s‖

/-- Choose a maximizing prefix separately for each primitive-character row. -/
theorem exists_psiMax_endpoints (Q Y : ℕ) :
    ∃ t : Row Q → ℕ, (∀ r, t r ≤ Y) ∧ ∀ r, psiMax r.2.val Y = ‖psi r.2.val (t r)‖ := by
  have he (r : Row Q) : ∃ s ∈ range (Y+1), psiMax r.2.val Y = ‖psi r.2.val s‖ :=
    exists_mem_eq_sup' nonempty_range_add_one _
  choose t hmem hmax using he
  exact ⟨t, fun r ↦ mem_range_succ_iff.mp (hmem r), hmax⟩

/-- Unweighted maximum form when the block estimate is uniform over the choice
of row-dependent endpoints. -/
theorem sum_psiMax_le {K Q Y : ℕ} (hQ : 2 ≤ Q) (hsize : Q ^ 13 ≤ Y)
    (hb : ∀ t : Row Q → ℕ, (∀ r, t r ≤ Y) → DyadBound K Q Y t) :
    (∑ r ∈ nonprincipalRows Q, psiMax r.2.val Y) ≤ (4 * (K : ℝ) + 28) * logWeight Y ^ 7 * Y := by
  obtain ⟨t, ht, hmax⟩ := exists_psiMax_endpoints Q Y
  simpa only [hmax] using sum_psi_le hQ hsize ht (hb t ht)

/-- Normalized maximum form, written as an ordinary sum over conductors and
then primitive characters. There is one factor `1/q`, not `1/φ(q)`. -/
theorem sum_psiMax_dyadic_le {K R Y : ℕ} (hR : 1 ≤ R) (hsize : (2 * R) ^ 13 ≤ Y)
    (hb : ∀ t : Row (2 * R) → ℕ, (∀ r, t r ≤ Y) → DyadBound K (2 * R) Y t) :
    (∑ q ∈ Ioc R (2 * R), (∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, psiMax χ.val Y) /
      (q : ℝ)) ≤ (4 * (K : ℝ) + 28) * logWeight Y ^ 7 * Y / R := by
  obtain ⟨t, ht, hmax⟩ := exists_psiMax_endpoints (2 * R) Y
  calc
    _ = ∑ r ∈ univ.filter (fun r : Row (2 * R) ↦ R < level r), psiMax r.2.val Y / (level r : ℝ) := by
      simp_rw [sum_div]
      exact (sum_rows_eq_sum_levels (2 * R) R (fun q χ ↦ psiMax χ.val Y / (q : ℝ))).symm
    _ ≤ _ := by simpa only [hmax] using sum_psi_div_level_dyadic_le hR hsize ht (hb t ht)

end
end BVMeanWrapper30
