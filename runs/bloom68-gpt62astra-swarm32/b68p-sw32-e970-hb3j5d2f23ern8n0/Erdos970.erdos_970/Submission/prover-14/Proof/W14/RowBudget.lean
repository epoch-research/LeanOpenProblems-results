import Submission.Proof.W14.Center
import Submission.Proof.Work8.RowsBudget
import Submission.Proof.Work13.Cofactor
import Submission.Proof.Work27.JumpEstimate

/-!
# A signed budget on the actual passed slab (f139 §6)

The physical count is reindexed, not approximated. Rounding changes the sieve level,
not the endpoint or the survivor count. We charge both changes in the main term to
unscaled `W` before applying the finite row selection. For the ordinary signed path sum,
f27 supplies the jump estimate at the same explicit onset as the scale rounding:

```
obtain ⟨T, hT, hbad, hgood⟩ := rowBudget_ordinary A hX hB hε hsum hfloor hmass
```

`hgood d hd` contains the count at the integer level, the rounded band, and the
compactness of that root; `hbad` uses the original weight on the whole slab.
-/

namespace Pass31.Macro14
noncomputable section
open Finset Real Sec8.RowsBudget
open Sec8.Room (L)

/-- The real residual energy of the global path product. -/
def rowEll (X d : ℕ) : ℝ := (X : ℝ) / d

/-- The last factor in descent order. The sentinel `1` is never used on the slab. -/
def rowPrime (d : ℕ) : ℕ := d.primeFactorsList.reverse.getLastD 1

/-- Both levels use exactly the same strict prime endpoint and minus phase. -/
def globalTarget (X d : ℕ) : State := ⟨rowEll X d, rowPrime d, false⟩
def localTarget (A : ℤ) (X d : ℕ) : State := ⟨Cof13.len A X d, rowPrime d, false⟩

/-- The one-based decoder count, using the true cofactor length and labels. -/
def localCount (A : ℤ) (X d : ℕ) : ℕ :=
  ((Icc 1 (Cof13.len A X d)).filter fun j =>
    ∀ p ∈ Nat.primesBelow (rowPrime d), (j : ZMod p) ≠ Cof13.word A d p).card

def rowErr (m : State → ℝ) (A : ℤ) (X d : ℕ) : ℝ :=
  (localCount A X d : ℝ) - rowEll X d * m (globalTarget X d)

/-- A uniform tolerance: neither the slab exponent nor the ambient size is an argument. -/
def rowBudgetA (K₁ K₂ K₃ ε K : ℝ) : ℝ :=
  4 * (markovA K₁ K₂ K₃ ε + (1 + 2 * |K|))

theorem rowBudgetA_pos {K₁ K₂ K₃ ε K : ℝ} (hε : 0 < ε) : 0 < rowBudgetA K₁ K₂ K₃ ε K := by
  have h : 0 < markovA K₁ K₂ K₃ ε := markovA_pos hε
  unfold rowBudgetA; positivity

structure RowGeometry (A : ℤ) (X : ℕ) (B : ℝ) (d : ℕ) : Prop where
  length : L X ^ B / 2 ≤ (Cof13.len A X d : ℝ) ∧ (Cof13.len A X d : ℝ) ≤ 2 * L X ^ (1.1 * B)
  prime : (rowPrime d).Prime
  band : (Cof13.len A X d : ℝ) ^ (0.43 : ℝ) ≤ (rowPrime d : ℝ) ∧
    (rowPrime d : ℝ) ≤ √(Cof13.len A X d : ℝ)
  good : (localTarget A X d).Good
  compact : 2 ≤ (localTarget A X d).param ∧ (localTarget A X d).param ≤ 3

structure FittedRow (m : State → ℝ) (A : ℤ) (X : ℕ) (B C : ℝ) (d : ℕ) : Prop
    extends RowGeometry A X B d where
  count_le : (localCount A X d : ℝ) ≤ (Cof13.len A X d : ℝ) * m (localTarget A X d) +
    C * (Cof13.len A X d : ℝ) * log (L X) / log (Cof13.len A X d : ℝ)^2

private theorem root_not_target (X : ℕ) (t : ℝ) : ¬ Target t (root X) := by
  intro h
  have hl : 0 < log (X : ℝ) := h.ell_pos
  have hx := (log_pos_iff (Nat.cast_nonneg X)).mp hl
  have hu : log (⌈√(X : ℝ)⌉₊ : ℝ) < 0.46 * log (X : ℝ) := h.window_hi
  have hceil := log_le_log (sqrt_pos.2 (zero_lt_one.trans hx)) (Nat.le_ceil (√(X : ℝ)))
  rw [log_sqrt (Nat.cast_nonneg _)] at hceil
  linarith only [hceil, hu, hl]

theorem one_lt_of_mem_slab {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) : 1 < d := by
  obtain ⟨h0,hps⟩ := D_spec.mp hd
  by_contra! h
  have he : d = 1 := by omega
  subst d
  apply root_not_target X (B * log (L X))
  simpa using (mem_targetPaths.mp hps).2

lemma rowPrime_eq_minFac {d : ℕ} (hd : 1 < d) : rowPrime d = d.minFac := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n + 2 := ⟨d-2, by omega⟩
  simp [rowPrime, Nat.primeFactorsList_add_two]

theorem rowPrime_prime {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) : (rowPrime d).Prime := by
  have h := one_lt_of_mem_slab hd
  rw [rowPrime_eq_minFac h]; exact Nat.minFac_prime h.ne'

/-- Primes below the last factor are coprime to the row modulus. -/
theorem coprime_of_mem_rowPrimes {X d p : ℕ} {B : ℝ} (hd : d ∈ slab X B)
    (hp : p ∈ Nat.primesBelow (rowPrime d)) : p.Coprime d := by
  obtain ⟨hpq,hp'⟩ := Nat.mem_primesBelow.mp hp
  rw [rowPrime_eq_minFac (one_lt_of_mem_slab hd)] at hpq
  exact hp'.coprime_iff_not_dvd.mpr (fun h => hpq.not_ge (Nat.minFac_le_of_dvd hp'.two_le h))

/-- Reindexing all strict-prime exclusions preserves the survivor count exactly. -/
theorem localCount_eq_row {A : ℤ} {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) :
    localCount A X d = ((Cof13.row A X d).filter (fun n : ℕ =>
      ∀ p ∈ Nat.primesBelow (rowPrime d), ¬ (p : ℤ) ∣ A + n)).card :=
  (Cof13.survivor_compress (Nat.zero_lt_of_lt (one_lt_of_mem_slab hd)) _
    (fun _ hp => coprime_of_mem_rowPrimes hd hp)).symm

/-- In particular `globalTarget` is not a reconstructed state with a floor-rounded energy. -/
theorem globalTarget_eq_endState {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) :
    globalTarget X d = endState (root X) d.primeFactorsList.reverse := by
  obtain ⟨h0,hps⟩ := D_spec.mp hd
  have hn := (Nat.primeFactorsList_ne_nil d).mpr (one_lt_of_mem_slab hd)
  have he : (endState (root X) d.primeFactorsList.reverse).E = rowEll X d := by
    rw [endState_E, List.prod_reverse, Nat.prod_primeFactorsList h0]; rfl
  have hw : (endState (root X) d.primeFactorsList.reverse).w = rowPrime d := by
    rw [endState_w]; unfold rowPrime
    simp only [List.getLastD_eq_getLast?, List.getLast?_reverse, List.head?_eq_some_head hn]
    rfl
  have hs := (mem_targetPaths.mp hps).2.phase
  unfold globalTarget; rw [← he, ← hw, ← hs]

/-- A signed budget proved on physical sites and the original passed end states can be
fed to `rowBudget_ordinary` without any length or count approximation. -/
theorem rowErr_eq_physical (m : State → ℝ) {A : ℤ} {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) :
    rowErr m A X d =
      let s := endState (root X) d.primeFactorsList.reverse
      (((Cof13.row A X d).filter (fun n : ℕ =>
        ∀ p ∈ Nat.primesBelow s.w, ¬ (p : ℤ) ∣ A + n)).card : ℝ) - s.E * m s := by
  dsimp only; rw [← globalTarget_eq_endState hd, rowErr, localCount_eq_row hd]; rfl

theorem globalTarget_target {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) :
    Target (B * log (L X)) (globalTarget X d) := by
  rw [globalTarget_eq_endState hd]; exact (mem_targetPaths.mp (D_spec.mp hd).2).2

theorem one_lt_rowEll {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) : 1 < rowEll X d :=
  (log_pos_iff (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).1 (globalTarget_target hd).ell_pos

/-- Slab membership, not a separately supplied numerical band. -/
theorem slab_passedScale (A : ℤ) {X d : ℕ} {B : ℝ} (hL : 0 < L X) (hd : d ∈ slab X B) :
    PassedScale (L X) B (rowEll X d) (Cof13.len A X d) := by
  have h := globalTarget_target hd
  have he := zero_lt_one.trans (one_lt_rowEll hd)
  have hl : B * log (L X) ≤ log (rowEll X d) := h.le_ell
  have hu : log (rowEll X d) ≤ 1.1 * (B * log (L X)) := h.ell_le
  refine ⟨?_,?_,(Cof13.len_error (Nat.zero_lt_of_lt (one_lt_of_mem_slab hd))).le⟩
  · rw [rpow_def_of_pos hL, mul_comm, ← le_log_iff_exp_le he]; exact hl
  · rw [rpow_def_of_pos hL, ← log_le_iff_le_exp he]; linarith only [hu]

theorem slab_prime_window {X d : ℕ} {B : ℝ} (hd : d ∈ slab X B) :
    rowEll X d ^ (0.44 : ℝ) < (rowPrime d : ℝ) ∧
      (rowPrime d : ℝ) < rowEll X d ^ (0.46 : ℝ) := by
  have h := globalTarget_target hd
  have he := zero_lt_one.trans (one_lt_rowEll hd)
  have hw : 0 < (rowPrime d : ℝ) := h.w_pos
  rw [rpow_def_of_pos he, rpow_def_of_pos he, ← lt_log_iff_exp_lt hw, ← log_lt_iff_lt_exp hw]
  rw [mul_comm (log (rowEll X d)) (0.44 : ℝ), mul_comm (log (rowEll X d)) (0.46 : ℝ)]
  exact ⟨h.window_lo, h.window_hi⟩

/-- The local decoder root is `Good` and has shape in the fixed compact interval `[2,3]`. -/
theorem rowGeometry_of_mem (A : ℤ) {X d : ℕ} {B : ℝ} (hX : exp 100 ≤ L X) (hB : 1 ≤ B)
    (hd : d ∈ slab X B) : RowGeometry A X B d := by
  have hon := (passed_onset hX hB).1
  have hr := (slab_passedScale A ((exp_pos _).trans_le hX) hd).rounded hon
  obtain ⟨hlo,hhi⟩ := slab_prime_window hd
  obtain ⟨hl,hu⟩ := hr.lower_band hlo.le hhi.le
  let M : ℝ := Cof13.len A X d
  have hM : 1 ≤ M := by linarith only [hon, hr.length.1, add_one_le_exp 100]
  have hMp := zero_lt_one.trans_le hM
  have hq := rowPrime_prime hd
  have hsq : (rowPrime d : ℝ) ≤ √M := by
    rw [sqrt_eq_rpow]; exact hu.trans (rpow_le_rpow_of_exponent_le hM (by norm_num))
  have hg : (localTarget A X d).Good := ⟨hq.two_le,hsq.trans (sqrt_le_self_iff.mpr (Or.inr hM))⟩
  refine ⟨hr.length, hq, ⟨hl,hsq⟩, hg, ?_⟩
  have lq : 0 < log (rowPrime d : ℝ) := Good.log_w_pos hg
  change 2 ≤ log M / log (rowPrime d : ℝ) ∧ log M / log (rowPrime d : ℝ) ≤ 3
  rw [le_div_iff₀ lq, div_le_iff₀ lq]
  have lo := log_le_log (rpow_pos_of_pos hMp _) hl
  have hi := log_le_log (Nat.cast_pos.mpr hq.pos) hsq
  rw [log_rpow hMp] at lo
  rw [log_sqrt hMp.le] at hi
  constructor <;> linarith only [lo,hi,lq]

/-- Separate the cost of changing the multiplier from that of evaluating the main at a
new level. The entire cost is measured at the original level, with no factor of `B`. -/
theorem scaledMain_move (m : State → ℝ) (A : ℤ) {X d : ℕ} {B K : ℝ}
    (hX : exp 100 ≤ L X) (hB : 1 ≤ B) (hd : d ∈ slab X B)
    (hjump : |m (localTarget A X d) - m (globalTarget X d)| ≤ K / log (rowEll X d)^2)
    (hmain : |m (globalTarget X d)| ≤ 1 + log (rowEll X d)) :
    |(Cof13.len A X d : ℝ) * m (localTarget A X d) - rowEll X d * m (globalTarget X d)| ≤
      (1 + 2 * |K|) * W (root X) d := by
  let M : ℝ := Cof13.len A X d
  let e := rowEll X d
  let u := m (localTarget A X d)
  let v := m (globalTarget X d)
  have hs := slab_passedScale A ((exp_pos _).trans_le hX) hd
  have hon := (passed_onset hX hB).1
  have hr := hs.rounded hon
  have hround : |M * v - e * v| ≤ logWeight e := by
    simpa only [one_mul] using hr.multiplier (K := 1) (by norm_num) (by simpa only [one_mul] using hmain)
  have h2 : 2 ≤ e := by linarith only [add_one_le_exp 100, hon, hs.lo]
  have hM : M ≤ 2 * e := (round_lengths h2 hs.close).2
  have hdiff : |u - v| ≤ |K| / log e ^ 2 :=
    hjump.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  change |M*u - e*v| ≤ (1 + 2 * |K|) * logWeight e
  calc |M*u - e*v| = |M*(u-v) + (M*v-e*v)| := by ring_nf
       _ ≤ |M*(u-v)| + |M*v-e*v| := abs_add_le ..
       _ ≤ (2*e) * (|K| / log e ^ 2) + logWeight e := by
         rw [abs_mul,abs_of_nonneg (show 0 ≤ M from Nat.cast_nonneg _)]
         exact add_le_add (mul_le_mul hM hdiff (abs_nonneg _) (by linarith only [h2])) hround
       _ = _ := by unfold logWeight; ring

/-- Componentwise interface, for a caller who already controls the loss in the *scaled*
main. The rejected mass is still measured by the original `W`, as required by `Fits`. -/
theorem rowBudget_of_scaled_le (m : State → ℝ) (A : ℤ) {X : ℕ} {B K₁ K₂ K₃ ε C : ℝ}
    (hX : exp 100 ≤ L X) (hB : 1 ≤ B) (hε : 0 < ε)
    (hsum : ∑ d ∈ slab X B, rowErr m A X d ≤ K₁ * (X : ℝ) * log (L X) / L X^2)
    (hfloor : ∀ d ∈ slab X B, -K₂ * W (root X) d ≤ rowErr m A X d)
    (hmass : ∑ d ∈ slab X B, W (root X) d ≤ K₃ * (X : ℝ) / L X^2)
    (hmove : ∀ d ∈ slab X B, rowEll X d * m (globalTarget X d) -
        (Cof13.len A X d : ℝ) * m (localTarget A X d) ≤ C * W (root X) d) :
    ∃ T ⊆ slab X B, (∑ d ∈ slab X B \ T, W (root X) d) ≤ ε * ((X : ℝ) / L X^2) ∧
      ∀ d ∈ T, FittedRow m A X B (4 * (markovA K₁ K₂ K₃ ε + |C|)) d := by
  have hL := (exp_pos _).trans_le hX
  have hx : 1 < (X : ℝ) := (log_pos_iff (Nat.cast_nonneg _)).mp hL
  obtain ⟨hon,hH⟩ := passed_onset hX hB
  have hR : 0 < (X : ℝ) / L X ^ 2 := div_pos (zero_lt_one.trans hx) (sq_pos_of_pos hL)
  let target := fun d => (localCount A X d : ℝ) - (Cof13.len A X d : ℝ) * m (localTarget A X d)
  obtain ⟨T,hT,hbad,hgood⟩ := passed_rows_of_le (slab X B) (rowEll X)
    (fun d => (Cof13.len A X d : ℝ)) (rowErr m A X) target hon hH hR hε
    (fun _ hd => slab_passedScale A hL hd)
    (K₁ := K₁) (hsum.trans_eq (by ring)) hfloor (hmass.trans_eq (by ring))
    (C := C) (fun d hd => by
      change (localCount A X d : ℝ) - _ ≤ ((localCount A X d : ℝ) - _) + C * W (root X) d
      linarith only [hmove d hd])
  refine ⟨T,hT,hbad,fun d hd => ⟨rowGeometry_of_mem A hX hB (hT hd), ?_⟩⟩
  have hg := hgood d hd
  rw [transferA_quarter] at hg
  apply sub_le_iff_le_add'.mp
  exact hg.trans_eq (by unfold logWeight; ring)

/-- The finite f139 §6 selection. This consumes only a signed upper budget, an unscaled
row floor, a total weight bound, and the two normalized pointwise main estimates. -/
theorem rowBudget_of_le (m : State → ℝ) (A : ℤ) {X : ℕ} {B K₁ K₂ K₃ ε K : ℝ}
    (hX : exp 100 ≤ L X) (hB : 1 ≤ B) (hε : 0 < ε)
    (hsum : ∑ d ∈ slab X B, rowErr m A X d ≤ K₁ * (X : ℝ) * log (L X) / L X^2)
    (hfloor : ∀ d ∈ slab X B, -K₂ * W (root X) d ≤ rowErr m A X d)
    (hmass : ∑ d ∈ slab X B, W (root X) d ≤ K₃ * (X : ℝ) / L X^2)
    (hjump : ∀ d ∈ slab X B, |m (localTarget A X d) - m (globalTarget X d)| ≤ K / log (rowEll X d)^2)
    (hmain : ∀ d ∈ slab X B, |m (globalTarget X d)| ≤ 1 + log (rowEll X d)) :
    ∃ T ⊆ slab X B, (∑ d ∈ slab X B \ T, W (root X) d) ≤ ε * ((X : ℝ) / L X^2) ∧
      ∀ d ∈ T, FittedRow m A X B (rowBudgetA K₁ K₂ K₃ ε K) d := by
  have h := rowBudget_of_scaled_le m A hX hB hε hsum hfloor hmass (C := 1 + 2 * |K|) (fun d hd => by
    linarith only [(abs_le.mp (scaledMain_move m A hX hB hd (hjump d hd) (hmain d hd))).1])
  simpa only [rowBudgetA, abs_of_nonneg (show (0 : ℝ) ≤ 1 + 2 * |K| by positivity)] using h

/-- This is definitionally `Pass31.ordinaryMain` (f366) and `Budget18.main`, not a
scalar approximation. Spelling out the sum keeps their analytic dependencies optional. -/
abbrev pathOrdinaryMain (s : State) : ℝ := ∑ ps ∈ s.paths, (-1 : ℝ)^ps.length / ps.prod

open LevelTransport

/-- f27's quantitative jump estimate fits the **same** explicit onset as f8's band
rounding. For `u = log e ≥ 100`, use `u^12 ≤ (12! * 3^12) * e^(1/3)` and
`24 * (12! * 3^12) ≤ 100^8` to absorb the four logarithms. -/
private theorem jumpMass_le_inv_log_sq {e : ℝ} (he : exp 100 ≤ e) (q : ℕ) :
    jumpMass (⌊e⌋₊ + 1) q false ≤ 1 / (log e)^2 := by
  have he₁ : exp 1 ≤ e := (exp_le_exp.mpr (by norm_num)).trans he
  have he' := (exp_pos _).trans_le he
  have hu : 100 ≤ log e := (le_log_iff_exp_le he').2 he
  have hu' : 0 < log e := by linarith only [hu]
  let c : ℝ := (Nat.factorial 12 : ℝ) / (1/3 : ℝ)^12
  have hc : 0 < c := by norm_num [c, Nat.factorial]
  have hlog := log_pow_le_rpow 12 ((one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans he₁)
    (by norm_num : (0 : ℝ) < 1/3)
  have hnum : 24 * c ≤ (log e)^8 := calc
    24 * c ≤ (100 : ℝ)^8 := by norm_num [c, Nat.factorial]
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hu 8
  have hpow : 24 * (log e)^4 ≤ e^(1/3 : ℝ) := by
    apply le_of_mul_le_mul_left (a := c) _ hc
    calc c * (24 * (log e)^4) = (24*c) * (log e)^4 := by ring
         _ ≤ (log e)^8 * (log e)^4 := mul_le_mul_of_nonneg_right hnum (by positivity)
         _ = (log e)^12 := by ring
         _ ≤ _ := hlog
  have hC : 12 / log 2 ≤ 24 := (div_le_iff₀ (log_pos (by norm_num))).2 <| by
    linarith only [Real.log_two_gt_d9]
  apply (jumpMass_floor_add_one_le he₁ q false).trans
  apply (div_le_div_iff₀ (rpow_pos_of_pos he' _) (sq_pos_of_pos hu')).2
  calc 12 / log 2 * log e ^ 2 * log e ^ 2 = 12 / log 2 * log e ^ 4 := by ring
       _ ≤ 24 * log e ^ 4 := mul_le_mul_of_nonneg_right hC (by positivity)
       _ ≤ 1 * e ^ (1/3 : ℝ) := by simpa only [one_mul] using hpow

/-- The normalized pointwise hypotheses for the literal signed main, with `K=1`.
No floor-invariance of `targetPaths`, or monotonicity of a signed sum, is used. -/
theorem slab_ordinary_estimates (A : ℤ) {X d : ℕ} {B : ℝ} (hX : exp 100 ≤ L X)
    (hB : 1 ≤ B) (hd : d ∈ slab X B) :
    |pathOrdinaryMain (localTarget A X d) - pathOrdinaryMain (globalTarget X d)| ≤ 1 / log (rowEll X d)^2 ∧
    |pathOrdinaryMain (globalTarget X d)| ≤ 1 + log (rowEll X d) := by
  have he := one_lt_rowEll hd
  have he' := (passed_onset hX hB).1.trans (slab_passedScale A ((exp_pos _).trans_le hX) hd).lo
  simp only [pathOrdinaryMain, ← normalizedMain_moebius_eq_paths]
  constructor
  · exact (abs_main_sub_le_of_row_close (zero_le_one.trans he.le)
      (Cof13.len_error (A := A) (Nat.zero_lt_of_lt (one_lt_of_mem_slab hd))) abs_moebiusCoeff_le).trans
      (jumpMass_le_inv_log_sq he' (rowPrime d))
  · exact abs_normalizedMain_le (s := globalTarget X d) he.le abs_moebiusCoeff_le

/-- One call for the actual ordinary main: only the three budget hypotheses remain.
The `1` in the tolerance is universal (in particular it was not chosen after `B`). -/
theorem rowBudget_ordinary (A : ℤ) {X : ℕ} {B K₁ K₂ K₃ ε : ℝ}
    (hX : exp 100 ≤ L X) (hB : 1 ≤ B) (hε : 0 < ε)
    (hsum : ∑ d ∈ slab X B, rowErr pathOrdinaryMain A X d ≤ K₁ * (X : ℝ) * log (L X) / L X^2)
    (hfloor : ∀ d ∈ slab X B, -K₂ * W (root X) d ≤ rowErr pathOrdinaryMain A X d)
    (hmass : ∑ d ∈ slab X B, W (root X) d ≤ K₃ * (X : ℝ) / L X^2) :
    ∃ T ⊆ slab X B, (∑ d ∈ slab X B \ T, W (root X) d) ≤ ε * ((X : ℝ) / L X^2) ∧
      ∀ d ∈ T, FittedRow pathOrdinaryMain A X B (rowBudgetA K₁ K₂ K₃ ε 1) d :=
  rowBudget_of_le _ A hX hB hε hsum hfloor hmass
    (fun _ hd => (slab_ordinary_estimates A hX hB hd).1)
    (fun _ hd => (slab_ordinary_estimates A hX hB hd).2)

end
end Pass31.Macro14
