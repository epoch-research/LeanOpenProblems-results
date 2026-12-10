import Mathlib

/-!
# Local four-row overlap estimate

We sample four translated residue tables on a single signed interval. The
first three reductions are jointly injective on a period of length `lcm3`;
the fourth reduction has its *own* uniform marginal. Cauchy–Schwarz between
these two groups is what keeps every gcd involving the fourth period out of
the bound. No coprimality, separation of shifts, or size bound on the entries
is assumed.
-/

noncomputable section

namespace E773.TailOverlap

open Finset
open scoped BigOperators ComplexConjugate

/-- The first three periods, in the order used for the overlap price. -/
abbrev lcm3 (q1 q2 q3 : ℕ) : ℕ := Nat.lcm (Nat.lcm q1 q2) q3

/-- A common period for the four translated rows. -/
abbrev lcm4 (q1 q2 q3 q4 : ℕ) : ℕ := Nat.lcm (lcm3 q1 q2 q3) q4

/-- RMS relative to the uniform probability law on the individual row. -/
def rms {q : ℕ} [NeZero q] (A : ZMod q → ℂ) : ℝ :=
  Real.sqrt ((∑ r, ‖A r‖ ^ 2) / (q : ℝ))

lemma rms_nonneg {q : ℕ} [NeZero q] (A : ZMod q → ℂ) : 0 ≤ rms A := Real.sqrt_nonneg _

lemma rms_sq {q : ℕ} [NeZero q] (A : ZMod q → ℂ) :
    rms A ^ 2 = (∑ t, ‖A t‖ ^ 2) / (q : ℝ) := Real.sq_sqrt (by positivity)

lemma sum_norm_sq_eq {q : ℕ} [NeZero q] (A : ZMod q → ℂ) :
    ∑ r, ‖A r‖ ^ 2 = (q : ℝ) * rms A ^ 2 := by
  rw [rms_sq]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  field_simp

@[simp] lemma rms_conj {q : ℕ} [NeZero q] (A : ZMod q → ℂ) :
    rms (fun x => conj (A x)) = rms A := by simp [rms]

/-- Sum over any integral number of whole periods. -/
lemma sum_range_periods {q : ℕ} {f : ℕ → ℝ} (hf : ∀ i, f (q + i) = f i) (k : ℕ) :
    ∑ i ∈ range (q*k), f i = (k : ℝ) * ∑ i ∈ range q, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (q*k), sum_range_add]
    simp only [hf, ih, Nat.cast_succ]
    ring

lemma sum_range_multiple {q Q : ℕ} (hQ : q ∣ Q) {f : ℕ → ℝ} (hf : ∀ i, f (q+i) = f i) :
    ∑ i ∈ range Q, f i = ((Q / q : ℕ) : ℝ) * ∑ i ∈ range q, f i := by
  simpa only [Nat.mul_div_cancel' hQ] using sum_range_periods hf (Q/q)

private lemma sum_range_shift {q : ℕ} [NeZero q] (s : ZMod q) (F : ZMod q → ℝ) :
    ∑ i ∈ range q, F ((i : ZMod q) + s) = ∑ t, F t := by
  classical
  apply sum_bij (s := range q) (fun i _ => (i : ZMod q) + s) (fun _ _ => mem_univ _) _ _ (fun _ _ => rfl)
  · intro i hi j hj hij
    exact ((ZMod.natCast_eq_natCast_iff i j q).mp (add_right_cancel hij)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  · intro t _
    exact ⟨(t-s).val, mem_range.mpr (ZMod.val_lt _), by simp⟩

/-- The fourth (or any single) marginal on a whole common period is exactly
uniform, for arbitrary shift. -/
lemma marginal_eq {q Q : ℕ} [NeZero q] (hQ : q ∣ Q) (s : ZMod q) (F : ZMod q → ℝ) :
    ∑ i ∈ range Q, F ((i : ZMod q) + s) = ((Q/q : ℕ) : ℝ) * ∑ t, F t := by
  have hp : ∀ i : ℕ, F (((q+i : ℕ) : ZMod q) + s) = F ((i : ZMod q) + s) := by simp
  rw [sum_range_multiple hQ hp, sum_range_shift]

/-- Shifted reductions of a natural representative of a residue. -/
def residues3 {q1 q2 q3 : ℕ} (s1 : ZMod q1) (s2 : ZMod q2) (s3 : ZMod q3) (i : ℕ) :
    ZMod q1 × ZMod q2 × ZMod q3 := ((i : ZMod q1) + s1, (i : ZMod q2) + s2, (i : ZMod q3) + s3)

lemma residues3_injOn {q1 q2 q3 : ℕ} (s1 : ZMod q1) (s2 : ZMod q2) (s3 : ZMod q3) :
    Set.InjOn (residues3 s1 s2 s3) (↑(range (lcm3 q1 q2 q3)) : Set ℕ) := by
  intro i hi j hj hij
  have h1 : (i : ZMod q1) + s1 = (j : ZMod q1) + s1 := congrArg Prod.fst hij
  have h2 : (i : ZMod q2) + s2 = (j : ZMod q2) + s2 := congrArg (fun t => t.2.1) hij
  have h3 : (i : ZMod q3) + s3 = (j : ZMod q3) + s3 := congrArg (fun t => t.2.2) hij
  exact (Nat.mod_lcm (Nat.mod_lcm
    ((ZMod.natCast_eq_natCast_iff ..).mp (add_right_cancel h1))
    ((ZMod.natCast_eq_natCast_iff ..).mp (add_right_cancel h2)))
    ((ZMod.natCast_eq_natCast_iff ..).mp (add_right_cancel h3))).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)

private lemma residues3_period {q1 q2 q3 : ℕ} (s1 : ZMod q1) (s2 : ZMod q2) (s3 : ZMod q3)
    (i : ℕ) : residues3 s1 s2 s3 (lcm3 q1 q2 q3 + i) = residues3 s1 s2 s3 i := by
  have c1 := (ZMod.natCast_eq_zero_iff _ _).mpr
    ((Nat.dvd_lcm_left q1 q2).trans (Nat.dvd_lcm_left _ q3))
  have c2 := (ZMod.natCast_eq_zero_iff _ _).mpr
    ((Nat.dvd_lcm_right q1 q2).trans (Nat.dvd_lcm_left _ q3))
  have c3 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_lcm_right (Nat.lcm q1 q2) q3)
  simp only [residues3, lcm3, Nat.cast_add, c1, c2, c3, zero_add]

/-- Exact joint law: each compatible shifted triple occurs `Q / lcm3` times,
incompatible triples do not occur. The equality holds for arbitrary weights. -/
lemma triple_cycle_eq {q1 q2 q3 Q : ℕ} (hQ : lcm3 q1 q2 q3 ∣ Q)
    (s1 : ZMod q1) (s2 : ZMod q2) (s3 : ZMod q3) (F : ZMod q1 × ZMod q2 × ZMod q3 → ℝ) :
    ∑ i ∈ range Q, F (residues3 s1 s2 s3 i) = ((Q / lcm3 q1 q2 q3 : ℕ) : ℝ) *
      ∑ t ∈ (range (lcm3 q1 q2 q3)).image (residues3 s1 s2 s3), F t := by
  rw [sum_image (residues3_injOn s1 s2 s3)]
  exact sum_range_multiple hQ (fun i => congrArg F (residues3_period s1 s2 s3 i))

/-- Dropping compatibility only increases sums of nonnegative triple weights. -/
lemma triple_cycle_le {q1 q2 q3 Q : ℕ} [NeZero q1] [NeZero q2] [NeZero q3]
    (hQ : lcm3 q1 q2 q3 ∣ Q) (s1 : ZMod q1) (s2 : ZMod q2) (s3 : ZMod q3)
    (F : ZMod q1 × ZMod q2 × ZMod q3 → ℝ) (hF : ∀ t, 0 ≤ F t) :
    ∑ i ∈ range Q, F (residues3 s1 s2 s3 i) ≤ ((Q / lcm3 q1 q2 q3 : ℕ) : ℝ) * ∑ t, F t := by
  rw [triple_cycle_eq hQ]
  exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg hF) (Nat.cast_nonneg _)

/-- Arithmetic normalization of the density of the compatible triples. -/
lemma gcd_mul_lcm3 (q1 q2 q3 : ℕ) :
    (Nat.gcd q1 q2 * Nat.gcd (Nat.lcm q1 q2) q3) * lcm3 q1 q2 q3 = q1*q2*q3 := by
  rw [mul_assoc, lcm3, Nat.gcd_mul_lcm, ← mul_assoc, Nat.gcd_mul_lcm]

/-- Squared first-three marginal. Compared to three independent uniform
rows the only price is the product of the two successive gcds. -/
lemma triple_sq_le {q1 q2 q3 Q : ℕ} [NeZero q1] [NeZero q2] [NeZero q3]
    (hQ : lcm3 q1 q2 q3 ∣ Q)
    (A1 : ZMod q1 → ℂ) (A2 : ZMod q2 → ℂ) (A3 : ZMod q3 → ℂ)
    (s1 : ZMod q1) (s2 : ZMod q2) (s3 : ZMod q3) :
    ∑ i ∈ range Q, (‖A1 (i + s1)‖ * ‖A2 (i + s2)‖ * ‖A3 (i + s3)‖) ^ 2 ≤
      (Q : ℝ) * ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) *
        rms A1 ^ 2 * rms A2 ^ 2 * rms A3 ^ 2 := by
  let F (t : ZMod q1 × ZMod q2 × ZMod q3) := ‖A1 t.1‖^2 * ‖A2 t.2.1‖^2 * ‖A3 t.2.2‖^2
  have hsum : ∑ t, F t = (∑ t, ‖A1 t‖^2) * (∑ t, ‖A2 t‖^2) * ∑ t, ‖A3 t‖^2 := by
    simp only [F, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  have hmul : (Q / lcm3 q1 q2 q3) * (q1*q2*q3) = Q * (Nat.gcd q1 q2 * Nat.gcd (Nat.lcm q1 q2) q3) := by
    rw [← gcd_mul_lcm3, mul_comm _ (lcm3 q1 q2 q3), ← mul_assoc, Nat.div_mul_cancel hQ]
  have hreal : ((Q / lcm3 q1 q2 q3 : ℕ) : ℝ) * ((q1 : ℝ)*q2*q3) =
      (Q : ℝ) * ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) := by exact_mod_cast hmul
  calc
    _ = ∑ i ∈ range Q, F (residues3 s1 s2 s3 i) := by simp only [F, residues3, mul_pow]
    _ ≤ _ := triple_cycle_le hQ s1 s2 s3 F (fun t => by dsimp [F]; positivity)
    _ = _ := by
      rw [hsum, sum_norm_sq_eq A1, sum_norm_sq_eq A2, sum_norm_sq_eq A3]
      linear_combination (rms A1 ^ 2 * rms A2 ^ 2 * rms A3 ^ 2) * hreal

lemma marginal_sq_eq {q Q : ℕ} [NeZero q] (hq : q ∣ Q) (A : ZMod q → ℂ) (s : ZMod q) :
    ∑ i ∈ range Q, ‖A (i + s)‖^2 = (Q : ℝ) * rms A ^ 2 := by
  rw [marginal_eq hq s (fun t => ‖A t‖^2), sum_norm_sq_eq, ← mul_assoc]
  rw [← Nat.cast_mul, Nat.div_mul_cancel hq]

/-- Unnormalized complete-cycle bound, valid for *any* common multiple.
The shifts here are residues, and may in particular be any integer casts. -/
theorem cycle_prod_norm_le {q1 q2 q3 q4 Q : ℕ} [NeZero q1] [NeZero q2] [NeZero q3] [NeZero q4]
    (A1 : ZMod q1 → ℂ) (A2 : ZMod q2 → ℂ) (A3 : ZMod q3 → ℂ) (A4 : ZMod q4 → ℂ)
    (s1 : ZMod q1) (s2 : ZMod q2) (s3 : ZMod q3) (s4 : ZMod q4)
    (h123 : lcm3 q1 q2 q3 ∣ Q) (h4 : q4 ∣ Q) :
    ∑ i ∈ range Q, ‖A1 (i + s1)‖ * ‖A2 (i + s2)‖ * ‖A3 (i + s3)‖ * ‖A4 (i + s4)‖ ≤
      (Q : ℝ) * Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) *
        rms A1 * rms A2 * rms A3 * rms A4 := by
  let u (i : ℕ) := ‖A1 (i + s1)‖ * ‖A2 (i + s2)‖ * ‖A3 (i + s3)‖
  let v (i : ℕ) := ‖A4 (i + s4)‖
  have hu := triple_sq_le h123 A1 A2 A3 s1 s2 s3
  have hv := marginal_sq_eq h4 A4 s4
  change (∑ i ∈ range Q, u i * v i) ≤ _
  apply (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by unfold rms; positivity))
  calc
    _ ≤ (∑ i ∈ range Q, u i ^ 2) * ∑ i ∈ range Q, v i ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul hu hv.le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by
      simp only [mul_pow, Real.sq_sqrt (by positivity :
        0 ≤ (Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3)]
      ring

/-- A nonnegative function whose every translated full block has sum at
most `Q*B` has sum on a signed `Icc` at most `(card + Q)*B`. In particular
nothing depends on the endpoints except the cardinality; `hi < lo` is fine. -/
theorem icc_sum_le_of_blocks {Q : ℕ} (hQ : 0 < Q) (f : ℤ → ℝ) (hf : ∀ z, 0 ≤ f z)
    (B : ℝ) (hB : 0 ≤ B) (hblock : ∀ a : ℤ, ∑ i ∈ range Q, f (a + (i : ℤ)) ≤ (Q : ℝ)*B)
    (lo hi : ℤ) : ∑ z ∈ Icc lo hi, f z ≤ (((Icc lo hi).card : ℝ) + Q)*B := by
  let n := (Icc lo hi).card
  have hfull (k : ℕ) : ∑ z ∈ range (Q*k), f (lo + (z : ℤ)) ≤ ((Q*k : ℕ) : ℝ)*B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, sum_range_add]
      simp only [Nat.cast_add, ← add_assoc, add_mul]
      exact add_le_add ih (hblock _)
  have hlen : n ≤ Q*(n/Q+1) := (Nat.lt_mul_div_succ n hQ).le
  have hbig : Q*(n/Q+1) ≤ n+Q := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (by simpa only [Nat.mul_comm Q] using Nat.div_mul_le_self n Q) Q
  calc
    _ = ∑ i ∈ range n, f (lo + (i : ℤ)) := by
      dsimp [n]; rw [Int.card_Icc, Int.Icc_eq_finset_map, sum_map]; rfl
    _ ≤ ∑ i ∈ range (Q*(n/Q+1)), f (lo + (i : ℤ)) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun z _ _ => hf _)
    _ ≤ _ := hfull _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hbig) hB

section Interval

variable {q1 q2 q3 q4 : ℕ} [NeZero q1] [NeZero q2] [NeZero q3] [NeZero q4]
    (A1 : ZMod q1 → ℂ) (A2 : ZMod q2 → ℂ) (A3 : ZMod q3 → ℂ) (A4 : ZMod q4 → ℂ)
    (r1 r2 r3 r4 lo hi : ℤ)

/-- Signed interval version without a period cap. -/
theorem icc_prod_norm_le_add :
    ∑ z ∈ Icc lo hi, ‖A1 ((z+r1 : ℤ) : ZMod q1)‖ * ‖A2 ((z+r2 : ℤ) : ZMod q2)‖ *
      ‖A3 ((z+r3 : ℤ) : ZMod q3)‖ * ‖A4 ((z+r4 : ℤ) : ZMod q4)‖ ≤
      (((Icc lo hi).card : ℝ) + lcm4 q1 q2 q3 q4) *
        Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) * rms A1 * rms A2 * rms A3 * rms A4 := by
  let B := Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) * rms A1 * rms A2 * rms A3 * rms A4
  let f (z : ℤ) := ‖A1 ((z+r1 : ℤ) : ZMod q1)‖ * ‖A2 ((z+r2 : ℤ) : ZMod q2)‖ *
      ‖A3 ((z+r3 : ℤ) : ZMod q3)‖ * ‖A4 ((z+r4 : ℤ) : ZMod q4)‖
  have hQ : 0 < lcm4 q1 q2 q3 q4 :=
    Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos (NeZero.pos _) (NeZero.pos _)) (NeZero.pos _)) (NeZero.pos _)
  have hb (a : ℤ) : ∑ i ∈ range (lcm4 q1 q2 q3 q4), f (a + (i : ℤ)) ≤ (lcm4 q1 q2 q3 q4 : ℝ)*B := by
    simpa only [f, B, Int.cast_add, Int.cast_natCast, add_assoc, add_comm, add_left_comm, mul_assoc] using
      cycle_prod_norm_le A1 A2 A3 A4 ((a+r1 : ℤ) : ZMod q1) ((a+r2 : ℤ) : ZMod q2)
        ((a+r3 : ℤ) : ZMod q3) ((a+r4 : ℤ) : ZMod q4) (Nat.dvd_lcm_left _ q4) (Nat.dvd_lcm_right _ _)
  simpa only [f, B, mul_assoc] using icc_sum_le_of_blocks hQ f (fun _ => by dsimp [f]; positivity)
    B (by dsimp [B, rms]; positivity) hb lo hi

/-- Local middle-sector estimate. Both the interval cardinality and the
fourfold lcm may be as large as `L`; the absolute constant is `2`. -/
theorem icc_prod_norm_le (L : ℕ) (hlen : (Icc lo hi).card ≤ L) (hQ : lcm4 q1 q2 q3 q4 ≤ L) :
    ∑ z ∈ Icc lo hi, ‖A1 ((z+r1 : ℤ) : ZMod q1)‖ * ‖A2 ((z+r2 : ℤ) : ZMod q2)‖ *
      ‖A3 ((z+r3 : ℤ) : ZMod q3)‖ * ‖A4 ((z+r4 : ℤ) : ZMod q4)‖ ≤
      2*(L : ℝ) * Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) *
        rms A1 * rms A2 * rms A3 * rms A4 := by
  refine (icc_prod_norm_le_add A1 A2 A3 A4 r1 r2 r3 r4 lo hi).trans ?_
  have h : ((Icc lo hi).card : ℝ) + lcm4 q1 q2 q3 q4 ≤ 2 * (L : ℝ) := by
    exact_mod_cast (show (Icc lo hi).card + lcm4 q1 q2 q3 q4 ≤ 2*L by omega)
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤
    Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) * rms A1 * rms A2 * rms A3 * rms A4
    by unfold rms; positivity)
  simpa only [mul_assoc] using h'

/-- In particular endpoints and shifts may depend arbitrarily on the four
positions: a signed span of at most `2*N` suffices. -/
theorem icc_prod_norm_le_twoN_add_one (N : ℕ) (hspan : hi - lo ≤ 2 * (N : ℤ))
    (hQ : lcm4 q1 q2 q3 q4 ≤ 2*N+1) :
    ∑ z ∈ Icc lo hi, ‖A1 ((z+r1 : ℤ) : ZMod q1)‖ * ‖A2 ((z+r2 : ℤ) : ZMod q2)‖ *
      ‖A3 ((z+r3 : ℤ) : ZMod q3)‖ * ‖A4 ((z+r4 : ℤ) : ZMod q4)‖ ≤
      2*((2*N+1 : ℕ) : ℝ) * Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) *
        rms A1 * rms A2 * rms A3 * rms A4 := by
  exact icc_prod_norm_le A1 A2 A3 A4 r1 r2 r3 r4 lo hi (2*N+1) (by rw [Int.card_Icc]; omega) hQ

/-- The local majorant also bounds a modulated complex sum. For any
conjugated slots use `fun x => conj (A x)` and simplify by `rms_conj`.
The modulation can vary arbitrarily on the actual signed interval. -/
theorem icc_norm_sum_le (L : ℕ) (hlen : (Icc lo hi).card ≤ L) (hQ : lcm4 q1 q2 q3 q4 ≤ L)
    (phase : ℤ → ℂ) (hp : ∀ z ∈ Icc lo hi, ‖phase z‖ ≤ 1) :
    ‖∑ z ∈ Icc lo hi, phase z * (A1 ((z+r1 : ℤ) : ZMod q1) * A2 ((z+r2 : ℤ) : ZMod q2) *
      A3 ((z+r3 : ℤ) : ZMod q3) * A4 ((z+r4 : ℤ) : ZMod q4))‖ ≤
      2*(L : ℝ) * Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) *
        rms A1 * rms A2 * rms A3 * rms A4 := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_)
    (icc_prod_norm_le A1 A2 A3 A4 r1 r2 r3 r4 lo hi L hlen hQ))
  intro z hz
  simp only [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hp z hz) (by positivity)).trans_eq (one_mul _)

end Interval

/-- Uniform eventual form for the `2*N+1` cutoff. At each `N`, periods
(subject only to their lcm cap), tables, positions and all four shifts may
vary. In fact the displayed `6*N` estimate already holds for `N ≥ 1`. -/
theorem eventually_icc_prod_norm_le : ∀ᶠ N : ℕ in Filter.atTop,
    ∀ {q1 q2 q3 q4 : ℕ} [NeZero q1] [NeZero q2] [NeZero q3] [NeZero q4]
      (A1 : ZMod q1 → ℂ) (A2 : ZMod q2 → ℂ) (A3 : ZMod q3 → ℂ) (A4 : ZMod q4 → ℂ)
      (r1 r2 r3 r4 lo hi : ℤ), hi-lo ≤ 2*(N : ℤ) → lcm4 q1 q2 q3 q4 ≤ 2*N+1 →
      ∑ z ∈ Icc lo hi, ‖A1 ((z+r1 : ℤ) : ZMod q1)‖ * ‖A2 ((z+r2 : ℤ) : ZMod q2)‖ *
        ‖A3 ((z+r3 : ℤ) : ZMod q3)‖ * ‖A4 ((z+r4 : ℤ) : ZMod q4)‖ ≤
        6*(N : ℝ) * Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) *
          rms A1 * rms A2 * rms A3 * rms A4 := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  intro q1 q2 q3 q4 _ _ _ _ A1 A2 A3 A4 r1 r2 r3 r4 lo hi hspan hQ
  refine (icc_prod_norm_le_twoN_add_one A1 A2 A3 A4 r1 r2 r3 r4 lo hi N hspan hQ).trans ?_
  have h : 2*((2*N+1 : ℕ) : ℝ) ≤ 6*(N : ℝ) := by exact_mod_cast (show 2*(2*N+1) ≤ 6*N by omega)
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤
    Real.sqrt ((Nat.gcd q1 q2 : ℝ) * Nat.gcd (Nat.lcm q1 q2) q3) * rms A1 * rms A2 * rms A3 * rms A4
    by unfold rms; positivity)
  simpa only [mul_assoc] using h'

end E773.TailOverlap
