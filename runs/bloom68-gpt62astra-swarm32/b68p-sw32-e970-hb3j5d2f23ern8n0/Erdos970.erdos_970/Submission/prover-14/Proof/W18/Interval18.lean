import Submission.Proof.W31.Paths

/-!
# Interval counts for the passed-prime tree

The sample space is the integer interval `(A, A + X]`, even when it crosses zero.
Divisibility and sifting both test the sampled integer itself, not its absolute
value or the quotient by the current modulus.
-/

namespace Budget18

open Finset

/-- The multiples of `d` in the left-open, right-closed interval. -/
noncomputable def multiples (A : ℤ) (X d : ℕ) : Finset ℤ :=
  (Ioc A (A + X)).filter fun i => (d : ℤ) ∣ i

/-- Multiples of `d` which avoid all primes strictly below `w`. -/
noncomputable def sifted (A : ℤ) (X d w : ℕ) : Finset ℤ :=
  (multiples A X d).filter fun i => ∀ p < w, Nat.Prime p → ¬ (p : ℤ) ∣ i

/-- Unsifted interval count, as a real number. -/
noncomputable def test (A : ℤ) (X d : ℕ) : ℝ := (multiples A X d).card

/-- Sifted interval count, as a real number. -/
noncomputable def sift (A : ℤ) (X d w : ℕ) : ℝ := (sifted A X d w).card

@[simp] theorem mem_multiples {A i : ℤ} {X d : ℕ} :
    i ∈ multiples A X d ↔ (A < i ∧ i ≤ A + X) ∧ (d : ℤ) ∣ i := by
  simp [multiples]

@[simp] theorem mem_sifted {A i : ℤ} {X d w : ℕ} :
    i ∈ sifted A X d w ↔ i ∈ multiples A X d ∧ ∀ p < w, Nat.Prime p → ¬ (p : ℤ) ∣ i := by
  simp only [sifted, mem_filter]

theorem test_nonneg (A : ℤ) (X d : ℕ) : 0 ≤ test A X d := Nat.cast_nonneg _

theorem sift_nonneg (A : ℤ) (X d w : ℕ) : 0 ≤ sift A X d w := Nat.cast_nonneg _

@[simp] theorem sift_zero (A : ℤ) (X d : ℕ) : sift A X d 0 = test A X d := by
  simp [sift, sifted, test]

private theorem sifted_succ (A : ℤ) (X d w : ℕ) :
    sifted A X d (w + 1) = (sifted A X d w).filter (fun i => w.Prime → ¬ (w : ℤ) ∣ i) := by
  ext i
  simp only [mem_filter, mem_sifted, Nat.forall_lt_succ_right, and_assoc]

private theorem sifted_mul (A : ℤ) (X w : ℕ) {d p : ℕ} (hc : d.Coprime p) :
    sifted A X (d * p) w = (sifted A X d w).filter (fun i => (p : ℤ) ∣ i) := by
  have dvd_iff (i : ℤ) : ((d * p : ℕ) : ℤ) ∣ i ↔ (d : ℤ) ∣ i ∧ (p : ℤ) ∣ i := by
    rw [Nat.cast_mul]
    exact ⟨fun hi => ⟨(dvd_mul_right ..).trans hi, (dvd_mul_left ..).trans hi⟩,
      fun ⟨hd, hp⟩ => hc.isCoprime.mul_dvd hd hp⟩
  ext i
  simp only [mem_filter, mem_sifted, mem_multiples, dvd_iff]
  tauto

/-- Raising the cutoff by one removes exactly the multiples first hit by `w`,
if `w` is prime. -/
private theorem sift_step (A : ℤ) (X d w : ℕ) (hc : w.Prime → d.Coprime w) :
    sift A X d w = sift A X d (w + 1) + (if w.Prime then sift A X (d * w) w else 0) := by
  by_cases hp : w.Prime
  · rw [if_pos hp]
    simp only [sift, sifted_succ, hp, true_implies, sifted_mul A X w (hc hp)]
    exact_mod_cast (by simpa only [add_comm] using
      (card_filter_add_card_filter_not (s := sifted A X d w) (fun i => (w : ℤ) ∣ i)).symm)
  · simp [hp, sift, sifted_succ]

/-- Decomposition by the least prime below `w` dividing the sample, with a
separate term for the samples avoiding all such primes. -/
theorem test_split (A : ℤ) (X d w : ℕ) (hc : ∀ p < w, Nat.Prime p → d.Coprime p) :
    test A X d = sift A X d w + ∑ p ∈ ((range w).filter Nat.Prime), sift A X (d * p) p := by
  simp only [sum_filter]
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, ih (fun p hp => hc p (Nat.lt_succ_of_lt hp)),
      sift_step A X d w (hc w (Nat.lt_succ_self w))]
    abel

/-- Exact count by integer Euclidean division, valid for negative endpoints too. -/
theorem test_eq_ediv_sub (A : ℤ) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    test A X d = (((A + X) / (d : ℤ) - A / (d : ℤ) : ℤ) : ℝ) := by
  have hd' : 0 < (d : ℤ) := Int.natCast_pos.mpr hd
  have h := Int.Ioc_filter_dvd_card A (A + X) hd'
  simp only [Int.cast_natCast, Rat.floor_intCast_div_natCast] at h
  rw [max_eq_left (sub_nonneg.mpr (Int.ediv_le_ediv hd' (by omega)))] at h
  simpa only [test, multiples, Int.cast_natCast] using congrArg ((↑) : ℤ → ℝ) h

/-- The same count as a difference of two real floors. -/
theorem test_eq_floor_sub (A : ℤ) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    test A X d = (⌊((A : ℝ) + X) / d⌋ : ℝ) - ⌊(A : ℝ) / d⌋ := by
  rw [test_eq_ediv_sub A X hd]
  simp [Int.floor_div_natCast]

/-- The count's error is the difference of two fractional parts. -/
theorem abs_test_sub_lt_one (A : ℤ) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    |test A X d - (X : ℝ) / d| < 1 := by
  let a : ℝ := (A : ℝ) / d
  let b : ℝ := ((A : ℝ) + X) / d
  have hx : (X : ℝ) / d = b - a := by dsimp [a, b]; rw [add_div]; abel
  rw [test_eq_floor_sub A X hd, hx]
  change |(⌊b⌋ : ℝ) - ⌊a⌋ - (b - a)| < 1
  exact abs_lt.mpr ⟨by linarith only [Int.floor_le a, Int.lt_floor_add_one b],
    by linarith only [Int.floor_le b, Int.lt_floor_add_one a]⟩

theorem abs_test_sub_le_one (A : ℤ) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    |test A X d - (X : ℝ) / d| ≤ 1 := (abs_test_sub_lt_one A X hd).le

open Pass31

theorem path_prod_pos {s : State} {ps : List ℕ} (h : Passes s ps) : 0 < ps.prod := h.prod_pos

/-- Every passed prime is at least the final cutoff, hence the product is
coprime even to *composite* positive integers strictly below that cutoff. -/
theorem path_prod_coprime_of_pos {s : State} {ps : List ℕ} (h : Passes s ps)
    {n : ℕ} (hn : 0 < n) (hlt : n < (endState s ps).w) : ps.prod.Coprime n := by
  induction ps generalizing s with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨hq, hps⟩ := passes_cons.mp h
    have hltq : n < q := hlt.trans_le hps.endState_w_le
    exact Nat.coprime_mul_iff_left.mpr
      ⟨(mem_kids.mp hq).2.1.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hltq),
       ih hps hlt⟩

theorem path_prod_coprime {s : State} {ps : List ℕ} (h : Passes s ps)
    (p : ℕ) (hp : p < (endState s ps).w) (hpr : p.Prime) : ps.prod.Coprime p :=
  path_prod_coprime_of_pos h hpr.pos hp

/-- Propagate an arbitrary positive starting modulus avoiding the root primes. -/
theorem path_modulus {s : State} {ps : List ℕ} (h : Passes s ps) {d : ℕ}
    (hd : 0 < d) (hc : ∀ p < s.w, Nat.Prime p → d.Coprime p) :
    0 < d * ps.prod ∧ ∀ p < (endState s ps).w, Nat.Prime p → (d * ps.prod).Coprime p :=
  ⟨Nat.mul_pos hd h.prod_pos, fun p hp hpr => Nat.coprime_mul_iff_left.mpr
    ⟨hc p (hp.trans_le h.endState_w_le) hpr, path_prod_coprime h p hp hpr⟩⟩

/-- The interval split at a passed prefix needs no extra coprimality hypothesis. -/
theorem test_split_path (A : ℤ) (X : ℕ) {s : State} {ps : List ℕ} (h : Passes s ps) :
    test A X ps.prod = sift A X ps.prod (endState s ps).w +
      ∑ p ∈ ((range (endState s ps).w).filter Nat.Prime), sift A X (ps.prod * p) p :=
  test_split A X ps.prod _ (path_prod_coprime h)

end Budget18
