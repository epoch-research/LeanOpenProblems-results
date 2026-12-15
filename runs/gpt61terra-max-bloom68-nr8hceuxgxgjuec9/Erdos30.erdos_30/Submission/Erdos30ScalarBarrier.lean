import FormalConjecturesUtil

/-!
# An abstract scalar threshold barrier

This is NOT a family of Golomb rulers and does not make any claim about `h`.
It formalizes algebraic properties of one countermodel to certain attempted
reductions from scalar threshold identities to negative deviations.
-/

namespace Erdos30ScalarBarrier

def smallSpans : List ℕ := [0,0,1,3,6,11,17,25,34,44,55]

def span (k : ℕ) : ℕ :=
  if k ≤ 10 then smallSpans.getD k 0 else (k-1)*(k-2)+1

def threshold (k : ℕ) : ℕ := if k = 0 then 0 else span k + 1

lemma span_le_quadratic {k : ℕ} (hk : 2 ≤ k) :
    span k ≤ (k-1)*(k-2)+1 := by
  by_cases hsmall : k ≤ 10
  · interval_cases k <;> norm_num [span, smallSpans]
  · simp [span, hsmall]

/-- The model satisfies the complete strengthened Singer/Chowla scalar anchor
for *every* natural `q`, not only prime powers. -/
theorem chowla_anchor (q : ℕ) : threshold (q+2) ≤ q^2+q+2 := by
  have h := span_le_quadratic (k := q+2) (by omega)
  have h1 : q+2-1 = q+1 := by omega
  have h2 : q+2-2 = q := by omega
  rw [h1, h2] at h
  simp only [threshold, if_neg (show q+2 ≠ 0 by omega)]
  nlinarith

/-- The model also satisfies the entire Singer interpolation family,
for every natural parameter `q`, not merely prime powers. The additive
form avoids ambiguity from truncated natural subtraction. -/
theorem singer_interpolation (q k : ℕ) (hk : 2 ≤ k) (hq : k ≤ q+1) :
    threshold k + q/2 ≤ 1 + q*(k-1) := by
  have hspan := span_le_quadratic hk
  have hth : threshold k ≤ (k-1)*(k-2)+2 := by
    simp only [threshold, if_neg (show k ≠ 0 by omega)]
    omega
  have hqk : k-1 ≤ q := by omega
  have hqpos : 1 ≤ q := by omega
  have hdiv : q/2+1 ≤ q := by omega
  have hmul : (k-1)*(k-2) ≤ q*(k-2) := Nat.mul_le_mul_right _ hqk
  have heq : q*(k-2)+q = q*(k-1) := by
    have hk' : k-1 = (k-2)+1 := by omega
    rw [hk', Nat.mul_add, Nat.mul_one]
  omega

/-- Exact form of the model once the ten initial values are passed. -/
theorem threshold_large {k : ℕ} (hk : 11 ≤ k) :
    threshold k = (k-1)*(k-2)+2 := by
  simp [threshold, span, show k ≠ 0 by omega, show ¬ k ≤ 10 by omega]

/-- For all sufficiently large `q` the strengthened anchor is exact in
the scalar model. -/
theorem chowla_anchor_sharp {q : ℕ} (hq : 9 ≤ q) :
    threshold (q+2) = q^2+q+2 := by
  rw [threshold_large (show 11 ≤ q+2 by omega)]
  have h1 : q+2-1 = q+1 := by omega
  have h2 : q+2-2 = q := by omega
  rw [h1,h2]
  nlinarith

/-- On any hypothetical plateau with height `k≥11`, the signed error is
strictly positive: the last permissible ambient length is below `k²`. -/
theorem plateau_below_square {k N : ℕ} (hk : 11 ≤ k)
    (hN : N < threshold (k+1)) : N < k^2 := by
  have hh : 11 ≤ k+1 := by omega
  rw [threshold_large hh] at hN
  have h1 : k+1-1=k := by omega
  have h2 : k+1-2=k-1 := by omega
  rw [h1,h2] at hN
  have h3 : (k-1)+1=k := by omega
  nlinarith

lemma span_step {k : ℕ} (hk : 1 ≤ k) : span k < span (k+1) := by
  by_cases h : k ≤ 10
  · interval_cases k <;> norm_num [span, smallSpans]
  · have h1 : ¬ k ≤ 10 := h
    have h2 : ¬ k+1 ≤ 10 := by omega
    simp only [span, if_neg h1, if_neg h2]
    have heq1 : k+1-1=k := by omega
    have heq2 : k+1-2=k-1 := by omega
    rw [heq1,heq2]
    have hlt : k-2 < k := by omega
    have hp : 0 < k-1 := by omega
    have hm := Nat.mul_lt_mul_of_pos_left hlt hp
    nlinarith

/-- The synthetic threshold is strictly increasing and starts at zero. -/
theorem threshold_step (k : ℕ) : threshold k < threshold (k+1) := by
  by_cases hk : k = 0
  · subst k
    norm_num [threshold, span, smallSpans]
  · have hk1 : 1 ≤ k := by omega
    have hs := span_step hk1
    simp only [threshold, if_neg hk, if_neg (show k+1 ≠ 0 by omega)]
    omega

private lemma quadratic_shift_superadd {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (a-1)*(a-2)+1 + ((b-1)*(b-2)+1) ≤
    (a+b-1-1)*(a+b-1-2)+1 := by
  have h1 : a+b-1-1 = (a-1)+(b-1) := by omega
  have h2 : a+b-1-2 = (a-2)+(b-1) := by omega
  have h3 : a-1=(a-2)+1 := by omega
  have h4 : b-1=(b-2)+1 := by omega
  rw [h1,h2,h3,h4]
  nlinarith [Nat.zero_le ((a-2)*(b-2))]

private lemma small_shift :
    ∀ a ∈ Finset.range 11, ∀ b ∈ Finset.range 11,
      1 ≤ a → 1 ≤ b → a+b-1 ≤ 10 → span a + span b ≤ span (a+b-1) := by
  decide

/-- The model satisfies the shifted superadditivity obeyed by true
ruler spans, even though no rulers realizing this model are asserted. -/
theorem shifted_superadd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    span a + span b ≤ span (a+b-1) := by
  by_cases ha1 : a=1
  · subst a
    have heq : 1+b-1=b := by omega
    rw [heq]
    simp [span, smallSpans]
  by_cases hb1 : b=1
  · subst b
    have heq : a+1-1=a := by omega
    rw [heq]
    simp [span, smallSpans]
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  by_cases hr : a+b-1 ≤ 10
  · apply small_shift a (Finset.mem_range.mpr (by omega)) b
      (Finset.mem_range.mpr (by omega)) ha hb hr
  · have htarget : span (a+b-1) = (a+b-1-1)*(a+b-1-2)+1 := by
      simp [span, hr]
    rw [htarget]
    exact (Nat.add_le_add (span_le_quadratic ha2) (span_le_quadratic hb2)).trans
      (quadratic_shift_superadd ha2 hb2)

/-- The synthetic thresholds satisfy the same shifted superadditivity as
ordinary optimal-ruler thresholds. -/
theorem threshold_shift_superadd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    threshold a + threshold b ≤ threshold (a+b-1) + 1 := by
  have hs := shifted_superadd ha hb
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a+b-1 ≠ 0 := by omega
  simp only [threshold, if_neg ha0, if_neg hb0, if_neg hab0]
  omega

lemma index_le_threshold (k : ℕ) : k ≤ threshold k := by
  induction k with
  | zero => simp [threshold]
  | succ k ih =>
      have h := threshold_step k
      omega

/-- The genuine inverse of the synthetic threshold sequence. -/
def inverse (N : ℕ) : ℕ := Nat.findGreatest (fun k => threshold k ≤ N) N

lemma threshold_inverse (N : ℕ) : threshold (inverse N) ≤ N := by
  unfold inverse
  exact Nat.findGreatest_spec
    (P := fun k : ℕ => threshold k ≤ N) (m := 0) (n := N)
    (by omega) (by simp [threshold])

/-- The inverse relation is exact; no ruler realizability is being asserted. -/
theorem threshold_inverse_iff (k N : ℕ) :
    threshold k ≤ N ↔ k ≤ inverse N := by
  constructor
  · intro hk
    unfold inverse
    exact Nat.le_findGreatest ((index_le_threshold k).trans hk) hk
  · intro hk
    have hmono : Monotone threshold := (strictMono_nat_of_lt_succ threshold_step).monotone
    exact (hmono hk).trans (threshold_inverse N)

/-- The model's inverse is monotone, just like the genuine optimum. -/
theorem inverse_mono : Monotone inverse := by
  intro M N hMN
  apply (threshold_inverse_iff _ _).mp
  exact (threshold_inverse M).trans hMN

lemma lt_next_threshold (N : ℕ) : N < threshold (inverse N+1) := by
  by_contra hn
  have hh : threshold (inverse N+1) ≤ N := by omega
  have hinv := (threshold_inverse_iff _ _).mp hh
  omega

/-- The synthetic inverse rises by at most one at each integer step. -/
theorem inverse_step (N : ℕ) : inverse (N+1) ≤ inverse N+1 := by
  have hnext := lt_next_threshold N
  have hstep := threshold_step (inverse N+1)
  have heq : inverse N+1+1 = inverse N+2 := by omega
  rw [heq] at hstep
  by_contra hn
  have hh : inverse N+2 ≤ inverse (N+1) := by omega
  have hreach := (threshold_inverse_iff _ _).mpr hh
  omega

/-- Shifted superadditivity of thresholds implies subadditivity of the
synthetic inverse, mirroring the exact property of the true optimum. -/
theorem inverse_subadd (M N : ℕ) : inverse (M+N) ≤ inverse M + inverse N := by
  let a := inverse M + 1
  let b := inverse N + 1
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hA : M < threshold a := lt_next_threshold M
  have hB : N < threshold b := lt_next_threshold N
  have hsuper := threshold_shift_superadd ha hb
  have hnot : ¬ a+b-1 ≤ inverse (M+N) := by
    intro h
    have hle := (threshold_inverse_iff _ _).mpr h
    omega
  dsimp [a,b] at hnot
  omega

/-- The model really has no negative error once its height reaches 11. -/
theorem inverse_above_sqrt {N : ℕ} (hbig : 11 ≤ inverse N) :
    Real.sqrt (N : ℝ) < (inverse N : ℝ) := by
  have hsquare := plateau_below_square hbig (lt_next_threshold N)
  apply (Real.sqrt_lt' (by exact_mod_cast (show 0 < inverse N by omega))).mpr
  exact_mod_cast hsquare

/-- In the same range its positive error is bounded by 2. -/
theorem inverse_le_sqrt_add_two {N : ℕ} (hbig : 11 ≤ inverse N) :
    (inverse N : ℝ) ≤ Real.sqrt (N : ℝ) + 2 := by
  let k := inverse N
  have hk : 11 ≤ k := hbig
  have hthresh : threshold k ≤ N := threshold_inverse N
  have hsq : (k-2)^2 ≤ N := by
    have hbase : (k-2)^2 ≤ threshold k := by
      rw [threshold_large hk]
      have hsub : k-1 = (k-2)+1 := by omega
      rw [hsub]
      nlinarith
    exact hbase.trans hthresh
  have hsqR : (((k-2 : ℕ) : ℝ)^2) ≤ (N : ℝ) := by exact_mod_cast hsq
  have hr := Real.le_sqrt_of_sq_le hsqR
  rw [Nat.cast_sub (show 2 ≤ k by omega)] at hr
  dsimp [k] at hr
  linarith

/-- Consequently the synthetic inverse has a uniformly bounded, strictly
positive signed error throughout a tail. This is not a statement about `h`. -/
theorem inverse_eventual_error {N : ℕ} (hN : threshold 11 ≤ N) :
    0 < (inverse N : ℝ) - Real.sqrt (N : ℝ) ∧
    (inverse N : ℝ) - Real.sqrt (N : ℝ) ≤ 2 := by
  have hbig : 11 ≤ inverse N := (threshold_inverse_iff _ _).mp hN
  constructor
  · linarith [inverse_above_sqrt hbig]
  · linarith [inverse_le_sqrt_add_two hbig]

#print axioms inverse_eventual_error
#print axioms singer_interpolation
#print axioms inverse_step
#print axioms chowla_anchor_sharp
#print axioms inverse_subadd
#print axioms inverse_above_sqrt
#print axioms threshold_inverse_iff
#print axioms shifted_superadd
#print axioms threshold_step
#print axioms chowla_anchor
#print axioms plateau_below_square
end Erdos30ScalarBarrier
