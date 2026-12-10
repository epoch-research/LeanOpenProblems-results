import Submission.VW.Interface

/-!
# Common digit slope on the fibers of a repeated chart

An equal-bin comparison bounds the error in the *actual* quotient difference.
Comparing two such differences at once eliminates the real velocity, leaving
an integer of absolute value less than one.
-/

namespace VW

/-- Signed difference of the two natural quotients underlying a digit. -/
def quotDiff (p M i n m : ℕ) : ℤ :=
  ((M*n / p^i : ℕ) : ℤ) - ((M*m / p^i : ℕ) : ℤ)

/-- Equal uniform bins put the two representatives strictly less than one bin
width apart, including when a representative is on the left boundary. -/
theorem abs_fract_sub_lt_of_bin_eq {R : ℕ} (hR : 0 < R) {x y : ℝ}
    (he : bin R x = bin R y) : |Int.fract x - Int.fract y| < 1 / (R : ℝ) := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have lo (z : ℝ) : (bin R z : ℝ) ≤ R * Int.fract z :=
    Nat.floor_le (mul_nonneg hR'.le (Int.fract_nonneg z))
  have hi (z : ℝ) : (R : ℝ) * Int.fract z < (bin R z : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have loY := lo y
  have hiY := hi y
  rw [← he] at loY hiY
  have w : |(R : ℝ) * (Int.fract x - Int.fract y)| < 1 := by
    rw [mul_sub, abs_lt]
    constructor <;> linarith [lo x, hi x]
  rwa [abs_mul, abs_of_pos hR', mul_comm, ← lt_div_iff₀ hR'] at w

private lemma floor_phase (p M n i : ℕ) : ⌊phase p M n i⌋ = ((M*n / p^i : ℕ) : ℤ) := by
  rw [phase, ← Nat.cast_pow, Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

/-- The integer approximating a return displacement is the difference of the
actual quotients, before reduction modulo `p`. The two times are unordered. -/
theorem bin_return_quotDiff {R p M i a d t u : ℕ} (hR : 0 < R)
    (he : bin R (phase p M (a+t*d) i) = bin R (phase p M (a+u*d) i)) :
    |((t : ℝ) - u) * phase p M d i - (quotDiff p M i (a+t*d) (a+u*d) : ℝ)| <
      1 / (R : ℝ) := by
  have step : ((t : ℝ) - u) * phase p M d i =
      phase p M (a+t*d) i - phase p M (a+u*d) i := by
    simp only [phase, Nat.cast_add, Nat.cast_mul, div_eq_mul_inv]
    ring
  calc
    _ = |Int.fract (phase p M (a+t*d) i) - Int.fract (phase p M (a+u*d) i)| := by
      rw [step]
      simp only [Int.fract, floor_phase, quotDiff, Int.cast_sub, Int.cast_natCast]
      congr 1; ring
    _ < _ := abs_fract_sub_lt_of_bin_eq hR he

/-- Two accurate quotient differences give exactly proportional integer rows:
the cross-product error is bounded by `2*k/R`. -/
private lemma cross_eq_of_approx {s u b c : ℤ} {k R : ℕ} {x : ℝ}
    (hR : 2*k < R) (hs : |(s : ℝ)| ≤ k) (hu : |(u : ℝ)| ≤ k)
    (hb : |(s : ℝ)*x - b| < 1/(R : ℝ)) (hc : |(u : ℝ)*x - c| < 1/(R : ℝ)) :
    s*c = u*b := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have bound : |(s : ℝ)*c - u*b| < 1 := calc
    _ = |(u : ℝ)*((s : ℝ)*x - b) - s*((u : ℝ)*x - c)| := by congr 1; ring
    _ ≤ |(u : ℝ)*((s : ℝ)*x - b)| + |(s : ℝ)*((u : ℝ)*x - c)| := abs_sub _ _
    _ ≤ (k : ℝ)*(1/R) + k*(1/R) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hu hb.le (abs_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul hs hc.le (abs_nonneg _) (Nat.cast_nonneg _))
    _ = 2*(k : ℝ)/R := by ring
    _ < 1 := (div_lt_one hR').mpr (by exact_mod_cast hR)
  have boundZ : |s*c - u*b| < 1 := by exact_mod_cast bound
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp boundZ)

/-- At exponent zero both phases are integers. At exponent `i+1` we read
entry `i` of the chart (and need no entry beyond the end of the chart). -/
private lemma digit_bin_eq_of_chart_eq {h p M R n m : ℕ}
    (he : chart h p M R n = chart h p M R m) (i : Fin h) :
    bin R (phase p M n i.val) = bin R (phase p M m i.val) := by
  rcases i with ⟨_ | i, hi⟩
  · simp only [phase, bin, pow_zero, div_one, Int.fract_natCast]
  · exact congrFun he ⟨i, by omega⟩

/-- The two pairs need not belong to the same fiber. -/
private lemma digit_cross {p M h k R a d : ℕ} (hR : 2*k < R) {r s t u : Fin k}
    (hrs : packet (chart h p M R) k a d r = packet (chart h p M R) k a d s)
    (htu : packet (chart h p M R) k a d t = packet (chart h p M R) k a d u) (i : Fin h) :
    let X := packet (digit h p M) k a d
    ((r.val : ZMod p) - s.val) * (X t i - X u i) =
      ((t.val : ZMod p) - u.val) * (X r i - X s i) := by
  let S (t u : Fin k) : ℤ := (t.val : ℤ) - u.val
  let B (t u : Fin k) := quotDiff p M i.val (a+t.val*d) (a+u.val*d)
  have size (t u : Fin k) : |(S t u : ℝ)| ≤ k := by
    have h : |S t u| ≤ (k : ℤ) := by
      simp only [S, abs_le]
      constructor <;> omega
    exact_mod_cast h
  have approx (t u : Fin k) (he : packet (chart h p M R) k a d t =
      packet (chart h p M R) k a d u) :
      |(S t u : ℝ) * phase p M d i.val - (B t u : ℝ)| < 1/(R : ℝ) := by
    simp only [S, Int.cast_sub, Int.cast_natCast]
    exact bin_return_quotDiff (by omega) (digit_bin_eq_of_chart_eq he i)
  have z := cross_eq_of_approx hR (size r s) (size t u) (approx r s hrs) (approx t u htu)
  simpa only [S, B, quotDiff, Int.cast_mul, Int.cast_sub, Int.cast_natCast, packet, digit]
    using congrArg (fun z : ℤ ↦ (z : ZMod p)) z

/-- At `j = v_p(d)` the digit moves exactly linearly even without any bin
comparison, and its velocity is nonzero. -/
private lemma moving_digit {h k p L a d : ℕ} (hp : p.Prime) (hL : 0 < L) (hLp : L < p)
    (hd : 0 < d) (hdh : d < p^h) :
    ∃ (i : Fin h) (C v : ZMod p), v ≠ 0 ∧ ∀ t : Fin k,
      packet (digit h p L) k a d t i = C + (t.val : ZMod p) * v := by
  let j := d.factorization p
  have hj : j < h := lt_of_not_ge fun hh ↦ (Nat.not_dvd_of_pos_of_lt hd hdh)
    ((hp.pow_dvd_iff_le_factorization hd.ne').2 hh)
  obtain ⟨m, hm⟩ : p^j ∣ d := (hp.pow_dvd_iff_le_factorization hd.ne').2 le_rfl
  have hpm : ¬ p ∣ m := by
    rintro ⟨n, hn⟩
    have hnext : p^(j+1) ∣ d := ⟨n, by rw [hm, hn, pow_succ, mul_assoc]⟩
    exact (Nat.not_succ_le_self j) ((hp.pow_dvd_iff_le_factorization hd.ne').1 hnext)
  refine ⟨⟨j,hj⟩, ((L*a / p^j : ℕ) : ZMod p), ((L*m : ℕ) : ZMod p), ?_, ?_⟩
  · intro hz
    exact (hp.dvd_mul.mp ((ZMod.natCast_eq_zero_iff ..).mp hz)).elim
      (Nat.not_dvd_of_pos_of_lt hL hLp) hpm
  · intro t
    change ((L*(a+t.val*d) / p^j : ℕ) : ZMod p) = _
    have he : L*(a+t.val*d) = L*a + (t.val*(L*m))*p^j := by rw [hm]; ring
    rw [he, Nat.add_mul_div_right _ _ (pow_pos hp.pos _), Nat.cast_add, Nat.cast_mul]

/-- A single nonzero field slope works on *every* fiber of a non-injective
uniform chart packet. There is no restriction on the starting point. -/
theorem common_slope_of_not_injective {h k p L R a d : ℕ} (hp : p.Prime) (hkp : k < p)
    (hL : 0 < L) (hLp : L < p) (hd : 0 < d) (hdh : d < p^h) (hR : 2*k < R)
    (hn : ¬ Function.Injective (packet (chart h p L R) k a d)) :
    ∃ V : Fin h → ZMod p, V ≠ 0 ∧ ∀ γ : Vec h,
      AffineOn (packet (digit h p L) k a d) {t | packet (chart h p L R) k a d t = γ} V := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let X := packet (digit h p L) k a d
  let w := packet (chart h p L R) k a d
  obtain ⟨r,s,he,hrs⟩ := Function.not_injective_iff.mp hn
  let S := (r.val : ZMod p) - s.val
  have hS : S ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    apply hrs
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (r.isLt.trans hkp), ZMod.val_natCast_of_lt (s.isLt.trans hkp)]
      using congrArg ZMod.val eq
  let V (i : Fin h) := (X r i - X s i) / S
  have disp (t u : Fin k) (htu : w t = w u) (i : Fin h) :
      X t i - X u i = ((t.val : ZMod p) - u.val) * V i := by
    dsimp only [V]
    rw [← mul_div_assoc, eq_div_iff hS, mul_comm (X t i - X u i) S]
    exact digit_cross hR he htu i
  refine ⟨V, ?_, ?_⟩
  · obtain ⟨j,C,v,hv,hj⟩ := moving_digit (a := a) (k := k) hp hL hLp hd hdh
    intro hV
    have hz : X r j - X s j = 0 := by simpa only [hV, Pi.zero_apply, mul_zero] using disp r s he j
    simp only [X, hj] at hz
    exact (mul_ne_zero hS hv) (by dsimp only [S]; linear_combination hz)
  · intro γ
    by_cases occ : ∃ u : Fin k, w u = γ
    · obtain ⟨u,hu⟩ := occ
      refine ⟨fun i ↦ X u i - (u.val : ZMod p)*V i, ?_⟩
      intro t ht i
      change w t = γ at ht
      change X t i = _
      linear_combination disp t u (ht.trans hu.symm) i
    · exact ⟨0, fun t ht ↦ (occ ⟨t,ht⟩).elim⟩

/-- Specialization to the readout resolution `R = k^3`. -/
theorem common_slope_cube {h k p L a d : ℕ} (hk : 2 ≤ k) (hp : p.Prime) (hkp : k < p)
    (hL : 0 < L) (hLp : L < p) (hd : 0 < d) (hdh : d < p^h)
    (hn : ¬ Function.Injective (packet (chart h p L (k^3)) k a d)) :
    ∃ V : Fin h → ZMod p, V ≠ 0 ∧ ∀ γ : Vec h,
      AffineOn (packet (digit h p L) k a d) {t | packet (chart h p L (k^3)) k a d t = γ} V := by
  apply common_slope_of_not_injective hp hkp hL hLp hd hdh _ hn
  have hsq : 2 < k^2 := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_left hk 2)
  exact Nat.mul_lt_mul_of_pos_right hsq (by omega : 0 < k)

end VW
