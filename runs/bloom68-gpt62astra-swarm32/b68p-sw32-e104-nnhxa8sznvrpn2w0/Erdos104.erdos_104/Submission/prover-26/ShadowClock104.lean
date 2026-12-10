import Mathlib

/-!
# A deterministic shadow clock and marked windows

All path and mark indices are integers. The hypotheses on tracking and on
frequency are based at a *single* time `k`; no uniformity in the base time,
injectivity of the path, or bound on its individual steps is required.

* `exists_shadow` uses the nearest-integer clock in either time direction.
* `signedFrequency_of_segments` and `signedFrequency_of_birkhoffSum` turn two
  ordinary positive-length estimates into a single signed count estimate.
* `SignedFrequency.window_card_at_scale` and `time_witnesses_of_window_card`
  give the mark-only result, independently of geometry.
* `exists_shadow_and_many_marks` packages the shadow and the localized indices
  at a single scale. `marks_near_clock_of_budget` allows separate error budgets.
-/

namespace ShadowClock104

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Signed linear tracking at `k`, with an additive startup scale `L`. -/
def Tracks (X : ℤ → Plane) (k : ℤ) (u : Plane) (d e L : ℝ) : Prop :=
  ∀ n : ℤ, ‖X (k + n) - (X k + ((n : ℝ) * d) • u)‖ ≤ e * (|(n : ℝ)| + L)

/-- Nearest signed time, i.e. `⌊t / d + 1 / 2⌋`. -/
noncomputable def clock (t d : ℝ) : ℤ := round (t / d)

theorem clock_eq_floor (t d : ℝ) : clock t d = ⌊t / d + 1 / 2⌋ := round_eq _

theorem clock_bounds {t d : ℝ} (hd : 0 < d) :
    |(clock t d : ℝ)| ≤ |t| / d + 1 / 2 ∧ |(clock t d : ℝ) * d - t| ≤ d / 2 := by
  have h : |(clock t d : ℝ) - t / d| ≤ 1 / 2 := by
    rw [abs_sub_comm]; exact abs_sub_round _
  constructor
  · calc
      |(clock t d : ℝ)| = |((clock t d : ℝ) - t / d) + t / d| := by rw [sub_add_cancel]
      _ ≤ |(clock t d : ℝ) - t / d| + |t / d| := abs_add_le ..
      _ ≤ |t| / d + 1 / 2 := by rw [abs_div, abs_of_pos hd]; linarith
  · calc
      |(clock t d : ℝ) * d - t| = |((clock t d : ℝ) - t / d) * d| := by
        rw [sub_mul, div_mul_cancel₀ _ hd.ne']
      _ = |(clock t d : ℝ) - t / d| * d := by rw [abs_mul, abs_of_pos hd]
      _ ≤ d / 2 := by linarith [mul_le_mul_of_nonneg_right h hd.le]

/-- Clock time is bounded on the projection range `[-4 R, 4 R]`. -/
theorem clock_time_le {t d w0 R : ℝ} (hw : 0 < w0) (hwd : w0 ≤ d) (ht : |t| ≤ 4 * R) :
    |(clock t d : ℝ)| ≤ 4 * R / w0 + 1 := by
  have h := (clock_bounds (t := t) (hw.trans_le hwd)).1
  have h₁ := div_le_div_of_nonneg_left (abs_nonneg t) hw hwd
  have h₂ := div_le_div_of_nonneg_right ht hw.le
  linarith

/-- Basic spatial estimate, usable also for times other than the nearest one. -/
theorem Tracks.norm_sub_le {X : ℤ → Plane} {k : ℤ} {u : Plane} {d e L : ℝ}
    (hX : Tracks X k u d e L) (hu : ‖u‖ = 1) (n : ℤ) (t : ℝ) :
    ‖X (k + n) - (X k + t • u)‖ ≤ e * (|(n : ℝ)| + L) + |(n : ℝ) * d - t| := by
  calc
    _ ≤ ‖X (k + n) - (X k + ((n : ℝ) * d) • u)‖ +
        ‖(X k + ((n : ℝ) * d) • u) - (X k + t • u)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hu, mul_one]
      exact add_le_add_left (hX n) _

theorem shadow_at_clock {X : ℤ → Plane} {k : ℤ} {u : Plane} {t d e L w0 R : ℝ}
    (hX : Tracks X k u d e L) (hu : ‖u‖ = 1) (hw : 0 < w0) (hwd : w0 ≤ d)
    (hd : d ≤ 1) (he : 0 ≤ e) (ht : |t| ≤ 4 * R) :
    ‖X (k + clock t d) - (X k + t • u)‖ ≤ e * (4 * R / w0 + 1 + L) + 1 := by
  apply (hX.norm_sub_le hu _ _).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (by linarith [clock_time_le hw hwd ht]) he
  · linarith [(clock_bounds (t := t) (hw.trans_le hwd)).2]

/-- A signed path time shadows the target point on the drift line. -/
theorem exists_shadow {X : ℤ → Plane} {k : ℤ} {u : Plane} {t d e L w0 R : ℝ}
    (hX : Tracks X k u d e L) (hu : ‖u‖ = 1) (hw : 0 < w0) (hwd : w0 ≤ d)
    (hd : d ≤ 1) (he : 0 ≤ e) (ht : |t| ≤ 4 * R) :
    ∃ n : ℤ, ‖X (k + n) - (X k + t • u)‖ ≤ e * (4 * R / w0 + 1 + L) + 1 :=
  ⟨clock t d, shadow_at_clock hX hu hw hwd hd he ht⟩

/-- Marked *absolute* times in `[a,b)`. No decidability hypothesis on the mark is needed. -/
noncomputable def markedIco (mark : ℤ → Prop) (a b : ℤ) : Finset ℤ := by
  classical exact (Finset.Ico a b).filter mark

@[simp] theorem mem_markedIco {mark : ℤ → Prop} {a b i : ℤ} :
    i ∈ markedIco mark a b ↔ a ≤ i ∧ i < b ∧ mark i := by
  classical simp [markedIco, and_assoc]

/-- The signed cumulative count from `k` to `k+n`. In particular, at `n = -m < 0`
this is *minus* the count on `[k-m,k)`, so increments telescope across zero. -/
noncomputable def signedCount (mark : ℤ → Prop) (k n : ℤ) : ℝ :=
  if 0 ≤ n then ((markedIco mark k (k + n)).card : ℝ)
  else -((markedIco mark (k + n) k).card : ℝ)

/-- Two-sided additive error in the signed mark clock, at the single base time `k`. -/
def SignedFrequency (mark : ℤ → Prop) (k : ℤ) (freq e L : ℝ) : Prop :=
  ∀ n : ℤ, |signedCount mark k n - freq * (n : ℝ)| ≤ e * (|(n : ℝ)| + L)

private theorem markedIco_card_add (mark : ℤ → Prop) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((markedIco mark a b).card : ℝ) + ((markedIco mark b c).card : ℝ) =
      ((markedIco mark a c).card : ℝ) := by
  classical
  have hdis := Finset.disjoint_filter_filter (p := mark) (q := mark)
    (Finset.Ico_disjoint_Ico_consecutive a b c)
  unfold markedIco
  exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdis, ← Finset.filter_union,
    Finset.Ico_union_Ico_eq_Ico hab hbc] :
    ((Finset.Ico a b).filter mark).card + ((Finset.Ico b c).filter mark).card =
      ((Finset.Ico a c).filter mark).card)

/-- Increment identity for *all* ordered offsets, including windows straddling the base time. -/
theorem signedCount_sub (mark : ℤ → Prop) (k : ℤ) {a b : ℤ} (hab : a ≤ b) :
    signedCount mark k b - signedCount mark k a = ((markedIco mark (k + a) (k + b)).card : ℝ) := by
  have hab' : k + a ≤ k + b := by omega
  by_cases ha : 0 ≤ a
  · have hb := ha.trans hab
    have h := markedIco_card_add mark (show k ≤ k + a by omega) hab'
    simp only [signedCount, if_pos ha, if_pos hb]; linarith
  · by_cases hb : 0 ≤ b
    · have h := markedIco_card_add mark (show k + a ≤ k by omega) (show k ≤ k + b by omega)
      simp only [signedCount, if_neg ha, if_pos hb]; linarith
    · have h := markedIco_card_add mark hab' (show k + b ≤ k by omega)
      simp only [signedCount, if_neg ha, if_neg hb]; linarith

/-- Build the signed hypothesis from the ordinary (unsigned) counts of positive-length
forward and backward segments. The backward segment ends just *before* `k`. -/
theorem signedFrequency_of_segments {mark : ℤ → Prop} {k : ℤ} {freq e L : ℝ}
    (he : 0 ≤ e) (hL : 0 ≤ L)
    (hf : ∀ m : ℕ, 0 < m →
      |((markedIco mark k (k + m)).card : ℝ) - freq * m| ≤ e * (m + L))
    (hb : ∀ m : ℕ, 0 < m →
      |((markedIco mark (k - m) k).card : ℝ) - freq * m| ≤ e * (m + L)) :
    SignedFrequency mark k freq e L := by
  intro n
  match n with
  | .ofNat 0 => simpa [signedCount, markedIco] using mul_nonneg he hL
  | .ofNat (m+1) =>
    have hm : 0 ≤ ((m+1 : ℕ) : ℤ) := Int.natCast_nonneg _
    simpa only [Int.ofNat_eq_natCast, signedCount, if_pos hm, Int.cast_natCast, Nat.abs_cast]
      using hf (m+1) (by omega)
  | .negSucc m =>
    rw [show Int.negSucc m = -((m+1 : ℕ) : ℤ) from rfl]
    have hm : ¬(0 : ℤ) ≤ -((m+1 : ℕ) : ℤ) := by omega
    simp only [signedCount, if_neg hm, Int.cast_neg, Int.cast_natCast, mul_neg, abs_neg,
      Nat.abs_cast, ← sub_eq_add_neg]
    rw [neg_sub_neg, abs_sub_comm]
    exact hb (m+1) (by omega)

/-- Forward segment cardinal, in the usual Birkhoff sum over `Finset.range m`. -/
theorem markedIco_forward_sum (mark : ℤ → Prop) [DecidablePred mark] (k : ℤ) (m : ℕ) :
    ((markedIco mark k (k + m)).card : ℝ) =
      ∑ i ∈ Finset.range m, if mark (k + i) then (1 : ℝ) else 0 := by
  classical
  unfold markedIco
  rw [Finset.natCast_card_filter, Int.Ico_eq_finset_map]
  simp

/-- Backward Birkhoff sum, in visit order `k-1,k-2,…,k-m`. -/
theorem markedIco_backward_sum (mark : ℤ → Prop) [DecidablePred mark] (k : ℤ) (m : ℕ) :
    ((markedIco mark (k - m) k).card : ℝ) =
      ∑ i ∈ Finset.range m, if mark (k - (i : ℤ) - 1) then (1 : ℝ) else 0 := by
  have h := markedIco_forward_sum mark (k - m) m
  rw [sub_add_cancel] at h
  rw [h, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have him := Finset.mem_range.mp hi
  rw [show k - (m : ℤ) + ((m - 1 - i : ℕ) : ℤ) = k - (i : ℤ) - 1 by omega]

/-- Indicator-sum version of `signedFrequency_of_segments`. -/
theorem signedFrequency_of_birkhoff {mark : ℤ → Prop} [DecidablePred mark] {k : ℤ}
    {freq e L : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L)
    (hf : ∀ m : ℕ, 0 < m →
      |(∑ i ∈ Finset.range m, if mark (k + i) then (1 : ℝ) else 0) - freq * m| ≤ e * (m + L))
    (hb : ∀ m : ℕ, 0 < m →
      |(∑ i ∈ Finset.range m, if mark (k - (i : ℤ) - 1) then (1 : ℝ) else 0) - freq * m| ≤
        e * (m + L)) : SignedFrequency mark k freq e L := by
  apply signedFrequency_of_segments he hL
  · simpa only [markedIco_forward_sum] using hf
  · simpa only [markedIco_backward_sum] using hb

/-- Mathlib `birkhoffSum` interface for the same signed counting convention. -/
theorem signedFrequency_of_birkhoffSum {mark : ℤ → Prop} [DecidablePred mark] {k : ℤ}
    {freq e L : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L)
    (hf : ∀ m : ℕ, 0 < m →
      |birkhoffSum (· + 1) (fun i => if mark i then (1 : ℝ) else 0) m k - freq * m| ≤
        e * (m + L))
    (hb : ∀ m : ℕ, 0 < m →
      |birkhoffSum (· - 1) (fun i => if mark i then (1 : ℝ) else 0) m (k - 1) - freq * m| ≤
        e * (m + L)) : SignedFrequency mark k freq e L := by
  apply signedFrequency_of_birkhoff he hL
  · simpa only [birkhoffSum, add_right_iterate, nsmul_one] using hf
  · simpa only [birkhoffSum, sub_eq_add_neg, add_right_iterate, nsmul_eq_mul, mul_neg_one,
      add_right_comm k (-1)] using hb

/-- If a backward Birkhoff sum starts at `k` rather than `k-1`, its difference from
the convention above costs at most one mark (just the two end indicators). -/
theorem backward_birkhoff_base_error (mark : ℤ → Prop) [DecidablePred mark] (k : ℤ) (m : ℕ) :
    |birkhoffSum (· - 1) (fun i => if mark i then (1 : ℝ) else 0) m (k - 1) -
      birkhoffSum (· - 1) (fun i => if mark i then (1 : ℝ) else 0) m k| ≤ 1 := by
  have h := dist_birkhoffSum_apply_birkhoffSum (fun i : ℤ => i - 1)
    (fun i => if mark i then (1 : ℝ) else 0) m k
  simp only [Real.dist_eq] at h
  rw [h]
  split_ifs <;> norm_num

/-- The discrepancy of a translated interval costs only the two endpoint errors. -/
theorem SignedFrequency.interval_error {mark : ℤ → Prop} {k : ℤ} {freq e L : ℝ}
    (h : SignedFrequency mark k freq e L) {a b : ℤ} (hab : a ≤ b) :
    |((markedIco mark (k + a) (k + b)).card : ℝ) - freq * ((b : ℝ) - (a : ℝ))| ≤
      e * (|(a : ℝ)| + L) + e * (|(b : ℝ)| + L) := by
  rw [← signedCount_sub mark k hab, abs_le]
  have ha := abs_le.mp (h a)
  have hb := abs_le.mp (h b)
  constructor <;> linarith

/-- Finite window of marked times about `k+n`. Its *unfiltered* length is `2m`. -/
noncomputable def markedWindow (mark : ℤ → Prop) (k n : ℤ) (m : ℕ) : Finset ℤ :=
  markedIco mark (k + (n - m)) (k + (n + m))

/-- Uniform lower bound in a centered window; `n` may be negative, positive or zero. -/
theorem SignedFrequency.window_lower {mark : ℤ → Prop} {k : ℤ} {freq e L : ℝ}
    (h : SignedFrequency mark k freq e L) (he : 0 ≤ e) (n : ℤ) (m : ℕ) :
    freq * (2 * (m : ℝ)) - 2 * (e * (|(n : ℝ)| + m + L)) ≤
      ((markedWindow mark k n m).card : ℝ) := by
  have hi := (abs_le.mp (h.interval_error (a := n - m) (b := n + m) (by omega))).1
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at hi
  have hm : |(n : ℝ) - m| ≤ |(n : ℝ)| + m := by simpa using abs_sub (n : ℝ) (m : ℝ)
  have hp : |(n : ℝ) + m| ≤ |(n : ℝ)| + m := by simpa using abs_add_le (n : ℝ) (m : ℝ)
  unfold markedWindow
  linarith [mul_le_mul_of_nonneg_left hm he, mul_le_mul_of_nonneg_left hp he]

/-- Mark-only lower bound at real scale `s` around *any* translated time, with the
endpoint errors charged to the budget `η s / 4`. In particular one can take `s = τ * R`. -/
theorem SignedFrequency.window_card_at_scale {mark : ℤ → Prop} {k n : ℤ} {freq e L η s : ℝ}
    (h : SignedFrequency mark k freq e L) (he : 0 ≤ e) (hs : 0 ≤ s) (hη : 0 ≤ η) (hf : η ≤ freq)
    (hcount : e * (|(n : ℝ)| + (s / 2 + 1) + L) ≤ η * s / 4) :
    (η / 2) * s ≤ ((markedWindow mark k n ⌈s / 2⌉₊).card : ℝ) := by
  let m := ⌈s / 2⌉₊
  have hm₁ : s / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm₂ : (m : ℝ) ≤ s / 2 + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ s / 2)).le
  have herr := (mul_le_mul_of_nonneg_left
    (show |(n : ℝ)| + m + L ≤ |(n : ℝ)| + (s / 2 + 1) + L by linarith) he).trans hcount
  have hmain : η * s ≤ freq * (2 * (m : ℝ)) := calc
    _ ≤ η * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hη
    _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)
  change (η / 2) * s ≤ ((markedWindow mark k n m).card : ℝ)
  linarith [h.window_lower he n m]

/-- Purely temporal count-to-witness interface, usable for any retained predicate and
any real lower bound. It requires no path, spatial hypothesis or frequency hypothesis. -/
theorem time_witnesses_of_window_card {mark : ℤ → Prop} {k n : ℤ} {m : ℕ} {q : ℝ}
    (hc : q ≤ ((markedWindow mark k n m).card : ℝ)) :
    ∃ S : Finset ℤ, q ≤ (S.card : ℝ) ∧ ∀ i ∈ S, mark i ∧ |((i - (k + n) : ℤ) : ℝ)| ≤ m := by
  refine ⟨markedWindow mark k n m, hc, ?_⟩
  intro i hi
  obtain ⟨ha, hb, hmark⟩ := mem_markedIco.mp hi
  refine ⟨hmark, abs_le.mpr ?_⟩
  exact_mod_cast (show -(m : ℤ) ≤ i - (k + n) ∧ i - (k + n) ≤ m by omega)

/-- Transfer tracking from the line to any time within `M` of `n`. -/
theorem Tracks.norm_sub_le_in_window {X : ℤ → Plane} {k n j : ℤ} {u : Plane} {d e L M : ℝ}
    (hX : Tracks X k u d e L) (hu : ‖u‖ = 1) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hj : |(j : ℝ) - (n : ℝ)| ≤ M) (t : ℝ) :
    ‖X (k + j) - (X k + t • u)‖ ≤
      e * (|(n : ℝ)| + M + L) + M * d + |(n : ℝ) * d - t| := by
  have htime : |(j : ℝ)| + L ≤ |(n : ℝ)| + M + L := by
    linarith [abs_sub_abs_le_abs_sub (j : ℝ) (n : ℝ)]
  have hdist := abs_sub_le ((j : ℝ) * d) ((n : ℝ) * d) t
  rw [← sub_mul, abs_mul, abs_of_nonneg hd] at hdist
  linarith [hX.norm_sub_le hu j t, mul_le_mul_of_nonneg_left htime he,
    mul_le_mul_of_nonneg_right hj hd]

/-- A time close to `n` also maps near the actual shadow point `X (k+n)`. -/
theorem Tracks.norm_sub_path_in_window {X : ℤ → Plane} {k n j : ℤ} {u : Plane} {d e L M : ℝ}
    (hX : Tracks X k u d e L) (hu : ‖u‖ = 1) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hj : |(j : ℝ) - (n : ℝ)| ≤ M) :
    ‖X (k + j) - X (k + n)‖ ≤ 2 * (e * (|(n : ℝ)| + M + L)) + M * d := by
  have hj' := hX.norm_sub_le_in_window hu he hd hj ((n : ℝ) * d)
  simp only [sub_self, abs_zero, add_zero] at hj'
  have hM := (abs_nonneg _).trans hj
  have hcenter := mul_le_mul_of_nonneg_left (show |(n : ℝ)| + L ≤ |(n : ℝ)| + M + L by linarith) he
  calc
    _ ≤ ‖X (k + j) - (X k + ((n : ℝ) * d) • u)‖ +
        ‖(X k + ((n : ℝ) * d) • u) - X (k + n)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by rw [norm_sub_rev _ (X (k + n))]; linarith [hX n]

/-- Generic count-to-witness interface. `q` is *any* real lower bound for the
number of retained marks in this window; no frequency hypothesis is required.
The same indices are near both the target and the actual path point at time `k+n`. -/
theorem witnesses_of_window_card {X : ℤ → Plane} {k n : ℤ} {m : ℕ} {u : Plane}
    {mark : ℤ → Prop} {d e L q : ℝ} (hX : Tracks X k u d e L) (hu : ‖u‖ = 1)
    (he : 0 ≤ e) (hd : 0 ≤ d) (hc : q ≤ ((markedWindow mark k n m).card : ℝ)) (t : ℝ) :
    ∃ S : Finset ℤ, q ≤ (S.card : ℝ) ∧ ∀ i ∈ S, mark i ∧ |((i - (k + n) : ℤ) : ℝ)| ≤ m ∧
      ‖X i - (X k + t • u)‖ ≤ e * (|(n : ℝ)| + m + L) + m * d + |(n : ℝ) * d - t| ∧
      ‖X i - X (k + n)‖ ≤ 2 * (e * (|(n : ℝ)| + m + L)) + m * d := by
  obtain ⟨S, hcard, hmem⟩ := time_witnesses_of_window_card hc
  refine ⟨S, hcard, ?_⟩
  intro i hi
  obtain ⟨hmark, hnear⟩ := hmem i hi
  have hj : |((i - k : ℤ) : ℝ) - (n : ℝ)| ≤ m := by
    simpa only [Int.cast_sub, Int.cast_add, sub_add_eq_sub_sub] using hnear
  exact ⟨hmark, hnear, by simpa using hX.norm_sub_le_in_window hu he hd hj t,
    by simpa using hX.norm_sub_path_in_window hu he hd hj⟩

/-- Many marks near the nearest clock time and its target. This version exposes the two
scalar error budgets independently. The centered half-open interval has radius `⌈s/2⌉₊`,
so it has length at least `s` but leaves room in the spatial radius `s+1` for tracking error. -/
theorem marks_near_clock_of_budget {X : ℤ → Plane} {mark : ℤ → Prop} {k : ℤ} {u : Plane}
    {t d w0 R s freq η ex Lx em Lm : ℝ}
    (hX : Tracks X k u d ex Lx) (hmark : SignedFrequency mark k freq em Lm)
    (hu : ‖u‖ = 1) (hw : 0 < w0) (hwd : w0 ≤ d) (hd : d ≤ 1) (ht : |t| ≤ 4 * R)
    (hex : 0 ≤ ex) (hem : 0 ≤ em) (hs : 2 ≤ s) (hη : 0 ≤ η) (hf : η ≤ freq)
    (hspace : ex * (4 * R / w0 + 1 + (s / 2 + 1) + Lx) ≤ s / 4)
    (hcount : em * (4 * R / w0 + 1 + (s / 2 + 1) + Lm) ≤ η * s / 4) :
    ∃ S : Finset ℤ, (η / 2) * s ≤ (S.card : ℝ) ∧ ∀ i ∈ S, mark i ∧
      |((i - (k + clock t d) : ℤ) : ℝ)| ≤ s / 2 + 1 ∧
      ‖X i - (X k + t • u)‖ ≤ s + 1 ∧ ‖X i - X (k + clock t d)‖ ≤ s + 1 := by
  let n := clock t d
  let m := ⌈s / 2⌉₊
  have hn : |(n : ℝ)| ≤ 4 * R / w0 + 1 := clock_time_le hw hwd ht
  have hm₂ : (m : ℝ) ≤ s / 2 + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ s / 2)).le
  have hx := (mul_le_mul_of_nonneg_left
    (show |(n : ℝ)| + m + Lx ≤ 4 * R / w0 + 1 + (s / 2 + 1) + Lx by linarith) hex).trans hspace
  have hc : (η / 2) * s ≤ ((markedWindow mark k n m).card : ℝ) := by
    apply hmark.window_card_at_scale hem (by linarith) hη hf
    exact (mul_le_mul_of_nonneg_left (by linarith) hem).trans hcount
  obtain ⟨S, hS, hmem⟩ := witnesses_of_window_card hX hu hex (hw.le.trans hwd) hc t
  refine ⟨S, hS, ?_⟩
  intro i hi
  obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := hmem i hi
  have hr : |(n : ℝ) * d - t| ≤ d / 2 := (clock_bounds (hw.trans_le hwd)).2
  have hmd : (m : ℝ) * d ≤ m := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  exact ⟨hi₁, hi₂.trans hm₂, by linarith, by change ‖X i - X (k + n)‖ ≤ s + 1; linarith⟩

/-- Fixed-scale corollary. It suffices that `L ≤ R`, `τ ≤ 1`, `τ R ≥ 2`, and the
dimensionless error satisfy `e (4 / w0 + 4) ≤ η τ / 4`. The witnesses are distinct
*indices*, not necessarily distinct points of the path. Both the actual shadow and
the point on the drift line are within `τ R + 1` of every retained marked point. -/
theorem exists_shadow_and_many_marks {X : ℤ → Plane} {mark : ℤ → Prop} {k : ℤ} {u : Plane}
    {t d w0 R τ freq η e L : ℝ}
    (hX : Tracks X k u d e L) (hmark : SignedFrequency mark k freq e L)
    (hu : ‖u‖ = 1) (hw : 0 < w0) (hwd : w0 ≤ d) (hd : d ≤ 1) (ht : |t| ≤ 4 * R)
    (he : 0 ≤ e) (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hf : η ≤ freq)
    (hR : 1 ≤ R) (hL : L ≤ R) (hτ : τ ≤ 1) (hs : 2 ≤ τ * R)
    (hsmall : e * (4 / w0 + 4) ≤ η * τ / 4) :
    ∃ n : ℤ, |(n : ℝ)| ≤ 4 * R / w0 + 1 ∧
      ‖X (k + n) - (X k + t • u)‖ ≤ e * (4 * R / w0 + 1 + L) + 1 ∧
      ∃ S : Finset ℤ, (η / 2) * (τ * R) ≤ (S.card : ℝ) ∧ ∀ i ∈ S, mark i ∧
        |((i - (k + n) : ℤ) : ℝ)| ≤ τ * R + 1 ∧
        ‖X i - (X k + t • u)‖ ≤ τ * R + 1 ∧ ‖X i - X (k + n)‖ ≤ τ * R + 1 := by
  have hR₀ : 0 ≤ R := by linarith
  have hscale : τ * R ≤ R := by simpa using mul_le_mul_of_nonneg_right hτ hR₀
  have hcount : e * (4 * R / w0 + 1 + (τ * R / 2 + 1) + L) ≤ η * (τ * R) / 4 := calc
    _ ≤ e * ((4 / w0 + 4) * R) := by
      apply mul_le_mul_of_nonneg_left _ he
      calc
        _ ≤ 4 * R / w0 + 4 * R := by linarith
        _ = _ := by ring
    _ = (e * (4 / w0 + 4)) * R := by ring
    _ ≤ (η * τ / 4) * R := mul_le_mul_of_nonneg_right hsmall hR₀
    _ = _ := by ring
  have hspace := hcount.trans (show η * (τ * R) / 4 ≤ τ * R / 4 by
    linarith [mul_le_mul_of_nonneg_right hη₁ (show 0 ≤ τ * R by linarith)])
  obtain ⟨S, hS, hmem⟩ :=
    marks_near_clock_of_budget hX hmark hu hw hwd hd ht he he hs hη hf hspace hcount
  refine ⟨clock t d, clock_time_le hw hwd ht, shadow_at_clock hX hu hw hwd hd he ht, S, hS, ?_⟩
  intro i hi
  obtain ⟨hm, ht', hp, hx⟩ := hmem i hi
  exact ⟨hm, by linarith, hp, hx⟩

end ShadowClock104
