import Submission.Spec
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Unbounded numbers of representations as sums of two cubes

A direct tangent-doubling construction on `a^3 + b^3 = 19`.
The parameter `r = (a+b)/(a-b)` evolves by a rational function whose
2-adic valuation strictly increases; a separate elementary real-order
argument shows that the positive arc is visited infinitely many times.
This is independent of the open polylogarithmic-bound problem.
-/

open AdditiveCombinatorics Asymptotics Filter Finset

namespace CubeUnbounded829

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-- Denominator of the parameter-doubling map. -/
def disc (r : ℚ) : ℚ := 1 - 6*r^2 - 3*r^4

/-- The parameter-doubling map. -/
def nextR (r : ℚ) : ℚ := 8*r / disc r

/-- The always-positive auxiliary denominator. -/
def aux (r : ℚ) : ℚ := 1 + 3*r^2

lemma val_two : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by norm_num)

lemma val_three : padicValRat 2 (3 : ℚ) = 0 := by
  change padicValRat 2 ((3 : ℕ) : ℚ) = 0
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 3)]
  norm_num

lemma val_six : padicValRat 2 (6 : ℚ) = 1 := by
  rw [show (6 : ℚ) = 2*3 by norm_num,
    padicValRat.mul (by norm_num : (2 : ℚ) ≠ 0) (by norm_num : (3 : ℚ) ≠ 0),
    val_two, val_three]
  norm_num

lemma val_eight : padicValRat 2 (8 : ℚ) = 3 := by
  rw [show (8 : ℚ) = 2^3 by norm_num, padicValRat.pow, val_two]
  norm_num

lemma val_neg_four : padicValRat 2 (-4 : ℚ) = 2 := by
  rw [padicValRat.neg, show (4 : ℚ) = 2^2 by norm_num, padicValRat.pow, val_two]
  norm_num

lemma val_disc {r : ℚ} (hr : 0 < padicValRat 2 r) :
    disc r ≠ 0 ∧ padicValRat 2 (disc r) = 0 := by
  have hr0 : r ≠ 0 := by
    intro he
    simp [he] at hr
  let x : ℚ := -(6 * r^2)
  let y : ℚ := -(3 * r^4)
  have hx0 : x ≠ 0 := by dsimp [x]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hr0))
  have hy0 : y ≠ 0 := by dsimp [y]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hr0))
  have hxval : 0 < padicValRat 2 x := by
    dsimp [x]
    rw [padicValRat.neg, padicValRat.mul (by norm_num : (6 : ℚ) ≠ 0) (pow_ne_zero _ hr0),
      val_six, padicValRat.pow]
    norm_num
    omega
  have hyval : 0 < padicValRat 2 y := by
    dsimp [y]
    rw [padicValRat.neg, padicValRat.mul (by norm_num : (3 : ℚ) ≠ 0) (pow_ne_zero _ hr0),
      val_three, padicValRat.pow]
    norm_num
    omega
  have htval : x + y ≠ 0 → 0 < padicValRat 2 (x+y) := by
    intro ht
    have h := padicValRat.lt_add_of_lt (p := 2) (q := (1 : ℚ)) ht (by simpa using hxval)
      (by simpa using hyval)
    simpa using h
  have hdrep : disc r = 1 + (x+y) := by dsimp [disc, x, y]; ring
  have hd0 : disc r ≠ 0 := by
    intro hd
    have ht0 : x+y ≠ 0 := by
      intro ht
      rw [hdrep, ht] at hd
      norm_num at hd
    have hv := htval ht0
    have he : x+y = (-1 : ℚ) := by rw [hdrep] at hd; linarith
    rw [he, padicValRat.neg, padicValRat.one] at hv
    omega
  refine ⟨hd0, ?_⟩
  by_cases ht0 : x+y = 0
  · rw [hdrep, ht0]
    norm_num
  · have hv := htval ht0
    rw [hdrep]
    have h := padicValRat.add_eq_of_lt (p := 2) (q := (1 : ℚ)) (r := x+y)
      (by simpa [← hdrep] using hd0) (by norm_num) ht0 (by simpa using hv)
    simpa using h

lemma val_nextR {r : ℚ} (hr : 0 < padicValRat 2 r) :
    padicValRat 2 (nextR r) = padicValRat 2 r + 3 := by
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr
  obtain ⟨hd0, hdval⟩ := val_disc hr
  rw [nextR, padicValRat.div (mul_ne_zero (by norm_num : (8 : ℚ) ≠ 0) hr0) hd0,
    padicValRat.mul (by norm_num : (8 : ℚ) ≠ 0) hr0, val_eight, hdval]
  omega

/-- Iterates have strictly increasing 2-adic valuations, hence are all distinct. -/
lemma val_iterate (r : ℚ) (hr : 0 < padicValRat 2 r) (n : ℕ) :
    padicValRat 2 (nextR^[n] r) = padicValRat 2 r + 3*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', val_nextR]
    · rw [ih]
      push_cast
      ring
    · rw [ih]
      positivity

lemma nextR_iterate_injective (r : ℚ) (hr : 0 < padicValRat 2 r) :
    Function.Injective (fun n : ℕ => nextR^[n] r) := by
  intro m n hmn
  have hv := congrArg (padicValRat 2) hmn
  rw [val_iterate r hr m, val_iterate r hr n] at hv
  omega

/-- For a nonzero parameter strictly inside the unit interval, either the
next point is on the positive arc, or its absolute parameter grows by 8. -/
lemma return_or_growth {r : ℚ} (hr : 0 < |r|) (hsmall : |r| < 1)
    (hdisc : disc r ≠ 0) :
    1 < |nextR r| ∨ 8 * |r| ≤ |nextR r| := by
  have hpow4 : |r|^4 = r^4 := by
    calc
      |r|^4 = (|r|^2)^2 := by ring
      _ = (r^2)^2 := by rw [sq_abs]
      _ = r^4 := by ring
  have hidentity : 8*|r| + disc r =
      (1-|r|)*(3*|r|^3+3*|r|^2+9*|r|+1) := by
    dsimp [disc]
    rw [← sq_abs r, ← hpow4]
    ring
  have hbound : 0 < 8*|r| + disc r := by
    rw [hidentity]
    exact mul_pos (sub_pos.mpr hsmall) (by positivity)
  rcases lt_or_gt_of_ne hdisc with hn | hp
  · left
    have habs : |nextR r| = 8*|r| / (-disc r) := by
      rw [nextR, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 8), abs_of_neg hn]
    rw [habs, lt_div_iff₀ (neg_pos.mpr hn)]
    linarith
  · right
    have hdle : disc r ≤ 1 := by
      dsimp [disc]
      nlinarith [sq_nonneg r, sq_nonneg (r^2)]
    have habs : |nextR r| = 8*|r| / disc r := by
      rw [nextR, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 8), abs_of_pos hp]
    rw [habs, le_div_iff₀ hp]
    have h := mul_le_mul_of_nonneg_left hdle (by positivity : (0 : ℚ) ≤ 8*|r|)
    linarith

lemma abs_ne_one_of_val_pos {r : ℚ} (hr : 0 < padicValRat 2 r) : |r| ≠ 1 := by
  intro he
  rcases (abs_eq (by norm_num : (0 : ℚ) ≤ 1)).mp he with h | h
  · rw [h, padicValRat.one] at hr
    omega
  · rw [h, padicValRat.neg, padicValRat.one] at hr
    omega

/-- Every 2-adically nonzero parameter of positive valuation eventually
enters the positive arc under iteration. No elliptic-curve topology is used. -/
theorem iterate_returns (r : ℚ) (hr : 0 < padicValRat 2 r) :
    ∃ n : ℕ, 1 < |nextR^[n] r| := by
  by_contra h
  push Not at h
  have hr0 : r ≠ 0 := by intro hz; simp [hz] at hr
  have hrabs : 0 < |r| := abs_pos.mpr hr0
  have hvert (n : ℕ) : 0 < padicValRat 2 (nextR^[n] r) := by
    rw [val_iterate r hr n]
    positivity
  have hsmall (n : ℕ) : |nextR^[n] r| < 1 := by
    have hn := h n
    have hne := abs_ne_one_of_val_pos (hvert n)
    exact lt_of_le_of_ne hn hne
  have hgrow (n : ℕ) : 8*|nextR^[n] r| ≤ |nextR^[n+1] r| := by
    rw [Function.iterate_succ_apply']
    have hnr0 : nextR^[n] r ≠ 0 := by
      intro hz
      have hv := hvert n
      simp [hz] at hv
    rcases return_or_growth (abs_pos.mpr hnr0) (hsmall n) (val_disc (hvert n)).1 with hret | hgr
    · have hh := h (n+1)
      rw [Function.iterate_succ_apply'] at hh
      exact False.elim (not_lt_of_ge hh hret)
    · exact hgr
  have hpow (n : ℕ) : (8 : ℚ)^n * |r| ≤ |nextR^[n] r| := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (8 : ℚ)^(n+1) * |r| = 8*((8 : ℚ)^n * |r|) := by rw [pow_succ]; ring
        _ ≤ 8*|nextR^[n] r| := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ |nextR^[n+1] r| := hgrow n
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |r|) (by norm_num : (1 : ℚ) < 8)
  have hbig : 1 < (8 : ℚ)^n * |r| := by
    have hh := (div_lt_iff₀ hrabs).mp hn
    simpa using hh
  exact not_lt_of_ge (h n) (hbig.trans_le (hpow n))

/-- The first ratio is `(3/2+5/2)/(3/2-5/2) = -4`. -/
def rseq (n : ℕ) : ℚ := nextR^[n] (-4)

lemma rseq_succ (n : ℕ) : rseq (n+1) = nextR (rseq n) := by
  simp [rseq, Function.iterate_succ_apply']

lemma rseq_val (n : ℕ) : padicValRat 2 (rseq n) = 2 + 3*n := by
  change padicValRat 2 (nextR^[n] (-4)) = _
  rw [val_iterate (-4 : ℚ) (by rw [val_neg_four]; norm_num), val_neg_four]

lemma rseq_val_pos (n : ℕ) : 0 < padicValRat 2 (rseq n) := by
  rw [rseq_val]
  positivity

lemma rseq_injective : Function.Injective rseq :=
  nextR_iterate_injective (-4 : ℚ) (by rw [val_neg_four]; norm_num)

lemma positive_indices_infinite : {n : ℕ | 1 < |rseq n|}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨k, hk⟩ := iterate_returns (rseq (n+1)) (rseq_val_pos (n+1))
  refine ⟨k+(n+1), ?_, by omega⟩
  simpa [rseq, Function.iterate_add_apply] using hk

/-- The other parameter `d = a-b` under tangent doubling. -/
def nextD (r d : ℚ) : ℚ := d * disc r / (2 * aux r)

lemma aux_pos (r : ℚ) : 0 < aux r := by
  dsimp [aux]
  positivity

lemma nextD_ne_zero {r d : ℚ} (hr : 0 < padicValRat 2 r) (hd : d ≠ 0) :
    nextD r d ≠ 0 := by
  apply div_ne_zero
  · exact mul_ne_zero hd (val_disc hr).1
  · exact ne_of_gt (mul_pos (by norm_num) (aux_pos r))

lemma next_product {r d : ℚ} (hr : 0 < padicValRat 2 r) :
    nextR r * nextD r d = 4 * (r*d) / aux r := by
  have hd := (val_disc hr).1
  have ha : aux r ≠ 0 := ne_of_gt (aux_pos r)
  dsimp [nextR, nextD]
  field_simp
  ring

/-- Tangent doubling preserves the scaled sum-of-cubes invariant. -/
lemma next_curve {r d : ℚ} (hr : 0 < padicValRat 2 r) :
    (nextD r d)^3 * nextR r * ((nextR r)^2 + 3) = d^3 * r * (r^2+3) := by
  have hd := (val_disc hr).1
  have ha : aux r ≠ 0 := ne_of_gt (aux_pos r)
  dsimp [nextR, nextD]
  field_simp
  dsimp [disc, aux]
  ring

/-- The recurrence is the elementary tangent construction on `a^3 + b^3`:
intersect the tangent again and swap the two coordinates. -/
lemma tangent_form {r d : ℚ} (hr : 0 < padicValRat 2 r) (hd : d ≠ 0) :
    let a := d*(r+1)/2
    let b := d*(r-1)/2
    nextD r d * (nextR r + 1) / 2 = b * (b^3 + 2*a^3) / (b^3-a^3) ∧
    nextD r d * (nextR r - 1) / 2 = -a * (a^3 + 2*b^3) / (b^3-a^3) := by
  dsimp only
  let a : ℚ := d*(r+1)/2
  let b : ℚ := d*(r-1)/2
  have hdisc := (val_disc hr).1
  have haux : aux r ≠ 0 := ne_of_gt (aux_pos r)
  have hdeneq : b^3-a^3 = -(d^3) * aux r / 4 := by
    dsimp [a, b, aux]
    ring
  have hden : b^3-a^3 ≠ 0 := by
    rw [hdeneq]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd)) haux) (by norm_num)
  change nextD r d * (nextR r + 1) / 2 = b * (b^3 + 2*a^3) / (b^3-a^3) ∧
    nextD r d * (nextR r - 1) / 2 = -a * (a^3 + 2*b^3) / (b^3-a^3)
  constructor
  all_goals
    dsimp [nextD, nextR]
    field_simp
    dsimp [a, b, disc, aux]
    ring

def dseq : ℕ → ℚ
  | 0 => -1
  | n+1 => nextD (rseq n) (dseq n)

lemma state_invariants (n : ℕ) :
    dseq n ≠ 0 ∧ 0 < rseq n * dseq n ∧
      (dseq n)^3 * rseq n * ((rseq n)^2+3) = 76 := by
  induction n with
  | zero => norm_num [dseq, rseq]
  | succ n ih =>
    rw [rseq_succ]
    change nextD (rseq n) (dseq n) ≠ 0 ∧
      0 < nextR (rseq n) * nextD (rseq n) (dseq n) ∧
      (nextD (rseq n) (dseq n))^3 * nextR (rseq n) *
        ((nextR (rseq n))^2+3) = 76
    refine ⟨nextD_ne_zero (rseq_val_pos n) ih.1, ?_, ?_⟩
    · rw [next_product (rseq_val_pos n)]
      exact div_pos (mul_pos (by norm_num) ih.2.1) (aux_pos _)
    · rw [next_curve (rseq_val_pos n)]
      exact ih.2.2

/-- Coordinates corresponding to `(r,d)`, with `r=(a+b)/(a-b)`. -/
def coordA (n : ℕ) : ℚ := dseq n * (rseq n + 1) / 2
def coordB (n : ℕ) : ℚ := dseq n * (rseq n - 1) / 2
def point (n : ℕ) : ℚ × ℚ := (coordA n, coordB n)

lemma coord_sum (n : ℕ) : coordA n + coordB n = dseq n * rseq n := by
  dsimp [coordA, coordB]
  ring

lemma coord_diff (n : ℕ) : coordA n - coordB n = dseq n := by
  dsimp [coordA, coordB]
  ring

lemma coord_ratio (n : ℕ) :
    (coordA n + coordB n) / (coordA n - coordB n) = rseq n := by
  rw [coord_sum, coord_diff]
  field_simp [(state_invariants n).1]

lemma point_injective : Function.Injective point := by
  intro m n h
  apply rseq_injective
  have he := congrArg (fun p : ℚ × ℚ => (p.1+p.2)/(p.1-p.2)) h
  simpa only [point, coord_ratio] using he

lemma coord_cube_sum (n : ℕ) : (coordA n)^3 + (coordB n)^3 = 19 := by
  calc
    (coordA n)^3 + (coordB n)^3 =
        (dseq n)^3 * rseq n * ((rseq n)^2+3) / 4 := by
          dsimp [coordA, coordB]
          ring
    _ = 19 := by rw [(state_invariants n).2.2]; norm_num

lemma initial_point : point 0 = ((3 : ℚ)/2, (5 : ℚ)/2) := by
  norm_num [point, coordA, coordB, dseq, rseq]

lemma first_double : point 1 = ((895 : ℚ)/196, (-831 : ℚ)/196) := by
  norm_num [point, coordA, coordB, dseq, rseq, Function.iterate_succ_apply',
    nextR, nextD, disc, aux]

lemma coord_pos (n : ℕ) (hr : 1 < |rseq n|) :
    0 < coordA n ∧ 0 < coordB n := by
  have hsq : (1 : ℚ) < (rseq n)^2 := by
    have hm := mul_pos (sub_pos.mpr hr) (show (0 : ℚ) < |rseq n|+1 by positivity)
    nlinarith [sq_abs (rseq n)]
  have hd2 : 0 < (dseq n)^2 := sq_pos_of_ne_zero (state_invariants n).1
  have hab0 : 0 < (dseq n)^2 * ((rseq n)^2-1) := mul_pos hd2 (sub_pos.mpr hsq)
  have hab_identity : 4 * (coordA n * coordB n) =
      (dseq n)^2 * ((rseq n)^2-1) := by
    dsimp [coordA, coordB]
    ring
  have hab : 0 < coordA n * coordB n := by linarith
  have hs : 0 < coordA n + coordB n := by
    rw [coord_sum, mul_comm]
    exact (state_invariants n).2.1
  rcases mul_pos_iff.mp hab with h | h
  · exact h
  · linarith [h.1, h.2]

/-- Three doublings already give a new positive point. -/
lemma third_double_positive : 0 < (point 3).1 ∧ 0 < (point 3).2 := by
  apply coord_pos
  norm_num [rseq, Function.iterate_succ_apply', nextR, disc]

/-- The fixed positive rational Fermat curve has infinitely many points. -/
theorem infinite_positive_rational_points :
    {p : ℚ × ℚ | 0 < p.1 ∧ 0 < p.2 ∧ p.1^3+p.2^3 = 19}.Infinite := by
  have himg : (point '' {n : ℕ | 1 < |rseq n|}).Infinite :=
    Set.Infinite.image point_injective.injOn positive_indices_infinite
  apply himg.mono
  rintro p ⟨n, hn, rfl⟩
  exact ⟨(coord_pos n hn).1, (coord_pos n hn).2, coord_cube_sum n⟩

/-- A common positive denominator for a finite family of rational pairs. -/
def commonDen (s : Finset (ℚ × ℚ)) : ℕ :=
  ∏ p ∈ s, (p.1).den * (p.2).den

lemma commonDen_pos (s : Finset (ℚ × ℚ)) : 0 < commonDen s := by
  dsimp [commonDen]
  exact Finset.prod_pos (fun p _ => Nat.mul_pos p.1.den_pos p.2.den_pos)

lemma den_fst_dvd_commonDen (s : Finset (ℚ × ℚ)) (p : s) :
    p.val.1.den ∣ commonDen s := by
  exact (dvd_mul_right p.val.1.den p.val.2.den).trans
    (Finset.dvd_prod_of_mem (fun q : ℚ × ℚ => q.1.den * q.2.den) p.property)

lemma den_snd_dvd_commonDen (s : Finset (ℚ × ℚ)) (p : s) :
    p.val.2.den ∣ commonDen s := by
  exact (dvd_mul_left p.val.2.den p.val.1.den).trans
    (Finset.dvd_prod_of_mem (fun q : ℚ × ℚ => q.1.den * q.2.den) p.property)

lemma clear_positive_rat {q : ℚ} {D : ℕ} (hD : 0 < D) (hq : 0 < q)
    (hden : q.den ∣ D) : ∃ a : ℕ, 0 < a ∧ (a : ℚ) = (D : ℚ) * q := by
  obtain ⟨m, hm⟩ := hden
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  have hnumcast : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    have hi : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum.le
    have hc := congrArg (fun z : ℤ => (z : ℚ)) hi
    simpa only [Int.cast_natCast] using hc
  refine ⟨q.num.natAbs * m, ?_, ?_⟩
  · have hmpos : 0 < m := by
      rw [hm] at hD
      have hmne : m ≠ 0 := by
        intro hz
        simp [hz] at hD
      exact Nat.pos_of_ne_zero hmne
    exact Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_gt hnum)) hmpos
  · rw [hm]
    push_cast
    rw [hnumcast, ← Rat.den_mul_eq_num q]
    ring

/-- Cubes of strictly positive natural numbers, for a stronger count. -/
def positiveCubes : Set ℕ := {n | ∃ k : ℕ, 0 < k ∧ k^3 = n}

lemma positive_reps_le (n : ℕ) :
    sumRep positiveCubes n ≤ sumRep Erdos829.cubes n := by
  classical
  rw [sumRep_def, sumRep_def]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  rcases hp with ⟨hs, ⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
  exact ⟨hs, ⟨a, hea⟩, ⟨b, heb⟩⟩

/-- Clearing a single common denominator turns any finite family of distinct
positive rational points into at least that many ordered positive cube-sum
representations of `19 * D^3`. -/
theorem clear_finite_family (s : Finset (ℚ × ℚ))
    (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2 ∧ p.1^3+p.2^3 = 19) :
    s.card ≤ sumRep positiveCubes (19 * (commonDen s)^3) := by
  classical
  let D : ℕ := commonDen s
  have hDpos : 0 < D := commonDen_pos s
  have hDne : (D : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
  have exA (p : s) : ∃ a : ℕ, 0 < a ∧ (a : ℚ) = (D : ℚ) * p.val.1 :=
    clear_positive_rat hDpos (hs p.val p.property).1 (den_fst_dvd_commonDen s p)
  have exB (p : s) : ∃ b : ℕ, 0 < b ∧ (b : ℚ) = (D : ℚ) * p.val.2 :=
    clear_positive_rat hDpos (hs p.val p.property).2.1 (den_snd_dvd_commonDen s p)
  let A : s → ℕ := fun p => Classical.choose (exA p)
  let B : s → ℕ := fun p => Classical.choose (exB p)
  have hA (p : s) : 0 < A p ∧ (A p : ℚ) = (D : ℚ) * p.val.1 :=
    Classical.choose_spec (exA p)
  have hB (p : s) : 0 < B p ∧ (B p : ℚ) = (D : ℚ) * p.val.2 :=
    Classical.choose_spec (exB p)
  have hsum (p : s) : (A p)^3 + (B p)^3 = 19*D^3 := by
    apply Nat.cast_injective (R := ℚ)
    push_cast
    rw [(hA p).2, (hB p).2]
    calc
      ((D : ℚ) * p.val.1)^3 + ((D : ℚ) * p.val.2)^3 =
          (D : ℚ)^3 * (p.val.1^3 + p.val.2^3) := by ring
      _ = 19 * (D : ℚ)^3 := by rw [(hs p.val p.property).2.2]; ring
  let target : Finset (ℕ × ℕ) := (Finset.HasAntidiagonal.antidiagonal (19*D^3)).filter
    (fun p => p.1 ∈ positiveCubes ∧ p.2 ∈ positiveCubes)
  let f : s → ℕ × ℕ := fun p => ((A p)^3, (B p)^3)
  have hfmem (p : s) : f p ∈ target := by
    dsimp [f, target]
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨hsum p, ⟨A p, (hA p).1, rfl⟩, ⟨B p, (hB p).1, rfl⟩⟩
  have hfinj : Function.Injective f := by
    intro p q he
    have hpowA : (A p)^3 = (A q)^3 := congrArg Prod.fst he
    have hpowB : (B p)^3 = (B q)^3 := congrArg Prod.snd he
    have heA : A p = A q := Nat.pow_left_injective (by norm_num) hpowA
    have heB : B p = B q := Nat.pow_left_injective (by norm_num) hpowB
    apply Subtype.ext
    apply Prod.ext
    · apply mul_left_cancel₀ hDne
      calc
        (D : ℚ) * p.val.1 = (A p : ℚ) := (hA p).2.symm
        _ = (A q : ℚ) := by rw [heA]
        _ = (D : ℚ) * q.val.1 := (hA q).2
    · apply mul_left_cancel₀ hDne
      calc
        (D : ℚ) * p.val.2 = (B p : ℚ) := (hB p).2.symm
        _ = (B q : ℚ) := by rw [heB]
        _ = (D : ℚ) * q.val.2 := (hB q).2
  have hcard : s.card ≤ target.card := by
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset s)) (t := target) f
      (by intro p _; exact hfmem p)
      (by intro p _ q _ he; exact hfinj he)
    simpa only [Finset.card_univ, Fintype.card_coe] using h
  simpa only [target, ← sumRep_def] using hcard

/-- A small concrete check: three unordered, hence six ordered, positive
representations of `19 * 210^3`. -/
theorem six_positive_representations : 6 ≤ sumRep positiveCubes 175959000 := by
  classical
  rw [sumRep_def]
  let t : Finset (ℕ × ℕ) := {
    ((70 : ℕ)^3, (560 : ℕ)^3), ((560 : ℕ)^3, (70 : ℕ)^3),
    ((198 : ℕ)^3, (552 : ℕ)^3), ((552 : ℕ)^3, (198 : ℕ)^3),
    ((315 : ℕ)^3, (525 : ℕ)^3), ((525 : ℕ)^3, (315 : ℕ)^3)}
  have ht : t.card = 6 := by dsimp [t]; decide
  have hmem (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hab : a^3+b^3 = 175959000) :
      (a^3, b^3) ∈ (Finset.HasAntidiagonal.antidiagonal 175959000).filter
        (fun p => p.1 ∈ positiveCubes ∧ p.2 ∈ positiveCubes) := by
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨hab, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  calc
    6 = t.card := ht.symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro p hp
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals apply hmem <;> norm_num

/-- All the witnesses can be taken with the same cube-free part 19. -/
theorem positive_representations_unbounded_fixed_part : ∀ N : ℕ, ∃ D : ℕ,
    0 < D ∧ N ≤ sumRep positiveCubes (19 * D^3) := by
  intro N
  obtain ⟨s, hs, hcard⟩ := infinite_positive_rational_points.exists_subset_card_eq N
  refine ⟨commonDen s, commonDen_pos s, ?_⟩
  rw [← hcard]
  apply clear_finite_family
  intro p hp
  exact hs hp

/-- Arbitrarily many ordered representations exist, even with both cube roots positive. -/
theorem positive_representations_unbounded : ∀ N : ℕ, ∃ n : ℕ,
    N ≤ sumRep positiveCubes n := by
  intro N
  obtain ⟨D, _, hD⟩ := positive_representations_unbounded_fixed_part N
  exact ⟨19*D^3, hD⟩

/-- The sequence in Erdős 829 is unbounded. This does not decide whether it
has a polylogarithmic bound for some positive exponent. -/
theorem representations_unbounded : ∀ N : ℕ, ∃ n : ℕ,
    N ≤ sumRep Erdos829.cubes n := by
  intro N
  obtain ⟨n, hn⟩ := positive_representations_unbounded N
  exact ⟨n, hn.trans (positive_reps_le n)⟩

/-- Scaling positive roots by a positive integer injects ordered representations. -/
lemma scale_positive_reps (n t : ℕ) (ht : t ≠ 0) :
    sumRep positiveCubes n ≤ sumRep positiveCubes (n * t^3) := by
  classical
  simp only [sumRep_def]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 * t^3, p.2 * t^3))
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rcases hp with ⟨hs, ⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
    have htpos : 0 < t := Nat.pos_of_ne_zero ht
    refine ⟨?_, ⟨a*t, Nat.mul_pos ha htpos, ?_⟩, ⟨b*t, Nat.mul_pos hb htpos, ?_⟩⟩
    · rw [← add_mul, hs]
    · rw [mul_pow, hea]
    · rw [mul_pow, heb]
  · intro p hp q hq heq
    change (p.1 * t^3, p.2 * t^3) = (q.1 * t^3, q.2 * t^3) at heq
    apply Prod.ext
    · exact Nat.mul_right_cancel (pow_pos (Nat.pos_of_ne_zero ht) 3) (congrArg Prod.fst heq)
    · exact Nat.mul_right_cancel (pow_pos (Nat.pos_of_ne_zero ht) 3) (congrArg Prod.snd heq)

/-- Even within the fixed cubic class of 19, high counts occur for arbitrarily
large denominators. -/
theorem positive_fixed_part_atTop (M N : ℕ) :
    ∃ D : ℕ, M ≤ D ∧ 0 < D ∧ N ≤ sumRep positiveCubes (19*D^3) := by
  obtain ⟨D, hDpos, hD⟩ := positive_representations_unbounded_fixed_part N
  let t := M+1
  have htpos : 0 < t := by dsimp [t]; omega
  have ht : t ≠ 0 := ne_of_gt htpos
  refine ⟨D*t, ?_, Nat.mul_pos hDpos htpos, ?_⟩
  · calc
      M ≤ t := by dsimp [t]; omega
      _ ≤ D*t := Nat.le_mul_of_pos_left _ hDpos
  · have hs := hD.trans (scale_positive_reps (19*D^3) t ht)
    have he : (19*D^3)*t^3 = 19*(D*t)^3 := by rw [mul_pow]; ring
    rwa [he] at hs

/-- Large representation counts occur arbitrarily far out, not merely in a finite prefix. -/
theorem positive_representations_unbounded_atTop (M N : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ N ≤ sumRep positiveCubes n := by
  obtain ⟨D, hDM, _, hD⟩ := positive_fixed_part_atTop M N
  refine ⟨19*D^3, ?_, hD⟩
  calc
    M ≤ D := hDM
    _ ≤ D^3 := Nat.le_pow (by norm_num)
    _ ≤ 19*D^3 := Nat.le_mul_of_pos_left _ (by norm_num)

theorem representations_unbounded_atTop (M N : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ N ≤ sumRep Erdos829.cubes n := by
  obtain ⟨n, hn, hN⟩ := positive_representations_unbounded_atTop M N
  exact ⟨n, hn, hN.trans (positive_reps_le n)⟩

/-- The `C = 0` case of the proposed logarithmic bound is false. -/
theorem exponent_zero_not_bigO :
    ¬ ((fun n : ℕ => (sumRep Erdos829.cubes n : ℝ)) =O[atTop]
       (fun n : ℕ => (Real.log n)^(0 : ℕ))) := by
  intro h
  have hb : ∃ K : ℝ, ∀ n : ℕ, (sumRep Erdos829.cubes n : ℝ) ≤ K := by
    simpa only [pow_zero, isBigO_one_nat_atTop_iff, Real.norm_natCast] using h
  obtain ⟨K, hK⟩ := hb
  obtain ⟨N, hN⟩ := exists_nat_gt K
  obtain ⟨n, hn⟩ := representations_unbounded (N+1)
  have hcast : (N : ℝ) + 1 ≤ (sumRep Erdos829.cubes n : ℝ) := by exact_mod_cast hn
  linarith [hK n]

/-- If an exponent works in the original existential, it must be positive. -/
theorem successful_exponent_pos (C : ℕ)
    (h : (fun n : ℕ => (sumRep Erdos829.cubes n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n)^C)) : 0 < C := by
  by_contra hn
  have hC : C = 0 := by omega
  subst C
  exact exponent_zero_not_bigO h


end CubeUnbounded829
