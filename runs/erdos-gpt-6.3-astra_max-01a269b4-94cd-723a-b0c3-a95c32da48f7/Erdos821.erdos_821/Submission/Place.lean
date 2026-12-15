import Submission.Layout

/-! Geometric placement of the prime blocks and the stopping rule for their total size. -/
namespace E821
open Finset Real

private lemma place_mono (A D : ℕ) : Monotone (place A D) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [place]
  exact Nat.le_add_right _ _

private lemma botSum_succ (A D i : ℕ) :
    botSum A D (i+1) = botSum A D i + 4*place A D i := by
  unfold botSum
  rw [sum_range_succ]

private lemma scaled_div_le (x : ℕ) {d D : ℕ} (hd : d ≤ D) : d * (x / D) ≤ x :=
  (Nat.mul_le_mul_right _ hd).trans (Nat.mul_div_le x D)

/-- Charge the growth to the lower endpoints, at any rate up to `D`. -/
private lemma place_bound (A D i : ℕ) {d : ℕ} (hd : d ≤ D) :
    d * (4*place A D i) ≤ d * (4*(1100*A)) + botSum A D i := by
  induction i with
  | zero => simp [botSum, place]
  | succ i ih =>
    rw [botSum_succ, place, mul_add, mul_add, ← add_assoc]
    refine Nat.add_le_add ih ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left 4 (scaled_div_le _ hd)

private lemma place_step (A D i : ℕ) (hD : 10 ≤ D) :
    10*place A D (i+1) ≤ 11*place A D i := by
  rw [place]
  have := scaled_div_le (place A D i) hD
  omega

private lemma place_cover (A D i : ℕ) (hD : 10 ≤ D) :
    4*place A D (i+1) ≤ 8000*A + botSum A D i := by
  have hb := place_bound A D i hD
  have hs := place_step A D i hD
  omega

/-- Each of the next `k` increments is at least the first one. -/
private lemma place_advance (A D i k : ℕ) :
    place A D i + k * (place A D i / D) ≤ place A D (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ i k, place, Nat.succ_mul, ← add_assoc]
    exact Nat.add_le_add ih (Nat.div_le_div_right (place_mono A D (Nat.le_add_right i k)))

private lemma place_double (A D i : ℕ) (hD : 0 < D) (h0 : 4*D ≤ 1100*A) :
    2*place A D i ≤ place A D (i+2*D) := by
  have hv := place_mono A D (Nat.zero_le i)
  rw [place] at hv
  have hdiv := Nat.lt_mul_div_succ (place A D i) hD
  rw [mul_add, mul_one] at hdiv
  refine le_trans ?_ (place_advance A D i (2*D))
  rw [mul_assoc]
  omega

private lemma place_pow (A D n : ℕ) (hD : 0 < D) (h0 : 4*D ≤ 1100*A) :
    2^n ≤ place A D (2*D*n) := by
  induction n with
  | zero => simp only [pow_zero, mul_zero, place]; omega
  | succ n ih =>
    rw [pow_succ', Nat.mul_succ]
    exact (Nat.mul_le_mul_left 2 ih).trans (place_double A D _ hD h0)

/-- Retain both sides of the first crossing, so that the previous sum bounds the overshoot. -/
private lemma first_crossing (f : ℕ → ℕ) {T N : ℕ} (h0 : f 0 < T) (hN : T ≤ f N) :
    ∃ i, i+1 ≤ N ∧ f i < T ∧ T ≤ f (i+1) := by
  have hex : ∃ m, T ≤ f m := ⟨N, hN⟩
  have hm := Nat.find_spec hex
  have hle := Nat.find_min' hex hN
  have hz : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hm
    exact h0.not_ge hm
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hp := Nat.find_min hex (show i < Nat.find hex by omega)
  rw [hi] at hm hle
  exact ⟨i, hle, Nat.not_le.mp hp, hm⟩

private lemma lower_targets {r E b : ℕ} (hr : 10 ≤ r) (h : E*(2*r-1) ≤ b*(2*r)) :
    E ≤ b*2 ∧ E*(r-1) ≤ b*r := by
  constructor
  · refine Nat.le_of_mul_le_mul_right ?_ (show 0 < r by omega)
    rw [mul_assoc b]
    exact (Nat.mul_le_mul_left E (by omega : r ≤ 2*r-1)).trans h
  · have h' := (Nat.mul_le_mul_left E (show 2*(r-1) ≤ 2*r-1 by omega)).trans h
    rw [mul_left_comm E, mul_left_comm b] at h'
    omega

private lemma place_last (A E r i : ℕ) (hr : 10 ≤ r) (hs : (1000*r)*(4*(1100*A)) ≤ E)
    (hb : botSum A (1000*r) i ≤ E) : 4*place A (1000*r) (i+1)*(100*r) ≤ E := by
  have h := (place_bound A (1000*r) i le_rfl).trans (Nat.add_le_add hs hb)
  have hstep := Nat.mul_le_mul_right r (place_step A (1000*r) i (by omega))
  linarith only [h, hstep, Nat.zero_le E]

private lemma topSum_le (A D i : ℕ) :
    topSum A D (i+1) ≤ botSum A D i + 2*(4*place A D (i+1)) := by
  have h : topSum A D (i+1) + 4*place A D 0 = botSum A D (i+1+1) :=
    (sum_range_succ' (fun j => 4*place A D j) (i+1)).symm
  rw [botSum_succ, botSum_succ] at h
  have hmono : place A D i ≤ place A D (i+1) := place_mono A D (Nat.le_succ i)
  omega

/-- Before the crossing there is still room for the two endpoint terms and the reserve. -/
private lemma place_room (A D E r i : ℕ) (hr : 10 ≤ r)
    (hp : botSum A D i*(2*r) < E*(2*r-1)) (hw : 4*place A D (i+1)*(100*r) ≤ E) :
    topSum A D (i+1) + E/(10000*r)*20 ≤ E := by
  rw [Nat.mul_sub, mul_one] at hp
  have hh : botSum A D i*(2*r) + E ≤ E*(2*r) := by omega
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < 2*r)
  linarith only [Nat.mul_le_mul_right (2*r) (topSum_le A D i), hh,
    Nat.div_mul_le_self E (10000*r), hw, Nat.zero_le E]

/-- Stop when the lower endpoints first reach the fraction `(2*r-1)/(2*r)` of `E`. -/
theorem layout_exists (A r l : ℕ) (hr : 10 ≤ r) (hl : 1 ≤ l) (h0 : 4*(1000*r) ≤ 1100*A)
    (hs : (1000*r)*(4*(1100*A)) ≤ (2^l)^200) :
    ∃ m ≤ 401*(1000*r)*l, Layout A ((2^l)^200) (1000*r) r m := by
  let D := 1000*r
  let E := (2^l)^200
  let N := 2*D*(l*200)
  have hD : 10 ≤ D := by unfold D; omega
  have hd : 0 < D := by omega
  have hN : E ≤ botSum A D (N+1) := by
    have hv : E ≤ place A D N := by
      unfold E N
      rw [← pow_mul]
      exact place_pow A D _ hd h0
    rw [botSum_succ]
    omega
  have hstart : botSum A D 0*(2*r) < E*(2*r-1) := by
    simp only [botSum, range_zero, sum_empty, zero_mul]
    exact Nat.mul_pos (by unfold E; positivity) (by omega)
  obtain ⟨i, hi, hp, hm⟩ := first_crossing (fun m => botSum A D m*(2*r)) (N := N+1)
    hstart (Nat.mul_le_mul hN (Nat.sub_le _ 1))
  have hb : botSum A D i ≤ E :=
    (Nat.lt_of_mul_lt_mul_right (hp.trans_le (Nat.mul_le_mul_left E (Nat.sub_le _ 1)))).le
  have hw := place_last A E r i hr hs hb
  obtain ⟨hbig, hsize⟩ := lower_targets hr hm
  refine ⟨i+1, hi.trans ?_, fun j _ => place_cover A D j hD, hbig, hsize, ?_,
    place_room A D E r i hr hp hw⟩
  · change N+1 ≤ 401*D*l
    unfold N
    linarith only [Nat.mul_pos hd (show 0 < l from hl)]
  · intro j hj
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (place_mono A D hj))
      (show r ≤ 100*r by omega)).trans hw

end E821
