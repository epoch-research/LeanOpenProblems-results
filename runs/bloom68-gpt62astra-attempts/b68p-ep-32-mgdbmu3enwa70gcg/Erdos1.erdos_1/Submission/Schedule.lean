import Submission.FlowDefs

/-! An adjacent walk sweeping the interior of `[-d,d]`. The walk is built
by prepending sites: this is the order in which the potential is updated. -/
namespace Erdos1Flow

/-- In addition to validity, remember the unique odd site. -/
private def Ready (d a : ℤ) (vs : List ℤ) : Prop :=
  Valid d vs ∧ ∀ x, pot d vs x % 2 = if x = a then 1 else 0

private theorem ready_cons {d v : ℤ} {vs : List ℤ} (h : Valid d vs)
    (hs : (pot d vs (v + 1) + pot d vs (v - 1)) % 2 = 1) :
    Ready d v (v :: vs) := by
  refine ⟨⟨?_, h⟩, ?_⟩
  · unfold bias
    refine ⟨(pot d vs (v + 1) - pot d vs (v - 1)) / 2, ?_⟩
    omega
  · intro x
    by_cases hx : x = v
    · subst x; simpa [pot] using hs
    · simp [pot, hx]

private theorem ready_neighbor {d a v : ℤ} {vs : List ℤ} (h : Ready d a vs)
    (hadj : v + 1 = a ∨ v - 1 = a) : Ready d v (v :: vs) := by
  apply ready_cons h.1
  have hp := h.2 (v + 1)
  have hm := h.2 (v - 1)
  rcases hadj with he | he
  · rw [if_pos he] at hp
    rw [if_neg (by omega)] at hm
    omega
  · rw [if_pos he] at hm
    rw [if_neg (by omega)] at hp
    omega

private theorem ready_seed (d : ℤ) (hd : 2 ≤ d) : Ready d (1 - d) [1 - d] := by
  apply ready_cons (vs := []) (by trivial)
  have hp : |1 - d + 1| ≠ d := by rw [abs_of_nonpos (by omega)]; omega
  have hm : |1 - d - 1| = d := by rw [abs_of_nonpos (by omega)]; omega
  norm_num only [pot, if_neg hp, if_pos hm]

/-- Sites prepended while moving `n` times in direction `s` from `a`. -/
private def leg (a s : ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => (a + ((n + 1 : ℕ) : ℤ) * s) :: leg a s n

private theorem mem_leg {a s x : ℤ} {n : ℕ} :
    x ∈ leg a s n ↔ ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ x = a + (k : ℤ) * s := by
  induction n with
  | zero => simp [leg]
  | succ n ih =>
    rw [leg, List.mem_cons, ih]
    constructor
    · rintro (hx | ⟨k, hk, hkn, hx⟩)
      · exact ⟨n + 1, by omega, le_rfl, hx⟩
      · exact ⟨k, hk, by omega, hx⟩
    · rintro ⟨k, hk, hkn, hx⟩
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · exact Or.inl hx
      · exact Or.inr ⟨k, hk, by omega, hx⟩

private theorem ready_leg {d a s : ℤ} {vs : List ℤ} (hs : s = 1 ∨ s = -1)
    (h : Ready d a vs) (n : ℕ) : Ready d (a + (n : ℤ) * s) (leg a s n ++ vs) := by
  induction n with
  | zero => simpa [leg] using h
  | succ n ih =>
    apply ready_neighbor ih
    rcases hs with rfl | rfl
    · right; push_cast; ring
    · left; push_cast; ring

private def width (d : ℤ) : ℕ := (2 * d - 2).toNat

private theorem width_cast {d : ℤ} (hd : 2 ≤ d) : (width d : ℤ) = 2 * d - 2 := by
  unfold width; omega

private def sweep (d : ℤ) : List ℤ :=
  leg (d - 1) (-1) (width d) ++ leg (1 - d) 1 (width d)

private theorem sweep_ready {d : ℤ} (hd : 2 ≤ d) {vs : List ℤ}
    (h : Ready d (1 - d) vs) : Ready d (1 - d) (sweep d ++ vs) := by
  have hup := ready_leg (Or.inl rfl : (1 : ℤ) = 1 ∨ 1 = -1) h (width d)
  have he : 1 - d + (width d : ℤ) * 1 = d - 1 := by rw [width_cast hd]; ring
  rw [he] at hup
  have hdown := ready_leg (Or.inr rfl : (-1 : ℤ) = 1 ∨ -1 = -1) hup (width d)
  have he' : d - 1 + (width d : ℤ) * (-1) = 1 - d := by rw [width_cast hd]; ring
  simpa only [sweep, List.append_assoc, he'] using hdown

private theorem sweep_sites {d x : ℤ} (hd : 2 ≤ d) :
    x ∈ sweep d ↔ -d < x ∧ x < d := by
  rw [sweep, List.mem_append, mem_leg, mem_leg]
  have hw := width_cast hd
  constructor
  · rintro (⟨k, hk, hkn, rfl⟩ | ⟨k, hk, hkn, rfl⟩) <;> simp only [mul_neg, mul_one] <;> omega
  · rintro ⟨hl, hr⟩
    by_cases hx : x = 1 - d
    · left
      refine ⟨width d, by omega, le_rfl, ?_⟩
      rw [hw, hx]; ring
    · right
      refine ⟨(x - (1 - d)).toNat, by omega, by omega, ?_⟩
      simp only [mul_one]; omega

private def runs (d : ℤ) : ℕ → List ℤ
  | 0 => [1 - d]
  | n + 1 => sweep d ++ runs d n

private theorem runs_ready (d : ℤ) (hd : 2 ≤ d) (n : ℕ) : Ready d (1 - d) (runs d n) := by
  induction n with
  | zero => exact ready_seed d hd
  | succ n ih => exact sweep_ready hd ih

private theorem runs_interior {d x : ℤ} (hd : 2 ≤ d) {n : ℕ} (hx : x ∈ runs d n) :
    -d < x ∧ x < d := by
  induction n with
  | zero => simp only [runs, List.mem_singleton] at hx; omega
  | succ n ih =>
    rcases List.mem_append.mp hx with hs | ht
    · exact (sweep_sites hd).mp hs
    · exact ih ht

/-- The quadratic upper bound, with the dyadic denominator cleared. -/
private def Below (d T c : ℤ) (vs : List ℤ) (x : ℤ) : Prop :=
  T * pot d vs x ≤ (c + d ^ 2 - x ^ 2) * (2 : ℤ) ^ vs.length

private def OnBand (d T c : ℤ) (vs : List ℤ) : Prop :=
  ∀ x, -d ≤ x → x ≤ d → Below d T c vs x

private theorem below_mono {d T c c' x : ℤ} {vs : List ℤ}
    (h : Below d T c vs x) (hc : c ≤ c') : Below d T c' vs x := by
  unfold Below at *
  exact h.trans (mul_le_mul_of_nonneg_right (by omega) (by positivity))

/-- Averaging the two neighboring values of the quadratic costs exactly one
unit of intercept. -/
private theorem below_update {d T c v : ℤ} {vs : List ℤ}
    (hp : Below d T c vs (v + 1)) (hm : Below d T c vs (v - 1)) :
    Below d T (c - 1) (v :: vs) v := by
  unfold Below at *
  simp only [pot, if_true, List.length_cons, pow_succ (2 : ℤ)]
  linear_combination hp + hm

private theorem below_unmoved {d T c v x : ℤ} {vs : List ℤ} (hx : x ≠ v)
    (h : Below d T c vs x) : Below d T c (v :: vs) x := by
  unfold Below at *
  simp only [pot, if_neg hx, List.length_cons, pow_succ (2 : ℤ)]
  linear_combination 2 * h

/-- During a pass the old bound holds everywhere, and the better bound holds
at every site that has been updated at least once. -/
private theorem below_pass {d T c : ℤ} {vs : List ℤ} (bs : List ℤ)
    (hb : ∀ v ∈ bs, -d < v ∧ v < d) (h : OnBand d T c vs) :
    OnBand d T c (bs ++ vs) ∧ ∀ x ∈ bs, Below d T (c - 1) (bs ++ vs) x := by
  induction bs with
  | nil => exact ⟨h, by simp⟩
  | cons v bs ih =>
    obtain ⟨hall, hseen⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    obtain ⟨hvl, hvr⟩ := hb v (by simp)
    have hv : Below d T (c - 1) (v :: (bs ++ vs)) v :=
      below_update (hall _ (by omega) (by omega)) (hall _ (by omega) (by omega))
    constructor
    · intro x hxl hxr
      by_cases he : x = v
      · subst x; exact below_mono hv (by omega)
      · exact below_unmoved he (hall x hxl hxr)
    · intro x hx
      by_cases he : x = v
      · subst x; exact hv
      · exact below_unmoved he (hseen x ((List.mem_cons.mp hx).resolve_left he))

private theorem pot_boundary {d x : ℤ} {vs : List ℤ} (hn : x ∉ vs) (hx : |x| = d) :
    pot d vs x = 0 := by
  induction vs with
  | nil => simp [pot, hx]
  | cons v vs ih =>
    simp only [List.mem_cons, not_or] at hn
    simp [pot, hn.1, ih hn.2]

private theorem below_initial {d T : ℤ} (hT : 0 ≤ T) : OnBand d T T [] := by
  intro x hl hr
  have hq : 0 ≤ d ^ 2 - x ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ d + x by omega) (show 0 ≤ d - x by omega)]
  unfold Below
  simp only [pot, List.length_nil, pow_zero, mul_one]
  split <;> linarith

private theorem runs_bound {d T : ℤ} (hd : 2 ≤ d) (n : ℕ) (hn : (n : ℤ) ≤ T) :
    OnBand d T (T - (n : ℤ)) (runs d n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, runs]
    have hseed : ∀ v ∈ [1 - d], -d < v ∧ v < d := by
      intro v hv; simp only [List.mem_singleton] at hv; omega
    exact (below_pass [1 - d] hseed (below_initial (T := T) (by omega))).1
  | succ n ih =>
    have hpass := (below_pass (sweep d) (fun _ hx => (sweep_sites hd).mp hx)
      (ih (by omega))).2
    intro x hl hr
    by_cases hx : -d < x ∧ x < d
    · have hc : T - ((n + 1 : ℕ) : ℤ) = T - (n : ℤ) - 1 := by push_cast; ring
      rw [hc]; exact hpass x ((sweep_sites hd).mpr hx)
    · have he : x = -d ∨ x = d := by omega
      have ha : |x| = d := by
        rcases he with he | he <;> rw [he] <;> simp [abs_of_nonneg (by omega : 0 ≤ d)]
      have hsq : x ^ 2 = d ^ 2 := by rcases he with he | he <;> simp [he]
      have hnmem : x ∉ runs d (n + 1) := fun hm => hx (runs_interior hd hm)
      unfold Below
      rw [pot_boundary hnmem ha, hsq, mul_zero]
      exact mul_nonneg (by omega) (by positivity)

theorem exists_schedule (d : ℤ) (hd : 2 ≤ d) :
    ∃ vs : List ℤ, Valid d vs ∧ 2 * pot d vs 1 ≤ (2 : ℤ) ^ vs.length := by
  let T : ℤ := 2 * d ^ 2
  let n : ℕ := T.toNat
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hn : (n : ℤ) = T := by dsimp only [n]; omega
  refine ⟨runs d n, (runs_ready d hd n).1, ?_⟩
  have hb := runs_bound hd n hn.le 1 (by omega) (by omega)
  unfold Below at hb
  rw [hn, sub_self, zero_add] at hb
  dsimp only [T] at hb
  have hd0 : 0 < d := by omega
  have hpow : 0 ≤ (2 : ℤ) ^ (runs d n).length := by positivity
  apply le_of_mul_le_mul_left (a := d ^ 2) ?_ (by positivity)
  linarith only [hb, hpow]

end Erdos1Flow
