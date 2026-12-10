import Submission.Upper.MomCollisions

/-! Cauchy--Schwarz for return counts, log-convexity of the moments, and the
bound on proper splittings of a closed word. All estimates stay in `ℕ`. -/
namespace TuranLift.MomProof
open Finset

private def LC (s : ℕ → ℕ) : Prop := ∀ i, s (i+1)^2 ≤ s i * s (i+2)

/-- Adjacent ratios of a log-convex sequence are increasing, in cross-multiplied
form (so a graph with no edges causes no difficulty). -/
private theorem ratio_cross {s : ℕ → ℕ} (hs : LC s) (i j : ℕ) (hij : i ≤ j) :
    s (i+1) * s j ≤ s i * s (j+1) := by
  induction j, hij using Nat.le_induction with
  | base => exact (mul_comm ..).le
  | succ j hij ih =>
    by_cases e : s (j+1) = 0
    · simp [e]
    · refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero e)
      calc
        s (i+1) * s (j+1) * s (j+1) = s (i+1) * s (j+1)^2 := by rw [sq, mul_assoc]
        _ ≤ s (i+1) * (s j * s (j+2)) := Nat.mul_le_mul_left _ (hs j)
        _ = (s (i+1) * s j) * s (j+2) := by ac_rfl
        _ ≤ (s i * s (j+1)) * s (j+2) := Nat.mul_le_mul_right _ ih
        _ = (s i * s (j+2)) * s (j+1) := by ac_rfl

private theorem spread_ordered {s : ℕ → ℕ} (hs : LC s) (i j : ℕ) (hij : i+1 ≤ j) :
    s (i+1) * s j ≤ s 1 * s (i+j) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    calc
      _ ≤ s (i+1) * s (j+1) := ratio_cross hs (i+1) j (by omega)
      _ ≤ s 1 * s (i+(j+1)) := ih _ (by omega)
      _ = _ := by rw [show i+(j+1) = i.succ+j by omega]

private theorem spread {s : ℕ → ℕ} (hs : LC s) {i j h : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hij : i+j = h+1) : s i * s j ≤ s 1 * s h := by
  have aux (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (he : a+b = h+1) : s a * s b ≤ s 1 * s h := by
    cases a with
    | zero => omega
    | succ a => simpa only [show a+b = h by omega] using spread_ordered hs a b hab
  rcases le_total i j with hle | hle
  · exact aux _ _ hi hle hij
  · rw [mul_comm (s i) (s j)]; exact aux _ _ hj hle (by omega)

/-- A bound on the last adjacent ratio propagates all the way down. -/
private theorem ratio_down {s : ℕ → ℕ} (hs : LC s) (R h : ℕ) (htop : s (h+1) ≤ R * s h)
    (j : ℕ) (hj : j ≤ h) : s (j+1) ≤ R * s j := by
  induction h generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact htop
  | succ h ih =>
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact htop
    · apply ih ?_ j (by omega)
      by_cases e : s (h+1) = 0
      · simp [e]
      · refine Nat.le_of_mul_le_mul_right ?_ (Nat.pos_of_ne_zero e)
        calc
          s (h+1) * s (h+1) = s (h+1)^2 := (sq _).symm
          _ ≤ s h * s (h+2) := hs h
          _ ≤ s h * (R * s (h+1)) := Nat.mul_le_mul_left _ htop
          _ = R * s h * s (h+1) := by ac_rfl

variable {V : Type} [Fintype V] (G : SimpleGraph V)

private theorem return_cs (v : V) (a b : ℕ) :
    count G (a+b) v v ^ 2 ≤ diag G a v * diag G b v := by
  have e : count G (a+b) v v = ∑ y, count G a v y * count G b v y := by
    rw [count_add]; exact sum_congr rfl fun y _ => by rw [count_symm G b y v]
  rw [e, diag_sum, diag_sum]
  exact sum_mul_sq_le_sq_mul_sq ..

private theorem diag_lc (v : V) : LC (fun j => diag G j v) := by
  intro i
  change count G ((i+1)+(i+1)) v v ^ 2 ≤ _
  rw [show (i+1)+(i+1) = i+(i+2) by omega]
  exact return_cs G v i (i+2)

private theorem mom_lc : LC (mom G) := by
  intro i
  simp only [mom_sum]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    (fun v _ => diag_lc G v i)

/-- Bound the product of the two returns after a collision. Even splittings use
log-convexity; odd splittings interpolate between the adjacent even lengths. -/
private theorem return_product [DecidableRel G.Adj] (v : V) (a b h : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = (h+1)+(h+1)) :
    count G a v v * count G b v v ≤ G.degree v * diag G h v := by
  by_cases a1 : a = 1
  · simp [a1, count_one]
  by_cases b1 : b = 1
  · simp [b1, count_one]
  let s := fun j => diag G j v
  rw [← diag_one G v]
  change _ ≤ s 1 * s h
  have hs : LC s := diag_lc G v
  obtain ⟨i, ei⟩ := Nat.even_or_odd' a
  obtain ⟨j, ej⟩ := Nat.even_or_odd' b
  rcases ei with ei | ei <;> rcases ej with ej | ej
  · rw [show a = i+i by omega, show b = j+j by omega]
    exact spread hs (i:=i) (j:=j) (by omega) (by omega) (by omega)
  · omega
  · omega
  · have ea : count G a v v ^ 2 ≤ s i * s (i+1) := by
      rw [show a = i+(i+1) by omega]; exact return_cs G v i (i+1)
    have eb : count G b v v ^ 2 ≤ s j * s (j+1) := by
      rw [show b = j+(j+1) by omega]; exact return_cs G v j (j+1)
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = count G a v v ^ 2 * count G b v v ^ 2 := mul_pow ..
      _ ≤ (s i * s (i+1)) * (s j * s (j+1)) := Nat.mul_le_mul ea eb
      _ = (s i * s (j+1)) * (s (i+1) * s j) := by ac_rfl
      _ ≤ (s 1 * s h) * (s 1 * s h) := Nat.mul_le_mul
        (spread hs (by omega) (by omega) (by omega)) (spread hs (by omega) (by omega) (by omega))
      _ = _ := (sq _).symm

theorem bad_le [DecidableRel G.Adj] (h D : ℕ) (hd : ∀ v, G.degree v ≤ D) :
    bad G (h+1) ≤ ((h+1)+(h+1))^2 * (D * mom G h) := by
  apply bad_le_of_returns G _ _ (by omega)
  intro a b ha hb hab
  calc
    _ ≤ ∑ v, D * diag G h v := sum_le_sum fun v _ =>
      (return_product G v a b h ha hb hab).trans (Nat.mul_le_mul_right _ (hd v))
    _ = _ := by rw [mom_sum, mul_sum]

theorem mom_one_le [DecidableRel G.Adj] (D : ℕ) (hd : ∀ v, G.degree v ≤ D) :
    mom G 1 ≤ D * mom G 0 := by
  rw [mom_zero, mom_sum]
  calc
    _ ≤ ∑ _ : V, D := sum_le_sum fun v _ => (diag_one G v).le.trans (hd v)
    _ = _ := by simp [mul_comm]

theorem small_of_step (h C D : ℕ) (hC : 0 < C) (htop : mom G (h+1) ≤ (C*D) * mom G h) :
    SmallMom G (h+1) (C^(h+1)) D := by
  have bounds (j : ℕ) (hj : j ≤ h+1) : mom G j ≤ (C*D)^j * Fintype.card V := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ ≤ (C*D) * mom G j := ratio_down (mom_lc G) _ _ htop j (by omega)
        _ ≤ (C*D) * ((C*D)^j * Fintype.card V) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [pow_succ]; ac_rfl
  intro j hj
  calc
    _ ≤ (C*D)^j * Fintype.card V := bounds j hj
    _ = C^j * Fintype.card V * D^j := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC hj))

end TuranLift.MomProof
