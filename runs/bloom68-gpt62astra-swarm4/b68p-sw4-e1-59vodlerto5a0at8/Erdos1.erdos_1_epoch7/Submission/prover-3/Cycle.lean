import FormalConjecturesUtil

/-! A cycle of odd length, with one possibly nonintegral input coordinate. -/
namespace ErdosSplit
open Finset

private lemma pair_sum (x : ℕ → ℚ) (r : ℕ)
    (h : ∀ i, i + 1 < 2*r → x i ≠ 0 → x (i+1) = -x i) :
    (∑ i ∈ range (2*r), x i) = 0 ∨
      (0 < r ∧ (∑ i ∈ range (2*r), x i) = x (2*r-1)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp := ih (fun i hi => h i (by omega))
    rw [show 2*(r+1) = (2*r + 1) + 1 by omega, sum_range_succ, sum_range_succ]
    by_cases he : x (2*r) = 0
    · have hs : (∑ i ∈ range (2*r), x i) = 0 := by
        rcases hp with h0 | ⟨hr, hl⟩
        · exact h0
        · rw [hl]
          by_contra hn
          have hc := h (2*r-1) (by omega) hn
          rw [show 2*r-1+1=2*r by omega, he] at hc
          exact hn (by linarith)
      right
      exact ⟨by omega, by simp [hs, he]⟩
    · have ho := h (2*r) (by omega) he
      rcases hp with h0 | ⟨hr, hl⟩
      · left; simp [h0, ho]
      · by_cases hn : x (2*r-1) = 0
        · left; simp [hl, hn, ho]
        · right
          have hprev := h (2*r-1) (by omega) hn
          rw [show 2*r-1+1=2*r by omega] at hprev
          exact ⟨by omega, by simp [hl, hprev]⟩

private lemma alternating_pair (x : ℕ → ℚ) (r : ℕ) (hr : 0 < r) (h0 : x 0 ≠ 0)
    (h : ∀ i, i + 1 < 2*r → x i ≠ 0 → x (i+1) = -x i) : x (2*r-1) = -x 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact h 0 (by decide) h0
    | succ r =>
      have hp := ih (by omega) (fun i hi => h i (by omega))
      have hn : x (2*(r+1)-1) ≠ 0 := by rw [hp]; exact neg_ne_zero.mpr h0
      have he := h (2*(r+1)-1) (by omega) hn
      rw [show 2*(r+1)-1+1=2*(r+1) by omega, hp, neg_neg] at he
      have ho := h (2*(r+1)) (by omega) (he.trans_ne h0)
      rw [show 2*(r+1+1)-1=2*(r+1)+1 by omega, ho, he]

/-- If every coordinate but the last is integral, the odd cycle maps the interior
of the output unit cube back inside the open unit slab for the sum. Its zero-sum
slice contains only the origin. -/
theorem cycle_small {r : ℕ} (u : Fin (2*r+1) → ℚ)
    (hz : ∀ i : Fin (2*r), ∃ k : ℤ, u i.castSucc = k)
    (hu : ∀ i, |u i + (1/2:ℚ) * u (finRotate (2*r+1) i)| < 1) :
    |∑ i, u i| < 1 ∧ ((∑ i, u i) = 0 → u = 0) := by
  classical
  have hmax : ∀ i, |u i| < 2 := by
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => |u i|) Finset.univ_nonempty
    have hd := abs_sub (u j + 1/2 * u (finRotate _ j)) (1/2 * u (finRotate _ j))
    rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (by norm_num : (0:ℚ) ≤ 1/2)] at hd
    intro i
    exact lt_of_le_of_lt (hj i (by simp)) (by linarith [hu j, hj (finRotate _ j) (by simp)])
  by_cases hr : r = 0
  · subst r
    simp at *
    constructor
    · have hh := abs_lt.mp hu
      rw [abs_lt]
      constructor <;> linarith
    · intro h; ext i; fin_cases i; exact h
  have hl : 0 < 2*r := by omega
  let x : ℕ → ℚ := fun n => if hn : n < 2*r+1 then u ⟨n,hn⟩ else 0
  have hx (i : Fin (2*r+1)) : x i = u i := by simp only [x, dif_pos i.isLt]
  have hin (i) (hi : i < 2*r) : x i = -1 ∨ x i = 0 ∨ x i = 1 := by
    obtain ⟨k,hk⟩ := hz ⟨i,hi⟩
    have hv : x i = (k:ℚ) := (hx (Fin.castSucc ⟨i,hi⟩)).trans hk
    have ha := hmax (Fin.castSucc ⟨i,hi⟩)
    rw [hk, abs_lt] at ha
    have hk1 : (-2:ℤ) < k := by exact_mod_cast ha.1
    have hk2 : k < (2:ℤ) := by exact_mod_cast ha.2
    rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with hk'|hk'|hk' <;> simp [hv,hk']
  have hcon (i) (hi : i < 2*r) : |x i + 1/2 * x (i+1)| < 1 := by
    simpa only [x, dif_pos (show i < 2*r+1 by omega), dif_pos (show i+1 < 2*r+1 by omega),
      finRotate_of_lt hi] using hu ⟨i, by omega⟩
  have hlast : |x (2*r) + 1/2 * x 0| < 1 := by
    simpa only [x, dif_pos (Nat.lt_succ_self _), dif_pos (Nat.zero_lt_succ _), finRotate_last']
      using hu ⟨2*r, by omega⟩
  have hstep : ∀ i, i+1 < 2*r → x i ≠ 0 → x (i+1) = -x i := by
    intro i hi hn
    have hh := abs_lt.mp (hcon i (by omega))
    rcases hin i (by omega) with hv|hv|hv <;> rcases hin (i+1) hi with hw|hw|hw <;> first | contradiction | linarith
  have hs := pair_sum x r hstep
  have hp := abs_lt.mp (hcon (2*r-1) (by omega))
  rw [show 2*r-1+1=2*r by omega] at hp
  have hb : |x (2*r)| < 1 := by
    rcases hin 0 hl with hv|hv|hv
    · have ht := alternating_pair x r (by omega) (by rw [hv]; norm_num) hstep
      rw [abs_lt] at hlast ⊢
      constructor <;> linarith
    · simpa [hv] using hlast
    · have ht := alternating_pair x r (by omega) (by rw [hv]; norm_num) hstep
      rw [abs_lt] at hlast ⊢
      constructor <;> linarith
  have hsumeq : (∑ i, u i) = (∑ i ∈ range (2*r), x i) + x (2*r) := by
    rw [← Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl (fun i _ => (hx i).symm)
  rw [hsumeq]
  constructor
  · rcases hs with h|⟨_,h⟩
    · simpa [h] using hb
    · rw [h, abs_lt]; rw [abs_lt] at hb
      rcases hin (2*r-1) (by omega) with hv|hv|hv <;> constructor <;> linarith
  · intro hzero
    have he : x (2*r) = 0 := by
      rcases hs with h|⟨_,h⟩
      · linarith
      · rw [abs_lt] at hb
        rcases hin (2*r-1) (by omega) with hv|hv|hv <;> linarith
    have hback : ∀ i ≤ 2*r, x i = 0 := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self => exact he
      | of_succ j hj ih =>
        have h1 := hcon j hj
        rw [ih, mul_zero, add_zero, abs_lt] at h1
        rcases hin j hj with h|h|h <;> linarith
    ext i
    rw [← hx]
    exact hback i (by omega)

end ErdosSplit
