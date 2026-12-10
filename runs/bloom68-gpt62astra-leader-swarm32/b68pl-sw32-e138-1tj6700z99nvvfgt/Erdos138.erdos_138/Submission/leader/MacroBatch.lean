import FormalConjecturesUtil

/-! Counting short arithmetic samples in a long word. -/

namespace Erdos138.MacroBatch

open Finset

/-- Average over all starts: the sum of per-window lower bounds is bounded by
`D` times the total mass, since a given index participates in at most `D` windows. -/
theorem stride_count (k D u A : ℕ) (f : ℕ → ℕ) (hD : 0 < D)
    (h : ∀ a, a < k - D*u → D ≤ A * ∑ t ∈ range D, f (a+t*u)) :
    k-D*u ≤ A * ∑ t ∈ range k, f t := by
  by_cases h₀ : D*u ≤ k
  case neg => rw [Nat.sub_eq_zero_of_le (by omega : k ≤ D*u)]; exact Nat.zero_le _
  let N := k-D*u
  have he : ∀ t, t < D → (∑ a ∈ range N, f (a+t*u)) ≤ ∑ z ∈ range k, f z := by
    intro t ht
    have hNu : N + t*u ≤ k := by
      dsimp [N]
      have := Nat.mul_le_mul_right u ht.le
      omega
    have hr : ∑ a ∈ range N, f (a+t*u) ≤ ∑ z ∈ range (t*u+N), f z := by
      rw [Finset.sum_range_add]
      simpa only [add_comm] using Nat.le_add_left (∑ a ∈ range N, f (t*u+a)) _
    exact hr.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun z hz => mem_range.mpr (by have := mem_range.mp hz; omega)) (by simp))
  have hc : N*D ≤ D*(A*∑ z ∈ range k, f z) := calc
    N*D = ∑ _a ∈ range N, D := by simp
    _ ≤ ∑ a ∈ range N, A * ∑ t ∈ range D, f (a+t*u) := Finset.sum_le_sum fun a ha => h a (mem_range.mp ha)
    _ = A * ∑ t ∈ range D, ∑ a ∈ range N, f (a+t*u) := by rw [←mul_sum, sum_comm]
    _ ≤ A * ∑ _t ∈ range D, ∑ z ∈ range k, f z := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun t ht => he _ (mem_range.mp ht))
    _ = D*(A*∑ z ∈ range k, f z) := by simp; ring
  rw [Nat.mul_comm D _] at hc
  exact Nat.le_of_mul_le_mul_right hc hD

/-- Convenient indicator version with denominator `2*A`. -/
theorem stride_filter (k D u A : ℕ) (f : ℕ → Bool) (hD : 0 < D) (hku : 2*(D*u) ≤ k)
    (h : ∀ a, a < k-D*u → D ≤ A * ((range D).filter fun t => f (a+t*u)).card) :
    k ≤ 2*A * ((range k).filter fun x => f x).card := by
  have hf (s : Finset ℕ) (g : ℕ → Bool) : (s.filter fun x => g x).card = ∑ a ∈ s, if g a then 1 else 0 := by
    rw [card_eq_sum_ones, sum_filter]
  simp only [hf] at h ⊢
  have hp := stride_count k D u A (fun a => if f a then 1 else 0) hD h
  rw [Nat.mul_assoc]; omega

/-- A cell of the uniform grid on `ℝ / ℤ`. -/
noncomputable def gridCell (Q : ℕ) (x : ℝ) : ℤ := ⌊(Q : ℝ) * x⌋ % (Q : ℤ)

@[simp] theorem gridCell_add_int (Q : ℕ) (x : ℝ) (z : ℤ) :
    gridCell Q (x + (z : ℝ)) = gridCell Q x := by
  dsimp [gridCell]; rw [mul_add]
  suffices h : (Q : ℝ)*z = ((z*(Q:ℤ):ℤ):ℝ) by
    rw [h, Int.floor_add_intCast, Int.add_mul_emod_self_right]
  push_cast; ring

/-- A sampled small-step orbit of length `D` hits distinct `Q`-grid cells,
provided its signed step in grid units lies between 1 and 2 in absolute value. -/
theorem injective_gridCell {Q D : ℕ} (hQD : 2*D ≤ Q) (α β : ℝ) (z : ℤ)
    (hlo : 1 ≤ |(Q:ℝ)*(β-(z:ℝ))|) (hhi : |(Q:ℝ)*(β-(z:ℝ))| ≤ 2) :
    Function.Injective (fun t : Fin D => gridCell Q (α + t.val*β)) := by
  let b := β - (z:ℝ)
  have he (t : Fin D) : gridCell Q (α+t.val*β) = ⌊(Q : ℝ)*α + t.val*((Q:ℝ)*b)⌋ % (Q:ℤ) := by
    have hh : α+t.val*β = (α + t.val*b) + (((t.val:ℤ)*z:ℤ):ℝ) := by dsimp [b]; push_cast; ring
    rw [hh, gridCell_add_int]; dsimp [gridCell]
    congr 2; ring
  suffices hall : ∀ i j : Fin D, i < j → gridCell Q (α+i.val*β) ≠ gridCell Q (α+j.val*β) by
    intro i j h; rcases lt_trichotomy i j with h'|h'|h'
    · exact False.elim (hall i j h' h)
    · exact h'
    · exact False.elim (hall j i h' h.symm)
  intro i j hij hx
  have hijN : i.val + 1 ≤ j.val := hij
  have hspan : j.val < D := j.isLt
  have hd : (j.val : ℝ) - (i.val : ℝ) ≥ 1 := by
    have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hijN
    linarith
  have hd' : (j.val : ℝ) - (i.val : ℝ) < D := by
    have hh : (j.val:ℝ) < D := by exact_mod_cast hspan
    have hi : 0 ≤ (i.val:ℝ) := by positivity
    linarith
  have hDQ : (2 : ℝ)*D ≤ Q := by exact_mod_cast hQD
  let x := (Q : ℝ)*α + i.val*((Q:ℝ)*b)
  let y := (Q : ℝ)*α + j.val*((Q:ℝ)*b)
  have hdiff : y-x = ((j.val:ℝ)-i.val)*((Q:ℝ)*b) := by dsimp [x,y]; ring
  have Qpos : 0 < Q := by have := j.isLt; omega
  have hmod : (⌊x⌋ : ℤ) ≡ ⌊y⌋ [ZMOD (Q : ℤ)] := by simpa [he, x,y,Int.ModEq] using hx
  have hdvd := (Int.modEq_iff_dvd).mp hmod
  obtain ⟨c,hc⟩ := hdvd
  have hzX := Int.floor_le x; have hzX' := Int.lt_floor_add_one x
  have hzY := Int.floor_le y; have hzY' := Int.lt_floor_add_one y
  change 1 ≤ |(Q:ℝ)*b| at hlo; change |(Q:ℝ)*b| ≤ 2 at hhi
  have hAbs : 1 ≤ |y-x| ∧ |y-x| < Q := by
    rw [hdiff,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (j.val:ℝ)-i.val)]
    constructor
    · exact one_le_mul_of_one_le_of_one_le hd hlo
    · calc ((j.val:ℝ)-i.val)*|(Q:ℝ)*b| ≤ ((j.val:ℝ)-i.val)*2 := mul_le_mul_of_nonneg_left hhi (by linarith)
           _ < (D:ℝ)*2 := by gcongr
           _ ≤ Q := by linarith
  -- Need the slightly stronger span to control rounding end points.
  have hSpan' : 2*(j.val - i.val) < Q := by omega
  have hAbs' : |y-x| ≤ ((Q:ℕ):ℝ)-1 := by
    rw [hdiff,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (j.val:ℝ)-i.val)]
    calc ((j.val:ℝ)-i.val)*|(Q:ℝ)*b| ≤ ((j.val:ℝ)-i.val)*2 := mul_le_mul_of_nonneg_left hhi (by linarith)
         _ ≤ Q-1 := by
           have hn : (2:ℝ)*(j.val-i.val)+1 ≤ Q := by exact_mod_cast (show (2:ℤ)*(j.val-i.val)+1 ≤ Q by omega)
           linarith
  have hC' : |((⌊y⌋:ℤ):ℝ)-((⌊x⌋:ℤ):ℝ)| < Q := by rw [abs_lt]; have := abs_le.mp hAbs'; constructor <;> linarith
  have hC : |⌊y⌋ - ⌊x⌋| < (Q:ℤ) := by exact_mod_cast hC'
  have hZero : ⌊y⌋ - ⌊x⌋ = 0 := by
    by_contra hn
    have ha : (Q:ℤ) ≤ |⌊y⌋-⌊x⌋| := by
      rw [hc,abs_mul,abs_of_nonneg (by exact_mod_cast Qpos.le : (0:ℤ) ≤ Q)]
      have : c ≠ 0 := by intro h; simp [h] at hc; omega
      have : 1 ≤ |c| := by have := abs_pos.mpr this; omega
      nlinarith [show (0:ℤ) ≤ Q by positivity]
    omega
  have hf : ((⌊y⌋:ℤ):ℝ) = ((⌊x⌋:ℤ):ℝ) := by exact_mod_cast (show ⌊y⌋ = ⌊x⌋ by omega)
  have hbad : |y-x| < 1 := by rw [abs_lt]; constructor <;> linarith
  linarith [hAbs.1]

end Erdos138.MacroBatch
