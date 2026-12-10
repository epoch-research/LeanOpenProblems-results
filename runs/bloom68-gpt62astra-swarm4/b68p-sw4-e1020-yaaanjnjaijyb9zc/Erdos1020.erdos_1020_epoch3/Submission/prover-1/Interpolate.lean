import FormalConjecturesUtil

/-!
# Interpolating the clique and star bounds

`B m s d` counts the `d`-subsets of an `m`-set meeting `s` distinguished centers.
The lower layers of a profile are compared to the star by cross multiplication;
the top two-layer hypothesis then bounds the full profile by a weighted average
of the clique and star sizes. All products and sums are in `ℕ`.
-/

namespace Erdos1020.Interpolate

open Finset

/-- The size of the `s`-star on layer `d` of an `m`-set. -/
def B (m s d : ℕ) : ℕ := m.choose d - (m - s).choose d

@[simp] theorem B_zero (m s : ℕ) : B m s 0 = 0 := by simp [B]

/-- Every nonempty layer through rank `m` meets a nonempty set of centers. -/
theorem B_pos {m s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) (hdm : d ≤ m) : 0 < B m s d := by
  apply Nat.sub_pos_of_lt
  have hpas := Nat.choose_eq_choose_pred_add (n := m) (k := d) (by omega) hd
  have hpos := Nat.choose_pos (show d - 1 ≤ m - 1 by omega)
  have hle := Nat.choose_le_choose d (show m - s ≤ m - 1 by omega)
  omega

private theorem vandermonde (a b r : ℕ) :
    (∑ d ∈ range (r + 1), a.choose d * b.choose (r - d)) = (a + b).choose r := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Count just the sets meeting *exactly one* center by retaining terms `0, 1`
in Vandermonde and subtracting the center-free term `0`. -/
theorem one_hit_le_B {m s d : ℕ} (hd : 1 ≤ d) (hsm : s ≤ m) :
    s * (m - s).choose (d - 1) ≤ B m s d := by
  let g (i : ℕ) := s.choose i * (m - s).choose (d - i)
  have h : ∑ i ∈ range 2, g i ≤ m.choose d := calc
    _ ≤ ∑ i ∈ range (d + 1), g i := sum_le_sum_of_subset (range_mono (by omega))
    _ = m.choose d := (vandermonde s (m - s) d).trans (by rw [Nat.add_sub_of_le hsm])
  simp [g, sum_range_succ] at h
  unfold B
  omega

/-- Pascal's identity at `d*k` gives the exact ratio in row `d*k - 1`. -/
theorem choose_mul_pred {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (d * k - 1).choose d = (k - 1) * (d * k - 1).choose (d - 1) := by
  have hmul : (d * k).choose d = k * (d * k - 1).choose (d - 1) := by
    simpa only [Nat.mul_comm k d] using Nat.choose_mul_right (m := k) (n := d) (by omega)
  have hpas := Nat.choose_eq_choose_pred_add (n := d * k) (k := d) (Nat.mul_pos hd hk) hd
  rw [Nat.sub_mul, Nat.one_mul]
  omega

/-- The clique size on `d*k - 1` vertices is at most the count with one of `k-1`
centers and `d-1` of `d*k` other vertices. -/
theorem choose_le_one_hit {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (d * k - 1).choose d ≤ (k - 1) * (d * k).choose (d - 1) := by
  rw [choose_mul_pred hd hk]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le _ _))

/-- The number of noncenters in the prefix `r*k - 1`. -/
theorem prefix_sub_centers (r k : ℕ) : r * k - 1 - (k - 1) = (r - 1) * k := by
  rw [Nat.sub_mul, Nat.one_mul]
  by_cases h : k = 0
  · simp [h]
  · omega

/-- At ranks below `r`, at least `d*k` prefix vertices are noncenters. -/
theorem mul_le_prefix_sub_centers {d r : ℕ} (k : ℕ) (hdr : d < r) :
    d * k ≤ (r * k - 1) - (k - 1) := by
  rw [prefix_sub_centers]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Below rank `r`, the `d`-clique bound is at most the `d`-star bound in the prefix. -/
theorem choose_le_B {d r k : ℕ} (hd : 1 ≤ d) (hdr : d < r) (hk : 2 ≤ k) :
    (d * k - 1).choose d ≤ B (r * k - 1) (k - 1) d := by
  have hsm : k - 1 ≤ r * k - 1 := Nat.sub_le_sub_right (Nat.le_mul_of_pos_left k (by omega)) 1
  have hroom := mul_le_prefix_sub_centers k hdr
  calc
    _ ≤ (k - 1) * (d * k).choose (d - 1) := choose_le_one_hit hd (by omega)
    _ ≤ (k - 1) * ((r * k - 1) - (k - 1)).choose (d - 1) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ hroom)
    _ ≤ _ := one_hit_le_B hd hsm

/-- Vandermonde for the star: the centers are in the prefix, and the remaining
`r - d` vertices of an extension come from outside it. -/
theorem sum_B {m s r n : ℕ} (hsm : s ≤ m) (hmn : m ≤ n) :
    (∑ d ∈ range (r + 1), B m s d * (n - m).choose (r - d)) = B n s r := by
  simp only [B, Nat.sub_mul]
  rw [sum_tsub_distrib _ (fun d _ ↦ Nat.mul_le_mul_right ((n - m).choose (r - d))
    (Nat.choose_le_choose d (Nat.sub_le m s))), vandermonde, vandermonde,
    Nat.add_sub_of_le hmn, show m - s + (n - m) = n - s by omega]

private theorem cross_trans {a b c x y z : ℕ} (hy : 0 < y)
    (hab : a * y ≤ b * x) (hbc : b * z ≤ c * y) : a * z ≤ c * x := by
  apply Nat.le_of_mul_le_mul_right (c := y) _ hy
  calc
    a * z * y = a * y * z := by ac_rfl
    _ ≤ b * x * z := Nat.mul_le_mul_right _ hab
    _ = b * z * x := by ac_rfl
    _ ≤ c * y * x := Nat.mul_le_mul_right _ hbc
    _ = c * x * y := by ac_rfl

/-- A chain of adjacent cross-product inequalities bounds any lower ratio by
the last one. Stated without division. -/
theorem ratio_le_last {f b : ℕ → ℕ} {d t : ℕ} (hd : 1 ≤ d) (hdt : d ≤ t)
    (hpos : ∀ i, 1 ≤ i → i ≤ t → 0 < b i)
    (hstep : ∀ i, 1 ≤ i → i < t → f i * b (i + 1) ≤ f (i + 1) * b i) :
    f d * b t ≤ f t * b d := by
  revert hd
  induction hdt using Nat.decreasingInduction with
  | self => intro _; exact le_rfl
  | of_succ i hi ih =>
    intro hi₁
    exact cross_trans (hpos (i + 1) (by omega) hi) (hstep i hi₁ hi) (ih (by omega))

/-- Division-free affine interpolation, with weights `A - t` and `t`.
`L, Ls` are the weighted lower layers of the given profile and the star;
`u, C, C - Q` are the top layers of the profile, clique, and star. -/
private theorem weighted_max {A t L Ls u C Q : ℕ} (hA : 0 < A) (ht : t ≤ A)
    (hu : u ≤ C) (hQ : Q ≤ C) (hL : L * A ≤ Ls * t) (hP : Q * t ≤ (C - u) * A) :
    L + u ≤ max C (Ls + (C - Q)) := by
  let M := max C (Ls + (C - Q))
  have htop : u * A + Q * t ≤ C * A := calc
    _ ≤ u * A + (C - u) * A := Nat.add_le_add_left hP _
    _ = C * A := by rw [← Nat.add_mul, Nat.add_sub_of_le hu]
  have hsplit : C * (A - t) + (C - Q) * t + Q * t = C * A := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hQ, ← Nat.mul_add, Nat.sub_add_cancel ht]
  have hu' : u * A ≤ C * (A - t) + (C - Q) * t := by omega
  apply Nat.le_of_mul_le_mul_right (c := A) _ hA
  calc
    (L + u) * A ≤ Ls * t + (C * (A - t) + (C - Q) * t) := by
      rw [Nat.add_mul]; exact Nat.add_le_add hL hu'
    _ = C * (A - t) + (Ls + (C - Q)) * t := by rw [Nat.add_mul]; ac_rfl
    _ ≤ M * (A - t) + M * t := Nat.add_le_add
      (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul_right _ (le_max_right _ _))
    _ = M * A := by rw [← Nat.mul_add, Nat.sub_add_cancel ht]

/-- Interpolation for an arbitrary prefix `m` and nonempty set of `s` centers.
Only the cap on the last lower layer is needed once the adjacent ratios are known. -/
theorem sum_le_max {m s r n : ℕ} (f : ℕ → ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hsm : s ≤ m) (hrm : r - 1 ≤ m) (hmn : m ≤ n) (hf0 : f 0 = 0)
    (hcap : f (r - 1) ≤ B m s (r - 1))
    (hstep : ∀ d, 1 ≤ d → d < r - 1 → f d * B m s (d + 1) ≤ f (d + 1) * B m s d)
    (hP : (m - s).choose r * f (r - 1) ≤ (m.choose r - f r) * B m s (r - 1))
    (hfr : f r ≤ m.choose r) :
    (∑ d ∈ range (r + 1), f d * (n - m).choose (r - d)) ≤
      max (m.choose r) (n.choose r - (n - s).choose r) := by
  let w (d : ℕ) := (n - m).choose (r - d)
  have hw : w r = 1 := by simp [w]
  have hlow : (∑ d ∈ range r, f d * w d) * B m s (r - 1) ≤
      (∑ d ∈ range r, B m s d * w d) * f (r - 1) := by
    simp only [sum_mul]
    apply sum_le_sum
    intro d hd
    rw [mem_range] at hd
    have hratio : f d * B m s (r - 1) ≤ f (r - 1) * B m s d := by
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp [hf0]
      · exact ratio_le_last h (by omega) (fun i hi hir ↦ B_pos hs hi (hir.trans hrm)) hstep
    calc
      f d * w d * B m s (r - 1) = (f d * B m s (r - 1)) * w d := by ac_rfl
      _ ≤ (f (r - 1) * B m s d) * w d := Nat.mul_le_mul_right _ hratio
      _ = (B m s d * w d) * f (r - 1) := by ac_rfl
  have hstar := sum_B (r := r) hsm hmn
  change (∑ d ∈ range (r + 1), B m s d * w d) = B n s r at hstar
  change (∑ d ∈ range (r + 1), f d * w d) ≤ max (m.choose r) (B n s r)
  rw [← hstar]
  simp only [sum_range_succ, hw, Nat.mul_one]
  exact weighted_max (B_pos hs (by omega) hrm) hcap hfr
    (Nat.choose_le_choose _ (Nat.sub_le _ _)) hlow hP

/-- Specialization to the prefix `m = r*k - 1` and `s = k - 1` centers.
The top two-layer inequality and the lower-layer profile bounds suffice. -/
theorem interpolate {r k n : ℕ} (f : ℕ → ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hmn : r * k - 1 ≤ n) (hf0 : f 0 = 0)
    (hcap : ∀ d, 1 ≤ d → d < r → f d ≤ B (r * k - 1) (k - 1) d)
    (hstep : ∀ d, 1 ≤ d → d < r - 1 →
      f d * B (r * k - 1) (k - 1) (d + 1) ≤ f (d + 1) * B (r * k - 1) (k - 1) d)
    (hP : ((r * k - 1) - (k - 1)).choose r * f (r - 1) ≤
      ((r * k - 1).choose r - f r) * B (r * k - 1) (k - 1) (r - 1))
    (hfr : f r ≤ (r * k - 1).choose r) :
    (∑ d ∈ range (r + 1), f d * (n - (r * k - 1)).choose (r - d)) ≤
      max ((r * k - 1).choose r) (n.choose r - (n - (k - 1)).choose r) := by
  exact sum_le_max f hr (by omega) (Nat.sub_le_sub_right (Nat.le_mul_of_pos_left k (by omega)) 1)
    (Nat.sub_le_sub_right (Nat.le_mul_of_pos_right r (by omega)) 1) hmn hf0
    (hcap (r - 1) (by omega) (by omega)) hstep hP hfr

end Erdos1020.Interpolate
