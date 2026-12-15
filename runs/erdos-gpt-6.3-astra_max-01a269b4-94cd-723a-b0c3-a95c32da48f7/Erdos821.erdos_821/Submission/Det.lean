import Submission.Frame

/-! Changes of variables for one or two divisibility conditions on a belt. -/
namespace E821.Frame
open Finset

private lemma belt_eq {n r c m : ℕ} (hn : 0 < n) (hr : 0 < r) (hc : 0 < c)
    (hm : m ∈ belt c r) (hd : r ∣ n*m-1) : n*m = r*((n*m-1)/r) + 1 := by
  have hm' : 0 < m := lt_trans (Nat.mul_pos hc hr) (mem_Ioc.mp hm).1
  rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel (Nat.mul_pos hn hm')]

/-- The unit shift exchanges the open and closed ends of the interval. -/
private lemma belt_iff {n r m y : ℕ} (c : ℕ) (hn : 0 < n) (hr : 0 < r)
    (e : n*m = r*y + 1) : m ∈ belt c r ↔ y ∈ Ico (c*n) (4*c*n) := by
  rw [belt, mem_Ioc, mem_Ico, ← Nat.mul_lt_mul_left hn, ← Nat.mul_le_mul_left_iff hn,
    e, show n*(c*r) = r*(c*n) by ring, show n*(4*c*r) = r*(4*c*n) by ring,
    Nat.lt_succ_iff, Nat.succ_le_iff, Nat.mul_le_mul_left_iff hr, Nat.mul_lt_mul_left hr]

theorem interchange (n r c : ℕ) (hn : 0 < n) (hr : 0 < r) (hc : 0 < c) (V : ℕ → ℝ) :
    (∑ m ∈ belt c r with r ∣ n*m-1, V ((n*m-1)/r)) =
      ∑ y ∈ Ico (c*n) (4*c*n) with n ∣ r*y+1, V y := by
  refine sum_bij' (fun m _ => (n*m-1)/r) (fun y _ => (r*y+1)/n) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm, hd⟩ := mem_filter.mp hm
    have e := belt_eq hn hr hc hm hd
    exact mem_filter.mpr ⟨(belt_iff c hn hr e).mp hm, m, e.symm⟩
  · intro y hy
    obtain ⟨hy, hd⟩ := mem_filter.mp hy
    have e := Nat.mul_div_cancel' hd
    exact mem_filter.mpr ⟨(belt_iff c hn hr e).mpr hy, y, by rw [e, Nat.add_sub_cancel]⟩
  · intro m hm
    obtain ⟨hm, hd⟩ := mem_filter.mp hm
    rw [← belt_eq hn hr hc hm hd, Nat.mul_div_cancel_left _ hn]
  · intro y hy
    rw [Nat.mul_div_cancel' (mem_filter.mp hy).2, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hr]
  · exact fun _ _ => rfl

/-- Interchange at `k`, then scale its quotient `y` to `u = n*y`. -/
theorem determinant (n k h r c : ℕ) (hk : 0 < k) (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    (he : n = k+h*r) (hco : k.Coprime h) (V : ℕ → ℝ) :
    (∑ m ∈ belt c r with r ∣ n*m-1 ∧ r ∣ k*m-1, V ((n*m-1)/r)*V ((k*m-1)/r)) =
      ∑ u ∈ Ico (c*n*k) (4*c*n*k) with n ∣ u ∧ k ∣ u+h, V (u/n)*V ((u+h)/k) := by
  have hn : 0 < n := by rw [he]; exact add_pos hk (mul_pos hh hr)
  have shift (m y : ℕ) (e : k*m = r*y+1) : n*m-1 = r*(y+h*m) := by
    rw [he, add_mul, e, Nat.add_right_comm, Nat.add_sub_cancel]
    ring
  have factor (y : ℕ) : n*y+h = k*y+h*(r*y+1) := by rw [he]; ring
  let W (y : ℕ) := V y * V ((n*y+h)/k)
  calc
    _ = ∑ m ∈ belt c r with r ∣ k*m-1, W ((k*m-1)/r) := by
      refine sum_congr ?_ ?_
      · ext m
        simp only [mem_filter]
        refine ⟨fun H => ⟨H.1, H.2.2⟩, ?_⟩
        rintro ⟨hm, hd⟩
        exact ⟨hm, ⟨_, shift _ _ (belt_eq hk hr hc hm hd)⟩, hd⟩
      · intro m hm
        obtain ⟨hm, hd⟩ := mem_filter.mp hm
        have e := belt_eq hk hr hc hm hd
        unfold W
        rw [shift _ _ e, Nat.mul_div_cancel_left _ hr, factor, ← e, mul_left_comm h k m,
          ← mul_add, Nat.mul_div_cancel_left _ hk, mul_comm]
    _ = ∑ y ∈ Ico (c*k) (4*c*k) with k ∣ r*y+1, W y := interchange k r c hk hr hc W
    _ = _ := by
      have bounds (y : ℕ) : n*y ∈ Ico (c*n*k) (4*c*n*k) ↔ y ∈ Ico (c*k) (4*c*k) := by
        rw [mem_Ico, mem_Ico, show c*n*k = n*(c*k) by ring, show 4*c*n*k = n*(4*c*k) by ring,
          Nat.mul_le_mul_left_iff hn, Nat.mul_lt_mul_left hn]
      have div (y : ℕ) : k ∣ n*y+h ↔ k ∣ r*y+1 := by
        rw [factor, Nat.dvd_add_right (dvd_mul_right k y)]
        exact ⟨hco.dvd_of_dvd_mul_left, fun d => dvd_mul_of_dvd_right d _⟩
      refine sum_bij (fun y _ => n*y) ?_ ?_ ?_ ?_
      · intro y hy
        obtain ⟨hy, hd⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨(bounds y).mpr hy, dvd_mul_right _ _, (div y).mpr hd⟩
      · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hn e
      · intro u hu
        obtain ⟨hu, ⟨y, rfl⟩, hd⟩ := mem_filter.mp hu
        exact ⟨y, mem_filter.mpr ⟨(bounds y).mp hu, (div y).mp hd⟩, rfl⟩
      · intro y _
        rw [Nat.mul_div_cancel_left _ hn]

end E821.Frame
