import Submission.RSData

/-! # Small-denominator arc calculus -/
noncomputable section
namespace E773.GM
open Filter Finset

@[simp] theorem vz_mul (u v : ℕ → ℤ) : vz (fun i => u i * v i) = vz u * vz v := by
  to_ev; simp
@[simp] theorem vz_add (u v : ℕ → ℤ) : vz (fun i => u i + v i) = vz u + vz v := by
  to_ev; simp
@[simp] theorem vz_sub (u v : ℕ → ℤ) : vz (fun i => u i - v i) = vz u - vz v := by
  to_ev; simp
@[simp] theorem vz_neg (u : ℕ → ℤ) : vz (fun i => - u i) = -vz u := by to_ev; simp
@[simp] theorem vz_nat (u : ℕ → ℕ) : vz (fun i => (u i:ℤ)) = vn u := by to_ev; simp
@[simp] theorem vz_zero : vz (fun _ => 0) = 0 := by to_ev; simp
@[simp] theorem vz_one : vz (fun _ => 1) = 1 := by to_ev; simp
@[simp] theorem vz_two : vz (fun _ => 2) = 2 := by to_ev; simp

theorem vz_ne {q : ℕ → ℤ} : vz q ≠ 0 ↔ ∀ᶠ i in U, q i ≠ 0 := by
  rw [ev_not, ne_eq, ← vz_zero, veq]; simp

namespace Major
variable [Scale] {b k d : ℕ} {x y : H}

theorem zero : Major b k 0 := by
  refine ⟨fun _ => 1,fun _ => 0,by simp [mild_one],by simp,?_⟩
  simp only [mul_zero,vz_zero,sub_self,zero_mul]
  exact SLe.of_le le_rfl (pow_nonneg rH_pos.le _)

theorem add (hx : Major b k x) (hy : Major b k y) : Major b k (x + y) := by
  obtain ⟨q,z,hq,hq0,hu⟩ := hx
  obtain ⟨p,w,hp,hp0,hv⟩ := hy
  refine ⟨fun i => q i * p i,fun i => p i * z i + q i * w i,?_,?_,?_⟩
  · rw [vz_mul]; exact hq.mul hp
  · rw [vz_mul]; exact mul_ne_zero hq0 hp0
  · rw [vz_mul,vz_add,vz_mul,vz_mul]
    convert (hu.smul hp).add (hv.smul hq) using 1; ring

theorem neg (hx : Major b k x) : Major b k (-x) := by
  obtain ⟨q,z,hq,hq0,hu⟩ := hx
  refine ⟨q,fun i => -z i,hq,hq0,?_⟩
  rw [vz_neg]; convert hu.neg using 1; ring

theorem sub (hx : Major b k x) (hy : Major b k y) : Major b k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem smul (hx : Major b k x) {p : ℕ → ℤ} (hp : Mild (vz p)) : Major b k (vz p * x) := by
  obtain ⟨q,z,hq,hq0,hu⟩ := hx
  refine ⟨q,fun i => p i*z i,hq,hq0,?_⟩
  rw [vz_mul]; convert hu.smul hp using 1; ring

theorem of_mul {p : ℕ → ℤ} (hx : Major b k (vz p * x))
    (hp : Mild (vz p)) (hp0 : vz p ≠ 0) : Major b k x := by
  obtain ⟨q,z,hq,hq0,hu⟩ := hx
  refine ⟨fun i => q i * p i,z,?_,?_,?_⟩
  · rw [vz_mul]; exact hq.mul hp
  · rw [vz_mul]; exact mul_ne_zero hq0 hp0
  · rwa [vz_mul, mul_assoc]

theorem of_two (hx : Major b k (2 * x)) : Major b k x := by
  rw [← vz_two] at hx
  exact hx.of_mul (by rw [vz_two]; mild) (by simp)

theorem two_mul (hx : Major b k x) : Major b k (2*x) := by rw [_root_.two_mul]; exact hx.add hx

/-- Translating a quadratic by an integer of size `O(N)` preserves the
linear scale of precision. -/
theorem coord (hx : Major b 2 x) {p : ℕ → ℤ} (hp : vz p ≪ₛ nH) : Major b 1 (vz p * x) := by
  obtain ⟨q,z,hq,hq0,hu⟩ := hx
  refine ⟨q,fun i => p i*z i,hq,hq0,?_⟩
  rw [vz_mul]
  convert (hu.smul hp.mild_div) using 1
  field_simp [nH_pos.ne']

theorem mono (hx : Major b k x) (hb : b ≤ d) : Major d k x := by
  obtain ⟨q,z,hq,hq0,hu⟩ := hx
  exact ⟨_,_,hq,hq0,hu.trans (SLe.of_le (pow_nonneg rH_pos.le _) (pow_le_pow_right₀ rH_gt_one.le hb))⟩

omit [Scale] in
private theorem arc' {q z : ℤ} {n r : ℕ} {K x : ℝ} (h : q ≠ 0) (hq : |(q:ℝ)| ≤ K)
    (hu : |(q:ℝ)*x-z| * (n:ℝ)^k ≤ K * (r:ℝ)^b) : Arc r n b k K x := by
  have h₁ : (1:ℝ) ≤ |(q:ℝ)| := by exact_mod_cast show (1:ℤ) ≤ |q| from (Int.add_one_le_of_lt (abs_pos.mpr h))
  have hq' : (q:ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
  refine ⟨q.natAbs, Int.natAbs_pos.mpr h, by rwa [Nat.cast_natAbs, Int.cast_abs],
    if 0 < q then z else -z, ?_⟩
  have hid : ((if 0 < q then z else -z : ℤ):ℝ) / q.natAbs = (z:ℝ)/q := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    split
    · rename_i hp; rw [abs_of_pos (Int.cast_pos.mpr hp)]
    · rename_i hn; rw [abs_of_nonpos (Int.cast_nonpos.mpr (not_lt.mp hn)),Int.cast_neg,neg_div_neg_eq]
  rw [hid, ← mul_div_cancel_left₀ x hq', ← sub_div, abs_div]
  exact (mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) h₁) (by positivity)).trans hu

theorem arc {f : ℕ → ℝ} (hx : Major b k (val f)) :
    ∃ K : ℕ → ℝ, Mild (val K) ∧ ∀ᶠ i in U, Arc (R i) (N i) b k (K i) (f i) := by
  obtain ⟨q,z,hq,hq0,h⟩ := hx
  obtain ⟨L,hL,_,hu⟩ := h.bound
  obtain ⟨l,rfl⟩ : ∃ l, val l = L := Quot.exists_rep _
  rw [abs_mul, abs_of_pos (pow_pos nH_pos k), abs_of_pos (pow_pos rH_pos b)] at hu
  refine ⟨fun i => max |(q i:ℝ)| (l i),hq.abs.max hL,?_⟩
  filter_upwards [vz_ne.mp hq0,vle.mp hu] with i hi hi'
  exact arc' (z:=z i) hi (le_max_left _ _) <|
    hi'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg (R i)) b))

end Major
end E773.GM
