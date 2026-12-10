import Submission.SparseHalf.Completion

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

lemma neighbor_marginal (G : SimpleGraph V) (B D : V → ℝ) (u : V) :
    (∑ v, B v * neighbors G D v u) = D u * degree G B u := by
  classical
  simp only [neighbors, degree, mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [coeff, G.adj_comm]
  ring

lemma neighbor_second_moment (G : SimpleGraph V) (B D : V → ℝ) :
    (∑ v, B v * bilin G B (neighbors G D v)) =
      ∑ u, D u * (degree G B u)^2 := by
  have hh (v : V) : bilin G B (neighbors G D v) =
      ∑ u, neighbors G D v u * degree G B u := by
    rw [bilin_symm, bilin_degree]
  simp_rw [hh, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  calc
    _ = (∑ v, B v * neighbors G D v u) * degree G B u := by
      rw [sum_mul]
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [neighbor_marginal]; ring

lemma moment_upper (D f : V → ℝ) (l u : ℝ) (hD : ∀ v, 0 ≤ D v)
    (hf : ∀ v, D v ≠ 0 → l ≤ f v ∧ f v ≤ u) :
    (∑ v, D v * (f v)^2) ≤ (l+u)*(∑ v, D v * f v) - l*u*mass D := by
  calc
    _ ≤ ∑ v, D v * ((l+u)*f v-l*u) := by
      apply sum_le_sum
      intro v _
      by_cases hz : D v = 0
      · simp [hz]
      · have hb := hf v hz
        have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.1)
          (sub_nonpos.mpr hb.2)
        exact mul_le_mul_of_nonneg_left (by nlinarith) (hD v)
    _ = _ := by
      simp only [mass, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro v _
      ring

lemma moment_lower (B f : V → ℝ) (m : ℝ) (hB : ∀ v, 0 ≤ B v)
    (hm : (∑ v, B v * f v) = mass B * m) :
    mass B * m^2 ≤ ∑ v, B v * (f v)^2 := by
  have hn : 0 ≤ ∑ v, B v * (f v-m)^2 := sum_nonneg fun v _ ↦ mul_nonneg (hB v) (sq_nonneg _)
  have hid : (∑ v, B v * (f v-m)^2) = (∑ v, B v * (f v)^2) -
      2*m*(∑ v, B v * f v) + m^2*mass B := by
    simp only [mass, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    ring
  rw [hid, hm] at hn
  nlinarith

lemma weighted_exists_le (B f : V → ℝ) (c : ℝ) (hB : ∀ v, 0 ≤ B v)
    (hb : 0 < mass B) (hf : (∑ v, B v * f v) ≤ mass B * c) :
    ∃ v, f v ≤ c := by
  classical
  by_contra! hn
  have hex : ∃ v, 0 < B v := by
    by_contra! hh
    have : mass B ≤ 0 := sum_nonpos fun v _ ↦ hh v
    linarith
  obtain ⟨v, hv⟩ := hex
  have hlt : mass B * c < ∑ u, B u * f u := by
    rw [mass, sum_mul]
    apply sum_lt_sum
    · intro u _
      exact mul_le_mul_of_nonneg_left (hn u).le (hB u)
    · exact ⟨v, mem_univ v, mul_lt_mul_of_pos_left (hn v) hv⟩
  linarith

lemma first_case_arithmetic (a b : ℝ) (ha : 3 / 8 ≤ a) (hab : a ≤ b) :
    (1/2-a)*(b-a) + b/2*(1/2-b) ≤ a/2*(1/2-a) := by
  have hp := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 2*a-3/4+(b-a)/2 by linarith)
  nlinarith

lemma second_case_arithmetic (a b m : ℝ) (ha : 1/3 ≤ a) (hab : a ≤ b)
    (hm : m ≤ (1-a-b)/2) :
    (1/2-a)*(b-a) + (1/2-a+b/2)*m - (1-a-b)*(1/2-a)/2 +
      b/2*(1/2-b-m) + m*(1/2-b-m) + (1/2-b-m)^2/4 ≤ a/2*(1/2-a) := by
  have hp := mul_nonneg (show 0 ≤ (1-a-b)/2-m by linarith)
    (show 0 ≤ (b-a)/4 + 3/4*((1-a-b)/2-m) by linarith)
  have hq := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ (3*a-1)/2+3/16*(b-a) by linarith)
  nlinarith

lemma quadratic_average_identity (B q z : V → ℝ) (e b t : ℝ) :
    (∑ v, B v * (e + q v + b/2*(t-z v) + z v*(t-z v) + (t-z v)^2/4)) =
      mass B*(e+b*t/2+t^2/4) + (∑ v, B v*q v) +
      (t/2-b/2)*(∑ v, B v*z v) - 3/4*(∑ v, B v*(z v)^2) := by
  simp only [mass, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  ring

/-- The second case, including the double count and both moment estimates. -/
theorem averaged_completion (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (w B D : V → ℝ) (a : ℝ)
    (ha : 1/3 ≤ a) (ha1 : a < 1/2) (hab : a ≤ mass B) (hb : mass B < 1/2)
    (hB : ∀ v, 0 ≤ B v) (hD : ∀ v, 0 ≤ D v)
    (hbox : ∀ v, B v + D v ≤ w v)
    (hd : mass D = 1-a-mass B)
    (he : energy G B ≤ (1/2-a)*(mass B-a))
    (hdeg : ∀ v, D v ≠ 0 → 1/2-a ≤ degree G B v ∧ degree G B v ≤ mass B/2)
    (hcase : ∀ v, degree G D v ≤ 1/2-mass B) :
    ∃ x, Half w x ∧ energy G x ≤ a/2*(1/2-a) := by
  let b := mass B
  let d := mass D
  let h := 1/2-a
  let t := 1/2-b
  let r := bilin G B D
  let m := r / b
  have hbpos : 0 < b := by dsimp [b]; linarith
  have hrm : r = b*m := by dsimp [m]; field_simp
  have hr : r ≤ b/2*d :=
    support_degree_bound G B D D (b/2) hD (fun v ↦ le_rfl) (fun v hv ↦ (hdeg v hv).2)
  have hm : m ≤ (1-a-b)/2 := by
    have hd' : d = 1-a-b := hd
    rw [hrm, hd'] at hr
    nlinarith
  let z := degree G D
  let q := fun v ↦ bilin G B (neighbors G D v)
  let K := fun v ↦ energy G B + q v + b/2*(t-z v) + z v*(t-z v) + (t-z v)^2/4
  have hz1 : (∑ v, B v * z v) = b*m := by rw [← bilin_degree]; exact hrm
  have hz2 : b*m^2 ≤ ∑ v, B v * (z v)^2 := moment_lower B z m hB hz1
  have hq : (∑ v, B v * q v) ≤ (h+b/2)*r - h*(b/2)*d := by
    rw [show (∑ v, B v * q v) = ∑ u, D u * (degree G B u)^2 from
      neighbor_second_moment G B D]
    have hh := moment_upper D (degree G B) h (b/2) hD hdeg
    rw [← bilin_degree, bilin_symm] at hh
    exact hh
  have hid : (∑ v, B v * K v) = b*(energy G B+b*t/2+t^2/4) +
      (∑ v, B v*q v) + (t/2-b/2)*(∑ v, B v*z v) - 3/4*(∑ v, B v*(z v)^2) := by
    exact quadratic_average_identity B q z (energy G B) b t
  let Q := h*(b-a)+(h+b/2)*m-d*h/2+b/2*(t-m)+m*(t-m)+(t-m)^2/4
  have hsum : (∑ v, B v*K v) ≤ b*Q := by
    rw [hid, hz1]
    rw [hrm] at hq
    have he' : b * energy G B ≤ b*(h*(b-a)) :=
      mul_le_mul_of_nonneg_left he hbpos.le
    dsimp [Q]
    nlinarith
  have hQ : Q ≤ a/2*(1/2-a) := by
    dsimp [Q, h, t, d]
    rw [hd]
    exact second_case_arithmetic a b m ha hab hm
  have hsum' : (∑ v, B v*K v) ≤ mass B * (a/2*(1/2-a)) :=
    hsum.trans (mul_le_mul_of_nonneg_left hQ hbpos.le)
  obtain ⟨v, hv⟩ := weighted_exists_le B K (a/2*(1/2-a)) hB hbpos hsum'
  obtain ⟨x, hx, he⟩ := low_neighbor_completion G hG w B D hB hD hbox
    (by linarith) (by rw [hd]; linarith) (fun v hv ↦ (hdeg v hv).2) v (hcase v)
  exact ⟨x, hx, he.trans hv⟩

end SparseHalf
