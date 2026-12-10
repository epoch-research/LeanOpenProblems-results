import FormalConjecturesUtil

/-! Combinatorial/scalar interfaces: boundary blocks, median mass, and the squared final estimate. -/
namespace E126Architecture
open Finset

/-- Use n/b+1 block slots, allowing the last slot to be empty. -/
lemma block_count_bound {n b : ℕ} (hb : b ≤ n) : b * (n / b + 1) ≤ 2 * n := by
  have h := Nat.div_mul_le_self n b
  nlinarith

/-- Any block meeting but not contained in an interval contains one of its two boundary points. -/
lemma partial_block_has_boundary {L U lo hi x y : ℕ}
    (hx : L ≤ x ∧ x < U ∧ lo ≤ x ∧ x < hi)
    (hy : lo ≤ y ∧ y < hi) (hout : ¬(L ≤ y ∧ y < U)) :
    (lo ≤ L ∧ L < hi) ∨ (lo ≤ U - 1 ∧ U - 1 < hi) := by omega

/-- Every median-reference argument needs only these two triangle-inequality sums. -/
lemma median_scalar (n N hx H D : ℝ)
    (hmedian : H - (n - N) * hx ≤ D)
    (hreverse : N * hx - H ≤ D) :
    (2 * N - n) * hx ≤ 2 * D := by linarith

lemma median_mean (n N hx D : ℝ) (hN : 3 * n ≤ 4 * N) (hx0 : 0 ≤ hx)
    (hmed : (2 * N - n) * hx ≤ 2 * D) : N * hx ≤ 3 * D := by
  nlinarith [mul_nonneg (show 0 ≤ 4 * N - 3 * n by linarith) hx0]

/-- The annulus step can be done with squares: no square-root rewriting is needed. -/
lemma annulus_numeric (N k K h M L R b : ℝ)
    (hN : 0 < N) (hk : 0 < k) (hK : 0 < K) (hh : 0 < h)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hb : b = 576 * K^2 * k^3)
    (hRbound : R ≤ k * K * h)
    (hlower : N^2 * h / 12 ≤ M)
    (hmass : M ≤ b * N * R + (N / 4) * L)
    (henergy : b * L^2 ≤ 16 * k * N^2 * R^2) :
    N ≤ 13824 * K^3 * k^4 := by
  have hbpos : 0 < b := by rw [hb]; positivity
  have hR2 : R^2 ≤ (k * K * h)^2 := sq_le_sq₀ hR (by positivity) |>.mpr hRbound
  have he : b * L^2 ≤ 16 * k * N^2 * (k * K * h)^2 :=
    henergy.trans (mul_le_mul_of_nonneg_left hR2 (by positivity))
  have hlarge : L ≤ N * h / 6 := by
    have hfactor : 0 < 16 * K^2 * k^3 := by positivity
    have hid : b * L^2 - 16 * k * N^2 * (k * K * h)^2 =
        (16 * K^2 * k^3) * (36 * L^2 - N^2 * h^2) := by rw [hb]; ring
    have hs : 36 * L^2 ≤ N^2 * h^2 := by
      have hh' : (16 * K^2 * k^3) * (36 * L^2 - N^2 * h^2) ≤ 0 := by linarith [hid]
      have hh'' : (36 * L^2 - N^2 * h^2) * (16 * K^2 * k^3) ≤ 0 * (16 * K^2 * k^3) := by nlinarith only [hh']
      have := (mul_le_mul_iff_left₀ hfactor).mp hh''
      linarith
    have hsq : (6 * L)^2 ≤ (N * h)^2 := by nlinarith only [hs]
    have hlin := (sq_le_sq₀ (by positivity : 0 ≤ 6 * L) (by positivity : 0 ≤ N * h)).mp hsq
    linarith
  have hmass' : M ≤ b * N * (k * K * h) + (N / 4) * (N * h / 6) :=
    hmass.trans (add_le_add (mul_le_mul_of_nonneg_left hRbound (by positivity))
      (mul_le_mul_of_nonneg_left hlarge (by positivity)))
  have hraw : N^2 * h ≤ 24 * b * N * (k * K * h) := by linarith
  have hfac : 0 < N * h := mul_pos hN hh
  have hbound : N ≤ 24 * b * k * K := by
    apply (mul_le_mul_iff_right₀ hfac).mp
    nlinarith [hraw]
  calc
    N ≤ 24 * b * k * K := hbound
    _ = 13824 * K^3 * k^4 := by rw [hb]; ring

lemma global_numeric (n N k : ℝ) (hk : 1 ≤ k) (hcard : 3 * n ≤ 4 * N)
    (hbound : N ≤ 13824 * (12 * k + 3)^3 * k^4) : n ≤ 62208000 * k^7 := by
  have hK : (12 * k + 3)^3 ≤ (15 * k)^3 := by
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have hscaled := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 13824))
    (by positivity : 0 ≤ k^4)
  have heq : 13824 * (15 * k)^3 * k^4 = 46656000 * k^7 := by ring
  rw [heq] at hscaled
  linarith

lemma biclique_small (l r b : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l+r ≤ 4*b) :
    l*r ≤ b*(l+r) := by
  nlinarith [sq_nonneg (l-r), mul_nonneg (show 0 ≤ 4*b-l-r by linarith) (add_nonneg hl hr)]

lemma biclique_large (l r n : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hs : l+r ≤ n) :
    l*r ≤ (n/4)*(l+r) := by
  nlinarith [sq_nonneg (l-r), mul_nonneg (show 0 ≤ n-l-r by linarith) (add_nonneg hl hr)]

/-- Scalar bookkeeping linking the block-test theorem to the annulus theorem. -/
lemma scaled_compression (b k q n L E R : ℝ)
    (hb : 0 ≤ b) (hk : 0 ≤ k) (hq : 0 ≤ q) (hn : 0 ≤ n)
    (hcount : b*q ≤ 2*n) (henergy : E ≤ 2*n*R^2)
    (htest : L^2 ≤ 4*k*q*E) : b*L^2 ≤ 16*k*n^2*R^2 := by
  calc
    b*L^2 ≤ b*(4*k*q*E) := mul_le_mul_of_nonneg_left htest hb
    _ ≤ b*(4*k*q*(2*n*R^2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left henergy (by positivity)) hb
    _ = (4*k*(2*n*R^2))*(b*q) := by ring
    _ ≤ (4*k*(2*n*R^2))*(2*n) := mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = _ := by ring



end E126Architecture
