import Submission.Frame

/-! Scale comparisons for a sieve frame and its dyadic boxes. -/
namespace E821.Frame
open Finset
open scoped Classical

variable (a : Frame)

lemma kpos : 0 < a.K := lt_of_lt_of_le (by decide) a.kbig
lemma qpos : 0 < a.Q := (pow_pos a.kpos _).trans_le a.kq
lemma jpos : 0 < a.J := a.qpos.trans a.qj

lemma kr : 0 < (a.K : ℝ) := by exact_mod_cast a.kpos
lemma k100 : 1000000 ≤ (a.K : ℝ) := by exact_mod_cast a.kbig
lemma k2 : 2 ≤ (a.K : ℝ) := by linarith [a.k100]

lemma kle : a.K^200000 ≤ a.Y :=
  a.kq.trans (a.qj.le.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans a.jy))

lemma ypos : 0 < a.Y := (pow_pos a.kpos _).trans_le a.kle

lemma tpos : 0 < a.t := by
  have h : a.K ≤ 2^a.t := (Nat.le_pow (by decide)).trans a.kt
  by_contra! ht
  rw [Nat.eq_zero_of_le_zero ht, pow_zero] at h
  exact absurd (a.kbig.trans h) (by decide)

private lemma base_le {x y p : ℕ} (h : x^p ≤ y) (hp : 0 < p) : x ≤ y :=
  (Nat.le_pow hp).trans h

private lemma lower_pow {x y p q : ℕ} (h : x^p ≤ y) (hx : 0 < x) (hq : q ≤ p) : x^q ≤ y :=
  (Nat.pow_le_pow_right hx hq).trans h

lemma yu' : a.Y ≤ a.U := by
  have h := base_le a.yu (by decide)
  exact (Nat.le_pow a.tpos).trans h

lemma ux' : a.U ≤ a.X := base_le a.ux (by decide)
lemma upos : 0 < a.U := a.ypos.trans_le a.yu'
lemma xpos : 0 < a.X := a.upos.trans_le a.ux'

lemma kx : a.K ≤ a.X :=
  (base_le a.kle (by decide)).trans (a.yu'.trans a.ux')

lemma log_le {n : ℕ} (hn : n ≤ a.X^8) : Real.log n ≤ a.K := by
  rcases n.eq_zero_or_pos with rfl | hp
  · simp
  calc
    _ ≤ Real.log ((2 : ℝ)^a.K) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn.trans a.logSize)
    _ ≤ a.K := by
      rw [Real.log_pow]
      apply mul_le_of_le_one_right a.kr.le
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma logX : Real.log a.X ≤ a.K := a.log_le (Nat.le_pow (by decide))

lemma smooth {n : ℕ} (hn : rough a.Y n) : a.b.clean n :=
  fun p hp => hn.2 p (a.b.prime p hp) (a.labels p hp).2

lemma pool_dy (N : ℕ) : a.pool N ⊆ dy N := filter_subset _ _

lemma pool_rough {N n : ℕ} (h : n ∈ a.pool N) : rough a.Y n :=
  (mem_filter.mp h).2

namespace Span
variable {a} {N M R H c : ℕ} (s : a.Span N M R H c)
include s

lemma hp : 0 < H := (pow_pos a.kpos _).trans_le s.hlo

lemma np : 0 < N := by
  rw [s.nr]
  exact Nat.mul_pos s.rp s.hp

lemma mp : 0 < M := s.np.trans_le s.nh

lemma leN : R ≤ N := by
  rw [s.nr]
  exact Nat.le_mul_of_pos_right _ s.hp

lemma leM : c ≤ M := by
  rw [s.mr]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) s.rp)

lemma nx : N ≤ a.X := (Nat.le_mul_of_pos_right _ s.mp).trans s.hi
lemma mx : M ≤ a.X := (Nat.le_mul_of_pos_left _ s.np).trans s.hi

lemma hg : H ≤ a.Y :=
  s.hhi.trans (lower_pow a.kle a.kpos (by decide))

/-- The factor `2*H` lost in passing from `U` to `R` costs at most two
powers of the marker scale. -/
lemma sizeR : (a.Y^a.t)^900 ≤ R := by
  have hy : a.Y ≤ a.Y^a.t := Nat.le_pow a.tpos
  have hu := a.yu.trans s.u
  rw [s.nr] at hu
  generalize a.Y^a.t = B at hy hu ⊢
  have h2 : (2 : ℝ) ≤ B := by
    exact_mod_cast (Nat.le_mul_of_pos_right 2 a.jpos).trans (a.jy.trans hy)
  have hh : (H : ℝ) ≤ B := by exact_mod_cast s.hg.trans hy
  have hU : (B : ℝ)^1000 ≤ 2 * ((R : ℝ)*H) := by
    exact_mod_cast hu
  have hB : 0 < B := a.ypos.trans_le hy
  have hH := s.hp
  have hR : 0 < R := s.rp
  have h : (B : ℝ)^900 ≤ R := by grow [hU, h2, hh]
  exact_mod_cast h

lemma bigR : a.K^100000 ≤ R := by
  have h := base_le s.sizeR (by decide)
  exact (lower_pow a.kle a.kpos (by decide)).trans ((Nat.le_pow a.tpos).trans h)

private lemma rlarge : 256 ≤ R :=
  le_trans (by decide) (a.kbig.trans (base_le s.bigR (by decide)))

lemma loZ : a.X ≤ (c*N^2)^2 := by
  have h : 256 ≤ c*N^2 := (s.rlarge.trans s.leN).trans
    ((Nat.le_pow (by decide)).trans (Nat.le_mul_of_pos_left _ s.cp))
  calc
    _ ≤ 128*N*M := s.lo
    _ = 256*(c*N*R) := by rw [s.mr]; ring
    _ ≤ c*N^2*(c*N*N) := Nat.mul_le_mul h (Nat.mul_le_mul_left _ s.leN)
    _ = _ := by ring

lemma hiZ : 16*(c*N^2) ≤ a.X^2 := by
  have hm : 4*c ≤ M := by
    rw [s.mr]
    have := s.rlarge
    gcongr
    omega
  calc
    _ = 16*c*N^2 := (mul_assoc _ _ _).symm
    _ ≤ (4*c)^2*N^2 := by
      apply Nat.mul_le_mul_right
      nlinarith [s.cp]
    _ = (N*(4*c))^2 := by ring
    _ ≤ a.X^2 := by gcongr; exact (Nat.mul_le_mul_left N hm).trans s.hi

end Span
end E821.Frame
