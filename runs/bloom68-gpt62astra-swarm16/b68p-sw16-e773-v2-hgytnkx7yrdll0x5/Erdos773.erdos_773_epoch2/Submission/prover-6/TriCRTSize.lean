import Submission.TriCRTCount
import Submission.TriCRTParseval

/-! A concrete common grid for all three tables and scale bounds from (5).
W is the physical support radius (W = K N in the application). -/
namespace Erdos773.TriCRT.Row
open Finset
open scoped BigOperators
noncomputable section
variable (R : Row)

def smin := min R.s₁ (min R.s₂ R.s₃)
def B₀ (W : ℝ) := ⌈6*W/R.smin⌉₊ + 2
instance (W : ℝ) : NeZero (R.B₀ W) := ⟨by unfold B₀; omega⟩
lemma smin_pos : 0 < R.smin := lt_min (NeZero.pos _) (lt_min (NeZero.pos _) (NeZero.pos _))
lemma smin_le : R.smin ≤ R.s₁ ∧ R.smin ≤ R.s₂ ∧ R.smin ≤ R.s₃ :=
  ⟨min_le_left .., (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..)⟩
lemma q_eq : R.a*R.s₁ = R.Q ∧ R.b*R.s₂ = R.Q ∧ R.c*R.s₃ = R.Q := by
  dsimp [Q,s₁,s₂,s₃]; exact ⟨rfl, by ring, by ring⟩

lemma lower_grid (W : ℝ) : 6*W < (R.B₀ W:ℝ)*R.smin := by
  have hm : (0:ℝ) < R.smin := by exact_mod_cast R.smin_pos
  apply (div_lt_iff₀ hm).mp
  have hh := Nat.le_ceil (6*W/(R.smin:ℝ)); unfold B₀; push_cast; linarith

/-- Finite word support implies the two distinct no-wrap conditions (plane AND quotient
fibres). There is no independence assumption for the three residues. -/
theorem fits_grid (S : Finset ℤ) (W : ℝ) (hW : 0 ≤ W) (hS : ∀ x ∈ S, (x.natAbs:ℝ) ≤ W) :
    (∀ p : Triple S, (R.qform p).natAbs < R.Q*(R.B₀ W)) ∧
    (∀ s ≥ R.smin, ∀ x y : S, ((x:ℤ)-y).natAbs < s*(R.B₀ W)) := by
  have hm : (0:ℝ) < R.smin := by exact_mod_cast R.smin_pos
  have hq : (0:ℝ) < R.Q := by exact_mod_cast NeZero.pos R.Q
  have divBound {s d : ℕ} (hs : R.smin ≤ s) (h : d*s=R.Q) : (d:ℝ) ≤ (R.Q:ℝ)/R.smin := by
    apply (le_div_iff₀ hm).mpr; exact_mod_cast (Nat.mul_le_mul_left d hs).trans_eq h
  have U (x : S) : (↑(x:ℤ).natAbs : ℝ) ≤ W := hS x x.2
  constructor
  · rintro ⟨x,y,z⟩
    have hi : (R.form x y z).natAbs ≤ R.a*(x:ℤ).natAbs + R.b*(y:ℤ).natAbs + R.c*(z:ℤ).natAbs := by
      unfold form
      exact (Int.natAbs_add_le ..).trans (by
        gcongr; apply (Int.natAbs_add_le ..).trans_eq; simp [w₁,w₂,Int.natAbs_mul]
        all_goals simp [w₃,Int.natAbs_mul])
    have hh : (↑(R.form x y z).natAbs:ℝ) ≤ (R.a:ℝ)*(x:ℤ).natAbs + (R.b:ℝ)*(y:ℤ).natAbs + (R.c:ℝ)*(z:ℤ).natAbs := by exact_mod_cast hi
    have h₁ := mul_le_mul (divBound R.smin_le.1 R.q_eq.1) (U x) (by positivity) (by positivity)
    have h₂ := mul_le_mul (divBound R.smin_le.2.1 R.q_eq.2.1) (U y) (by positivity) (by positivity)
    have h₃ := mul_le_mul (divBound R.smin_le.2.2 R.q_eq.2.2) (U z) (by positivity) (by positivity)
    have hu := (div_lt_iff₀ hm).mpr (R.lower_grid W)
    have fin : (R.Q:ℝ)/R.smin*W*3 < R.Q*(R.B₀ W:ℝ) := by
      calc
        _ ≤ (R.Q:ℝ)*(6*W/R.smin) := by ring_nf; nlinarith [mul_nonneg (le_of_lt hq) (mul_nonneg hW (inv_nonneg.mpr hm.le))]
        _ < _ := mul_lt_mul_of_pos_left hu hq
    exact_mod_cast (show ((R.form x y z).natAbs:ℝ) < R.Q*(R.B₀ W:ℝ) by linarith)
  · intro s hs x y
    have hh : (((x:ℤ)-y).natAbs:ℝ) ≤ ((x:ℤ).natAbs:ℝ) + (y:ℤ).natAbs := by exact_mod_cast Int.natAbs_sub_le (x:ℤ) y
    have hb : (R.B₀ W:ℝ)*R.smin ≤ (R.B₀ W:ℝ)*s := by gcongr
    have := R.lower_grid W
    have := U x; have := U y
    exact_mod_cast (show (((x:ℤ)-y).natAbs:ℝ) < s*(R.B₀ W:ℝ) by linarith)

/-- Scale-free versions of the two numerical inequalities in (5). The first uses a lower
bound on at least one `d_i` (here `a`), the second uses `s/s_min ≤ K²` and `s ≤ N`. -/
theorem grid_factors (N s : ℕ) [NeZero N] (D K : ℝ) (hK : 1 ≤ K) (hd : D ≤ K*R.a)
    (hRatio : (s:ℝ) ≤ K^2 * R.smin) (hs : s ≤ N) :
    D*N / (R.Q*(R.B₀ (K*N):ℝ)) ≤ 1 ∧ (R.B₀ (K*N):ℝ)*s/N ≤ 9*K^3 := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hm : (0:ℝ) < R.smin := by exact_mod_cast R.smin_pos
  have hB : (0:ℝ) < R.B₀ (K*N) := by exact_mod_cast NeZero.pos _
  have hk : 0 ≤ K := by linarith
  have l := R.lower_grid (K*N)
  have ha : (R.a:ℝ)*R.smin ≤ R.Q := by exact_mod_cast (Nat.mul_le_mul_left R.a R.smin_le.1).trans_eq R.q_eq.1
  constructor
  · apply (div_le_iff₀ (mul_pos (by exact_mod_cast NeZero.pos R.Q) hB)).mpr
    have h₁ := mul_le_mul_of_nonneg_right hd hn.le
    have h₂ := mul_le_mul_of_nonneg_left (show K*N ≤ (R.B₀ (K*N):ℝ)*R.smin by linarith [mul_nonneg hk hn.le]) (show (0:ℝ) ≤ R.a by positivity)
    have h₃ := mul_le_mul_of_nonneg_right ha hB.le
    linarith
  · have hi := Nat.ceil_lt_add_one (show 0 ≤ 6*(K*N)/(R.smin:ℝ) by positivity)
    have h₁ : (R.B₀ (K*N):ℝ) < 6*(K*N)/R.smin + 3 := by unfold B₀; push_cast; linarith
    have h₂ := mul_le_mul_of_nonneg_right (le_of_lt h₁) (show 0 ≤ (s:ℝ) by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hRatio (show 0 ≤ 6*(K*N)/(R.smin:ℝ) by positivity)
    have h₄ : 6*(K*N)/(R.smin:ℝ) * (K^2 * R.smin) = 6*K^3*N := by field_simp
    have h₅ : 1 ≤ K^3 := one_le_pow₀ hK
    have h₆ := mul_le_mul_of_nonneg_right h₅ hn.le
    have h₇ : (s:ℝ) ≤ N := by exact_mod_cast hs
    apply (div_le_iff₀ hn).mpr; linarith

end
end Erdos773.TriCRT.Row
