import Submission.Proof.Short127Finite
import Submission.Proof.Short127ScaleTime

/-! # Inverting the finite bounds: a power envelope for the same physical chart -/
namespace Erdos970.Research.Short127.Group
open Finset Real ClassSmooth126
noncomputable section
variable (G : Group)

/-- Convenient finite decision interface. The initial subpower height and period
are used later only to establish `error` and `resolved`, not assumed polylog here. -/
theorem envelope {X M Z δ : ℝ} (x : 100≤X) (np : 0<G.N) (δlow : 1/X≤δ) (signal : G.Signal δ)
    (mass : ∑ k ∈ G.T, ‖G.coeff k‖≤M) (mmax : M≤X) (zp : 0≤Z) (sup : ∀ k ∈ G.T, ‖G.coeff k‖≤Z)
    (zmax : Z*G.K≤X) (dense : (G.P:ℝ)/G.H.card≤X) (cmax : (G.C:ℝ)≤X)
    (low : X^20≤G.K) (variation : 24*(1+G.V)≤X) (volume : (G.P:ℝ)*G.m*G.K ≤ G.N*X)
    (error : G.E≤1/X^6) (resolved : 2*G.Y≤G.P) :
    (G.D:ℝ) ≤ X^20 ∧ 1+|(G.F:ℝ)|/G.N ≤ X^20 := by
  have xp : 0<X := by linarith
  have x1 : 1≤X := by linarith
  have dt : 0<δ := (by positivity : 0<1/X).trans_le δlow
  have mm := (sum_nonneg (s:=G.T) fun k _ => norm_nonneg (G.coeff k)).trans mass
  have en : 0≤G.E := by unfold E err V lip Y rate; positivity
  have vn : 0≤G.V := by unfold V lip; positivity
  have y0 : 0≤G.Y := by unfold Y rate; positivity
  have ds := pow_le_pow_left₀ (by positivity) δlow 2
  constructor
  · by_contra! large; let S := ⌈X^6⌉₊
    have sp : 0<S := Nat.ceil_pos.mpr (pow_pos xp _)
    have sl : X^6 ≤ (S:ℝ) := Nat.le_ceil _
    have sh : (S:ℝ) ≤ 2*X^6 := by have := Nat.ceil_lt_add_one (pow_nonneg xp.le 6); dsimp only [S]; linarith [one_le_pow₀ x1 (n:=6)]
    have z := G.modular dt.le signal mass zp sup S sp
    push_cast at z
    exact (not_le_of_gt (modular_margin x (by positivity) mm zp en dense mmax zmax cmax (Nat.cast_nonneg _) low large.le sl sh error)) (ds.trans z)
  · have hy : G.Y ≤ X^18 := by
      by_contra! hy
      have far : X^8*(G.C:ℝ)^2*G.K ≤ G.Y*((G.K:ℝ)/X^8) := by
        rw [← mul_div_assoc,le_div_iff₀ (pow_pos xp _)]; calc
          _ ≤ X^8*X^2*G.K*X^8 := by gcongr
          _ = X^18*G.K := by ring
          _ ≤ _ := by gcongr
      have z := G.real_bound dt.le signal mass zp sup (by positivity) (pow_pos xp 8) resolved far
      exact (not_le_of_gt (real_margin x (by positivity) mm zp vn en dense mmax zmax low variation error)) (ds.trans z)
    have z := rate_lower (F:=(G.F:ℝ)) np G.pp G.mp G.kp G.hn volume
    calc _ ≤ 1+X^18*X := by apply add_le_add le_rfl; exact z.trans (mul_le_mul_of_nonneg_right hy xp.le)
         _ ≤ X^20 := by nlinarith only [one_le_pow₀ x1 (n:=19),mul_nonneg (pow_nonneg xp.le 19) (show 0≤X-2 by linarith)]

end
end Erdos970.Research.Short127.Group
