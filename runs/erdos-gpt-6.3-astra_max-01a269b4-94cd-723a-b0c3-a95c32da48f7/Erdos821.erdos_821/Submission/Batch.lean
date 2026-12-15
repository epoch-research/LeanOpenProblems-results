import Submission.Variance
/-! Type II estimate for arbitrary divisor families admitting the decomposition. -/
noncomputable section
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M : ℕ} {D : Finset ℕ}

lemma batch_sum (a : Frame) (N M : ℕ) (α β : ℕ → ℝ) (D : Finset ℕ) :
    a.batch D N M α β = ∑ d ∈ D, a.batch {d} N M α β := by
  simp only [batch,sum_comm (s:=D)]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [← mul_sum]
  simp only [delta, sum_sub_distrib,weight,val,mass,harm,sum_singleton,← mul_sum,← sum_mul]

theorem batch_le (hD : a.Arrange D) (s : a.Tile N M) (ho : N ≤ M)
    (α β : ℕ → ℝ) (ha : a.Small N α) (hb : a.Small M β) :
    |a.batch D N M α β| ≤ (a.X:ℝ)/a.K^245 := by
  have hk := a.kr; have hx := a.xpos
  rw [batch_sum]
  refine (hD N M s ho _ ((a.X:ℝ)/a.K^250) (by positivity) ?_).trans (by grow [a.k2])
  intro A B hp
  obtain ⟨R,H,c,h,hA,hB⟩ := hp.span
  apply le_trans _ (pairing h A hA β hb _ (dispersion h α ha B hB))
  exact le_of_eq (congrArg abs (sum_congr rfl fun r hr => a.batch_eq N M α β r (hp.good _ hr) B))

lemma Tile.swap (s : a.Tile N M) : a.Tile M N :=
  ⟨s.m,s.n,by rw [mul_right_comm]; exact s.lo,by rw [mul_comm]; exact s.hi,s.v,s.u⟩

theorem dyadicII (hD : a.Arrange D) (s : a.Tile N M)
    (α β : ℕ → ℝ) (ha : a.Small N α) (hb : a.Small M β) :
    |a.batch D N M α β| ≤ (a.X:ℝ)/a.K^245 := by
  rcases le_total N M with h|h
  · exact batch_le hD s h α β ha hb
  apply le_trans _ (batch_le hD s.swap h β α hb ha)
  apply le_of_eq; apply congrArg abs
  rw [batch,batch,sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by rw [mul_comm (α n),Nat.mul_comm n]
end E821.Frame
