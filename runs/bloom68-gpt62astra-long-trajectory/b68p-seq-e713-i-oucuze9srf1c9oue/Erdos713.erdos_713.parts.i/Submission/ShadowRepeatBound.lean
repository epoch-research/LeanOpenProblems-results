import Submission.ShadowRepeatBlock

/-! Sum the block budgets. The four terms are the seed exceptions, sample
collisions, bad ordered pairs, and occurrences of the blue hitting set. -/
namespace Shadow713.Trace.Repeat
open Finset Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)

theorem total_bound {k δ η ε : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hε : 0 ≤ ε)
    (he : 23*δ ≤ η) (h : T.AtScale k δ) {D : Finset (Finset P)} (hh : Hits T D)
    (hD : (D.card : ℝ) ≤ ε*(Fintype.card P : ℝ)^3) (m : ℕ) (hm : 0 < m)
    (seed : ∀ X : Finset P, m ≤ X.card → Clean T X → ∃ L ⊆ X, L.card = 10 ∧ RedClique T L) :
    let d := 3*(m : ℝ)
    (∑ b, ((T.thinAt k η b).card : ℝ)) ≤ (32/(m : ℝ))*k^6 + (8*d^2)*k^5 +
      (4*d^2*δ)*k^6 + (216*d^3*(H : ℝ)*ε)*k^6 := by
  let d := 3*(m : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcap : (1+δ)*k ≤ 2*k := mul_le_mul_of_nonneg_right (by linarith) hk
  have hA (b : B) := (h.block_cap b).trans hcap
  have hB : (Fintype.card B : ℝ) ≤ 2*k^3 := h.labels_hi.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hP : (Fintype.card P : ℝ) ≤ 2*k^2 := h.points_hi.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hmass : (∑ b, ((T.block b).card : ℝ)) ≤ 4*k^4 := calc
    _ ≤ ∑ _ : B, 2*k := sum_le_sum fun b _ ↦ hA b
    _ = (Fintype.card B : ℝ)*(2*k) := by simp
    _ ≤ (2*k^3)*(2*k) := by gcongr
    _ = _ := by ring
  have hbad : (∑ b, ((badOn T b).card : ℝ)) ≤ 4*k^4 + (2*k)*(δ*k^4) :=
    (badOn_sum T h).trans (add_le_add hmass (mul_le_mul hcap h.bad_count (by positivity) (by positivity)))
  have hhits : (∑ b, ((hitsOn T D b).card : ℝ)) ≤ H*(ε*(2*k^2)^3) := by
    refine (hitsOn_sum T hh).trans (mul_le_mul_of_nonneg_left (hD.trans ?_) (by positivity))
    gcongr
  have hb (b : B) : ((T.thinAt k η b).card : ℝ) ≤
      (2/(m : ℝ))*(2*k)^3 + (d^2*(2*k))*(badOn T b).card + 27*d^3*(hitsOn T D b).card := by
    refine (block_bound T hk hδ he h hh m hm seed b).trans ?_
    rw [mul_right_comm (d^2) (2*k)]
    gcongr <;> exact hA b
  calc
    _ ≤ _ := sum_le_sum fun b _ ↦ hb b
    _ = (Fintype.card B : ℝ)*((2/(m : ℝ))*(2*k)^3) + (d^2*(2*k))*(∑ b, ((badOn T b).card : ℝ)) +
        (27*d^3)*(∑ b, ((hitsOn T D b).card : ℝ)) := by
      simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]; ring
    _ ≤ (2*k^3)*((2/(m : ℝ))*(2*k)^3) + (d^2*(2*k))*(4*k^4+(2*k)*(δ*k^4)) +
        (27*d^3)*(H*(ε*(2*k^2)^3)) := by gcongr
    _ = _ := by dsimp only [d]; ring

end
end Shadow713.Trace.Repeat
