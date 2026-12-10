import Submission.ClusterRow

/-! Upper volume in the neighbourhood pseudometric at a good centre. -/
namespace E713.Cluster
open Finset SimpleGraph Gate
open scoped Classical
noncomputable section
variable {n k M : ℕ} {G : SimpleGraph (Fin n)} {τ β a D : ℝ}

/-- The enlarged ball, not merely the constructed chart, has near-minimal size.
It lies in the bounded macro ball but its incidences are counted at the much
sharper threshold given by the degree of the centre. -/
theorem volume (H : Bounds G k M τ β a D) {b : Fin n} (hb : b ∈ good G k τ β (a^2) D) :
    ((ball G b (8*a*D)).card : ℝ) ≤ (1+20*a)*r k := by
  let W := ball G b (8*a*D)
  have degLo := (mem_filter.mp hb).2.1
  have low (w) (hw : w ∈ W) : (1-9*a)*D ≤ (co G b w : ℝ) := by
    have hh : gap G b w ≤ 8*a*D := (mem_filter.mp hw).2
    nlinarith only [degLo,deg_le_co_gap G b w,hh,mul_le_mul_of_nonneg_right H.sq_le H.dpos.le]
  have sub : W ⊆ near G τ b := by
    intro w hw; apply in_near.mpr; right
    simp only [Fintype.card_fin]
    apply H.threshold.trans (le_trans _ (low w hw))
    nlinarith only [mul_le_mul_of_nonneg_right H.small H.dpos.le,H.dpos.le]
  have sizeW := (card_le_card sub).trans (H.macroSize b)
  have total := incidence_bound H.free b W
  have hi : ∑ w ∈ W, (co G b w : ℝ) ≤ (nb G b).card * (s k : ℝ) +
      ((W.card * (2^W.card * h k) : ℕ) : ℝ) := by exact_mod_cast total
  have lo := sum_le_sum low
  simp only [sum_const,nsmul_eq_mul] at lo
  have dHi : ((nb G b).card : ℝ) ≤ (1+a)*D :=
    (H.deg b).trans (mul_le_mul_of_nonneg_right (by linarith only [H.beta,H.sq_le]) H.dpos.le)
  have sHi : (s k : ℝ) ≤ (1+a)*r k :=
    H.smax.trans (mul_le_mul_of_nonneg_right (by linarith only [H.sq_le]) H.rpos.le)
  have inc := mul_le_mul dHi sHi (Nat.cast_nonneg _) (mul_nonneg (by linarith only [H.pos]) H.dpos.le)
  have extra : a^2*D ≤ a*(r k*D) := calc
    _ ≤ a*D := mul_le_mul_of_nonneg_right H.sq_le H.dpos.le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right H.runit (mul_nonneg H.pos.le H.dpos.le)]
  have coeff : (1+a)^2 + a ≤ (1+20*a)*(1-9*a) := by
    nlinarith only [mul_le_mul_of_nonneg_right H.small H.pos.le,H.pos.le]
  have denom : 0 < (1-9*a)*D := mul_pos (by linarith only [H.small]) H.dpos
  change (W.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right (a := (1-9*a)*D) _ denom
  nlinarith only [lo,hi,inc,H.small_ball_cost sizeW,extra,
    mul_le_mul_of_nonneg_right coeff (mul_nonneg H.rpos.le H.dpos.le)]

end
end E713.Cluster
