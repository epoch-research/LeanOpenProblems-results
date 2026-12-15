import Submission.Periods

/-! A pointwise quantitative obstruction to large intersections
for too many shifts of a single summand. -/
namespace Erdos431
open Finset Real Filter
noncomputable section
variable {A B : Set ℕ} {k Q X : ℕ} {U V D : Finset ℕ}

theorem Decomposition.popular_shifts (h : Decomposition A B k) (hX : 0 < X) (hq : 0 < Q)
    (hu : Q ≤ #U) (hd : Q ≤ #D) (hv : ∀ d ∈ D, Q ≤ #(overlap V d))
    (hU : ∀ u ∈ U, u ∈ A ∧ u ≤ X) (hV : ∀ v ∈ V, v ∈ B ∧ v ≤ X)
    (hD : ∀ d ∈ D, d ≤ X)
    (hmin : ∀ u ∈ U, ∀ v ∈ V, k ≤ u + v ∧ Q < u + v) :
    120003 * log Q ≤ 60001 * log X + 600000 := by
  obtain ⟨d,hd'⟩ := card_pos.mp (hq.trans_le hd)
  have hd0 : 0 < (#D:ℝ) := Nat.cast_pos.mpr (hq.trans_le hd)
  have hv' : Q ≤ #V := (hv d hd').trans (card_filter_le _ _)
  let w (p : ℕ) := log p / p
  have wn (p : ℕ) (hp : p ∈ Q.primesLE) : 0 ≤ w p :=
    div_nonneg (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)) (by positivity)
  let L (d p : ℕ) := imbalance V p + imbalance (overlap V d) p
  let C := 2*log X+12+2*log 4 - 4*log Q
  have h1 (d : ℕ) (hd : d ∈ D) : ∑ p ∈ Q.primesLE, w p * L d p ≤ 2*C := by
    have hx := h.balance hX hq U V hu hv' hU hV hmin
    have hy := h.balance hX hq U (overlap V d) hu (hv d hd) hU
      (fun v hv ↦ hV _ (mem_filter.mp hv).1) (fun u hu v hv ↦ hmin _ hu _ (mem_filter.mp hv).1)
    apply le_trans _ (show (∑ p ∈ Q.primesLE, w p * (imbalance U p + imbalance V p)) +
        (∑ p ∈ Q.primesLE, w p * (imbalance U p + imbalance (overlap V d) p)) ≤ 2*C by
      unfold w C; linarith only [hx,hy])
    rw [← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    unfold L
    linarith only [mul_nonneg (wn p hp) (show 0 ≤ imbalance U p from sq_nonneg _)]
  have h2 : 3*(#D:ℝ)^2 * (∑ p ∈ Q.primesLE, w p) ≤
      (∑ p ∈ Q.primesLE, log p * collisions D p) +
      (∑ p ∈ Q.primesLE, if p = 2 then w 2 * (3*(#D:ℝ)^2) else 0) +
      15000*(#D:ℝ) * ∑ d ∈ D, ∑ p ∈ Q.primesLE, w p * L d p := by
    rw [sum_comm (s := D),mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hp' := (Nat.mem_primesLE.mp hp).2
    have he : w p * p = log p := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp'.ne_zero)
    have he' : w p * (if p = 2 then 3*(#D:ℝ)^2 else 0) =
        if p = 2 then w 2 * (3*(#D:ℝ)^2) else 0 := by split <;> simp_all only [mul_zero]
    have hh := mul_le_mul_of_nonneg_left (period_collisions hp' D V) (wn p hp)
    rw [mul_add,mul_add,← mul_assoc (w p) (p:ℝ),he,he',mul_left_comm (w p) (15000*#D),mul_sum] at hh
    simpa only [mul_comm (w p) (3 * (#D:ℝ)^2),L] using hh
  have h4 := collision_sieve hX D hD Q
  have hi : (∑ p ∈ Q.primesLE, if p = 2 then w 2 * (3*(#D:ℝ)^2) else 0) ≤ 3*(#D:ℝ)^2 := by
    rw [sum_ite_eq']
    split
    · refine mul_le_of_le_one_left (by positivity) ?_
      unfold w; norm_num; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    · positivity
  have ht := sum_le_sum (s := D) h1
  rw [sum_const,nsmul_eq_mul] at ht
  have hm : (#D:ℝ) * (log 4 * Q) ≤ (#D:ℝ)^2 * log 4 := by
    have hn : 0 ≤ log 4 := log_nonneg (by norm_num)
    rw [sq,mul_assoc,mul_comm _ (log 4)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hn) hd0.le
  have hw : log Q - 3 ≤ ∑ p ∈ Q.primesLE, w p := prime_weight_lower hq
  have hg := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 15000*(#D:ℝ))
  unfold C at hg
  apply le_of_mul_le_mul_left _ (pow_pos hd0 2)
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 3*(#D:ℝ)^2), h2,h4,hi,hm,hg,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num))
      (sq_nonneg (#D:ℝ)),sq_nonneg (#D:ℝ)]

/-- One-sided difference multiplicities give half of the energy, counting
also all diagonal terms. -/
def halfEnergy (V : Finset ℕ) (X : ℕ) := ∑ d ∈ range (X+1), (#(overlap V d))^2

theorem overlap_mass (V : Finset ℕ) (X : ℕ) :
    (∑ d ∈ range (X+1), #(overlap V d)) ≤ #V^2 := by
  have h (v : ℕ) : #{d ∈ range (X+1) | v+d ∈ V} ≤ #V :=
    card_le_card_of_injOn (v+·) (fun _ h ↦ (mem_filter.mp h).2) (add_right_injective v).injOn
  calc
    _ = ∑ v ∈ V, #{d ∈ range (X+1) | v+d ∈ V} := by
      simp only [overlap, card_filter]; exact sum_comm
    _ ≤ ∑ _v ∈ V, #V := sum_le_sum fun v _ ↦ h v
    _ = _ := by simp [sq]

theorem Decomposition.energy_bound (h : Decomposition A B k) (hX : 0 < X) (hq : 0 < Q)
    (hu : Q ≤ #U) (hU : ∀ u ∈ U, u ∈ A ∧ u ≤ X) (hV : ∀ v ∈ V, v ∈ B ∧ v ≤ X)
    (hmin : ∀ u ∈ U, ∀ v ∈ V, k ≤ u + v ∧ Q < u + v)
    (hl : 60001 * log X + 600000 < 120003 * log Q) : halfEnergy V X ≤ 2*Q*#V^2 := by
  let D := {d ∈ range (X+1) | Q ≤ #(overlap V d)}
  have hd : #D ≤ Q := by
    by_contra! hc
    exact hl.not_ge (h.popular_shifts hX hq hu hc.le (fun _ hd ↦ (mem_filter.mp hd).2)
      hU hV (fun _ hd ↦ Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)) hmin)
  unfold halfEnergy
  rw [← sum_filter_add_sum_filter_not _ (fun d ↦ Q ≤ #(overlap V d))]
  calc
    _ ≤ (∑ _d ∈ D, #V^2) + (∑ d ∈ range (X+1) with ¬ Q ≤ #(overlap V d), Q * #(overlap V d)) := by
      refine Nat.add_le_add (sum_le_sum fun _ _ ↦ Nat.pow_le_pow_left (card_filter_le _ _) _)
        (sum_le_sum fun d hd ↦ ?_)
      rw [sq]; exact Nat.mul_le_mul_right _ (le_of_not_ge (mem_filter.mp hd).2)
    _ ≤ Q*#V^2 + Q*#V^2 := by
      rw [sum_const,smul_eq_mul,← mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hd) (Nat.mul_le_mul_left _
        ((sum_le_sum_of_subset (filter_subset _ _)).trans (overlap_mass V X)))
    _ = _ := by ring

end
end Erdos431
