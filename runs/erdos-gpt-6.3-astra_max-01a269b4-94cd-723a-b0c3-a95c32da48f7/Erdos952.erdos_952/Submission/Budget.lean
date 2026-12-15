import Submission.StartData
/-! Transport estimates for one long chain without masks. The sum over all
levels with a geometric weight stays bounded independently of the path size. -/
noncomputable section
namespace Moat.Start
open Finset
open scoped BigOperators
variable {K l u j h r : ℕ} {z : Path} {D : Pref} {P I : Finset SP} {g : Pred}

theorem total_cost (w : Walk K (2^l) z) (hk : 1 ≤ K) (hc : Chain D P) (hu : u ≤ l) :
    ∑ i ∈ P, cost l u (predict l z clear D) i ≤ 1000*((u:ℝ)+K+1) := by
  have hp : P.card ≤ 2^(P.card+1) := Nat.le_succ _ |>.trans Nat.lt_two_pow_self.le
  have h := chain_transport w hk hu clear hc hp
  simp [changes,clear] at h
  have hl := Real.log_le_sub_one_of_pos (show 0 < (K:ℝ) by exact_mod_cast hk)
  linarith only [h,hl]

theorem total_budget (w : Walk K (2^l) z) (hk : 1 ≤ K) (hc : Chain D P) :
    ∑ i ∈ P, budget l (predict l z clear D) i ≤ 100000*((K:ℝ)+1) := by
  let F (u : ℕ) := ((3:ℝ)/4)^u * (4000*((u:ℝ)+K)+20000)
  unfold budget
  rw [sum_comm]
  calc
    _ ≤ ∑ u ∈ range l, (F u - F (u+1)) := by
      refine sum_le_sum fun u hu ↦ ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (total_cost w hk hc (mem_range.mp hu)) (by positivity)).trans ?_
      exact le_of_eq (by dsimp [F]; rw [pow_succ]; push_cast; ring)
    _ ≤ _ := by
      rw [sum_range_sub']
      refine (sub_le_self _ (by unfold F; positivity)).trans ?_
      simp only [F, pow_zero, Nat.cast_zero, zero_add, one_mul]
      linarith only [Nat.cast_nonneg (α:=ℝ) K]

/-- At a doubly dyadic level a coarse estimate from the full chain suffices. -/
theorem long_cost (sc : Scale K j h) (w : Walk K (2^l) z) (hc : Chain D P)
    (hs : I ⊆ P) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ)) (hr : h ≤ r) (hl : 2^r ≤ l) :
    (𝔼 i ∈ I, cost l (2^r) (predict l z clear D) i) ≤ E ((r:ℤ)-j+2*h) := by
  rw [avg_le_sum (card_nonempty hn)]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ cost_nn ..)).trans ?_
  refine (total_cost w sc.hK hc hl).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hn (E_nonneg _)))
  rw [E_natCast]
  have hhh := sc.hbig
  have hs' : E r + K + 1 ≤ E ((r:ℤ)+2) := by
    have h1 := E_sum_le (le_refl (E r)) (sc.KE.trans (E_le.mpr (by omega)))
    exact E_sum_le h1 (one_le_E (by omega))
  have h1 : 1000 ≤ E 10 := by norm_num [E]
  exact (mul_le_mul h1 hs' (by positivity) (E_nonneg _)).trans (by rw [E_mul,E_mul,E_le];omega)

/-- In contrast, the cost of a single ordinary step is charged to the
weighted budget of the selected band. -/
theorem short_cost (hi : I.Nonempty) (hb : ∑ i ∈ I, budget l g i ≤ E (-60) * (I.card / E j))
    (hu : u < l) :
    E ((j:ℤ)+1-u) * (𝔼 i ∈ I, cost l (u+1) g i) ≤ (E (-24) * ((7:ℝ)/8)^u)^2 := by
  have hc : ((3:ℝ)/4)^u * (𝔼 i ∈ I, cost l (u+1) g i) ≤ E (-60) / E j := by
    rw [mul_expect, avg_le_sum hi]
    refine le_trans ?_ (hb.trans_eq (by ring))
    refine sum_le_sum fun i _ ↦ ?_
    exact single_le_sum (f:=fun v ↦ ((3:ℝ)/4)^v * cost l (v+1) g i)
      (fun v _ ↦ mul_nonneg (by positivity) (cost_nn ..)) (mem_range.mpr hu)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((3:ℝ)/4)^u by positivity)
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hc (E_nonneg _)).trans ?_
  rw [E_div, E_mul, show (j:ℤ)+1-u+(-60-j) = -59 + -↑u by omega, ← E_mul, ← E_inv (u:ℤ), E_nat,
    mul_pow, E_pow, mul_left_comm (((3:ℝ)/4)^u) _ _]
  refine mul_le_mul (E_le.mpr (by norm_num)) ?_ (by positivity) (E_nonneg _)
  rw [← inv_pow, ← pow_mul, mul_comm u, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
end Moat.Start
