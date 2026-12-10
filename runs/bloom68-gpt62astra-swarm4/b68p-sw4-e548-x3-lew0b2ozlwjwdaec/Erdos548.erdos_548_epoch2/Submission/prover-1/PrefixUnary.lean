import Submission.PrefixProduct

/-! The exact insertion and erasure identities for a random uniform-size prefix.
The argument works for every event, not only increasing events. -/
namespace Erdos548.Prefix
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private def wt (n k : ℕ) : ℚ := ((n.choose k : ℚ) * (n + 1 : ℚ))⁻¹

omit [DecidableEq V] in
private theorem avg_by_weights (f : Finset V → Prop) :
    avg f = ∑ S : Finset V, (if f S then (1 : ℚ) else 0) * wt (Fintype.card V) S.card := by
  classical
  let H := fun S : Finset V => (if f S then (1 : ℚ) else 0) * wt (Fintype.card V) S.card
  calc
    avg f = ∑ k ∈ range (Fintype.card V + 1),
        ∑ S ∈ (univ : Finset V).powersetCard k, H S := by
      unfold avg
      rw [Finset.sum_div]
      refine sum_congr rfl fun k _ => ?_
      unfold level
      rw [Finset.sum_div, Finset.sum_div]
      refine sum_congr rfl fun S hS => ?_
      simp only [H, wt, mem_powersetCard_univ.mp hS, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = ∑ S : Finset V, H S := by
      have h := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Finset V)))
        (t := range (Fintype.card V + 1)) (g := fun S => S.card)
        (fun S _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S))) H
      simpa only [Finset.univ_filter_card_eq] using h

private theorem wt_top (n : ℕ) : ((n : ℚ) + 1) * wt n n = 1 := by
  simp only [wt, Nat.choose_self, Nat.cast_one, one_mul]
  exact mul_inv_cancel₀ (by positivity)

private theorem wt_step {n k : ℕ} (hk : k < n) :
    ((n-k : ℕ) : ℚ) * (wt n k + wt n (k+1)) = (n + 1 : ℚ) * wt n k := by
  have h0 : (n.choose k : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk.le).ne'
  have h1 : (n.choose (k+1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have h2 : (n:ℚ) + 1 ≠ 0 := by positivity
  have h : (n.choose (k+1):ℚ) * (k+1:ℚ) = (n.choose k:ℚ) * ((n-k:ℕ):ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [Nat.cast_sub hk.le] at h ⊢
  unfold wt
  field_simp
  linear_combination -h

private theorem single_erase (f : Finset V → Prop) (x : V) :
    avg (fun S => f (S.erase x)) = ∑ U : Finset V, if x ∉ U then
      (if f U then (1:ℚ) else 0) * (wt (Fintype.card V) U.card + wt (Fintype.card V) (U.card+1)) else 0 := by
  classical
  rw [avg_by_weights]
  let F := fun S : Finset V => (if f (S.erase x) then (1:ℚ) else 0) * wt (Fintype.card V) S.card
  change ∑ S : Finset V, F S = _
  rw [← sum_filter_add_sum_filter_not univ (fun S : Finset V => x ∈ S), sum_ite]
  simp only [sum_const_zero, add_zero]
  simp_rw [mul_add]
  rw [sum_add_distrib, add_comm]
  congr 1
  · apply sum_congr rfl; intro U hU
    simp [F, erase_eq_of_notMem (mem_filter.mp hU).2]
  · refine sum_bij' (fun S _ => S.erase x) (fun U _ => insert x U) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · intro S hS; exact insert_erase (mem_filter.mp hS).2
    · intro U hU; exact erase_insert (mem_filter.mp hU).2
    · intro S hS
      have hx := (mem_filter.mp hS).2
      simp only [F]
      rw [Finset.card_erase_add_one hx]

private theorem all_weights {n k : ℕ} (hk : k ≤ n) :
    ((n-k:ℕ):ℚ) * (wt n k + wt n (k+1)) =
      (n+1:ℚ)*wt n k - (if k=n then 1 else 0) := by
  split_ifs with h
  · subst k; rw [wt_top]; simp
  · rw [sub_zero]; exact wt_step (lt_of_le_of_ne hk h)

/-- Summed erasure identity, with an endpoint correction at the full set. -/
theorem avg_erase (f : Finset V → Prop) :
    (∑ x : V, avg (fun S => f (S.erase x))) =
      (Fintype.card V + 1 : ℚ) * avg f - (if f univ then 1 else 0) := by
  classical
  simp_rw [single_erase]
  rw [sum_comm, avg_by_weights, mul_sum]
  have by_site (U : Finset V) : (∑ x : V, if x ∉ U then
      (if f U then (1:ℚ) else 0) * (wt (Fintype.card V) U.card + wt (Fintype.card V) (U.card+1)) else 0) =
    (Fintype.card V+1:ℚ) * ((if f U then 1 else 0)*wt (Fintype.card V) U.card) -
      (if U=univ then (if f U then 1 else 0) else 0) := by
    rw [sum_ite]; simp only [sum_const, nsmul_eq_mul, mul_zero, add_zero]
    have hc : (univ.filter fun x : V => x ∉ U) = Uᶜ := by ext; simp
    rw [hc,card_compl, ← mul_left_comm, all_weights (card_le_univ U)]
    simp only [card_eq_iff_eq_univ]
    split_ifs <;> ring
  simp_rw [by_site]
  rw [sum_sub_distrib]
  simp

/-- The complement of a level-uniform prefix has the same distribution. -/
theorem avg_on_compl (f : Finset V → Prop) : avg (fun S => f Sᶜ) = avg f := by
  classical
  rw [avg_by_weights, avg_by_weights]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) (by simp) (by simp) (by simp) (by simp) ?_
  intro S _
  simp [card_compl, wt, Nat.choose_symm (card_le_univ S)]

/-- Summed insertion identity, with an endpoint correction at the empty set. -/
theorem avg_ins (f : Finset V → Prop) :
    (∑ x : V, avg (fun S => f (insert x S))) =
      (Fintype.card V + 1 : ℚ) * avg f - (if f ∅ then 1 else 0) := by
  classical
  have h := avg_erase (fun S : Finset V => f Sᶜ)
  simp only [Finset.compl_erase, Finset.compl_univ, avg_on_compl] at h
  have hflip (x : V) : avg (fun S => f (insert x Sᶜ)) = avg (fun S => f (insert x S)) :=
    avg_on_compl (fun S : Finset V => f (insert x S))
  simpa only [hflip] using h

end
end Erdos548.Prefix
