import Submission.Stage

/-!
# The sparse induction step

Strip long cycles, then split the residual on the full vertex set. Each child has
at most half the parent's order: its drop in dyadic weight pays for both the
vertices duplicated by the split and the cycles stripped at this stage.
-/

namespace EG184
open SimpleGraph
universe u

/-- Halving a positive order loses at least one dyadic rank, including at powers of two. -/
theorem selectorEll_succ_le_of_half {v n : ℕ} (hv : 0 < v) (half : 2 * v ≤ n) :
    selectorEll v + 1 ≤ selectorEll n := by
  apply Nat.succ_le_succ
  rw [selectorEll, ← Nat.log2_two_mul hv.ne']
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) half

/-- A positive half-size child saves at least `1 / ℓ²` in weight *per vertex*. -/
theorem orderWeight_gap_of_half {v n : ℕ} (hv : 0 < v) (half : 2 * v ≤ n) :
    1 / (selectorEll n : ℚ)^2 ≤ orderWeight n - orderWeight v := by
  let a : ℚ := selectorEll v
  let b : ℚ := selectorEll n
  have ha : 0 < a := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hb : 0 < b := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hab : a + 1 ≤ b := by
    dsimp only [a, b]
    exact_mod_cast selectorEll_succ_le_of_half hv half
  change 1 / b^2 ≤ (2 - b⁻¹) - (2 - a⁻¹)
  calc
    1 / b^2 ≤ 1 / (a*b) := one_div_le_one_div_of_le (mul_pos ha hb)
      (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith only [hab]) hb.le)
    _ ≤ (b-a) / (a*b) := div_le_div_of_nonneg_right (by linarith only [hab]) (mul_nonneg ha.le hb.le)
    _ = _ := by field_simp; ring

namespace SparseStep

/-- Minimum length of a stripped cycle. -/
def t (n : ℕ) : ℕ := n / (selectorEll n)^16 + 1

/-- Maximum order of a residual bag. -/
def m (n : ℕ) : ℕ := n / (selectorEll n)^8 + 1

set_option exponentiation.threshold 10000 in
/-- The scale budget at selector index zero applies independently of density. -/
private theorem pow_le_order {n : ℕ} (large : 2^64 ≤ selectorEll n) : (selectorEll n)^17 ≤ n := calc
  _ ≤ (selectorEll n)^64 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  _ = selectorScale n 0 := (selectorScale_zero n).symm
  _ ≤ (selectorScale n 0)^10000 := Nat.le_pow (by decide)
  _ ≤ n := selectorScale_budget large (by rw [pow_zero]; exact Nat.one_le_pow _ _ (Nat.succ_pos _))

/-- All the floor estimates for splitting on the *whole* residual vertex set.
The last bound is on the number of extra vertex occurrences, not on the number of edges. -/
theorem scales {n : ℕ} (large : 2^64 ≤ selectorEll n) :
    3 ≤ t n ∧ 8 * t n ≤ m n ∧ 2 * m n ≤ n ∧
      8 * n * t n / m n ≤ 16 * (n / (selectorEll n)^8) := by
  let L := selectorEll n
  let q := n / L^8
  let r := n / L^16
  have hL : 0 < L := Nat.succ_pos _
  have h16 : 16 ≤ L := (by decide : 16 ≤ 2^64).trans large
  have h8 : 16 ≤ L^8 := h16.trans (Nat.le_pow (by decide))
  have hr : 2 ≤ r := (Nat.le_div_iff_mul_le (Nat.pow_pos hL)).mpr (calc
    2 * L^16 ≤ L * L^16 := Nat.mul_le_mul_right _ (by omega)
    _ = L^17 := (pow_succ' ..).symm
    _ ≤ n := pow_le_order large)
  have hq : 0 < q := Nat.div_pos
    ((Nat.pow_le_pow_right hL (by decide : 8 ≤ 17)).trans (pow_le_order large)) (Nat.pow_pos hL)
  have hmul : r * L^8 ≤ q := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos hL)).mpr
    rw [Nat.mul_assoc, ← pow_add]
    exact Nat.div_mul_le_self ..
  have ht : 8 * t n ≤ 16 * r := by change 8*(r+1) ≤ 16*r; omega
  refine ⟨by change 3 ≤ r+1; omega, ?_, ?_, ?_⟩
  · calc
      8 * t n ≤ 16 * r := ht
      _ ≤ r * L^8 := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h8
      _ ≤ q := hmul
      _ ≤ m n := Nat.le_succ _
  · calc
      2 * m n ≤ q * 4 := by change 2*(q+1) ≤ q*4; omega
      _ ≤ q * L^8 := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := Nat.div_mul_le_self ..
  · have hm : n ≤ L^8 * m n := (Nat.lt_mul_div_succ n (Nat.pow_pos hL)).le
    calc
      8 * n * t n / m n ≤ 8 * t n * L^8 := Nat.div_le_of_le_mul (calc
        8 * n * t n ≤ 8 * (L^8 * m n) * t n := by gcongr
        _ = _ := by ac_rfl)
      _ ≤ 16 * (r * L^8) := (Nat.mul_le_mul_right _ ht).trans_eq (Nat.mul_assoc ..)
      _ ≤ 16 * q := Nat.mul_le_mul_left _ hmul

/-- Sparsity bounds the stripping budget, with no rounding loss in the conclusion. -/
theorem strip_cost {n cost e : ℕ} (hn : 0 < n) (charge : t n * cost ≤ e)
    (sparse : e * (selectorEll n)^32 ≤ n^2) : cost ≤ n / (selectorEll n)^16 := by
  let L := selectorEll n
  have hL : 0 < L := Nat.succ_pos _
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos hL)).mpr
  apply Nat.le_of_mul_le_mul_right (c := n) _ hn
  calc
    cost * L^16 * n ≤ cost * L^16 * (L^16 * t n) :=
      Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ n (Nat.pow_pos hL)).le
    _ = (t n * cost) * L^32 := by ring
    _ ≤ e * L^32 := Nat.mul_le_mul_right _ charge
    _ ≤ n^2 := sparse
    _ = n * n := pow_two _

/-- The total child potential plus the normalized stripping cost fits the parent.
This is purely numerical; `v i` is the full order of child `i`, including isolates. -/
theorem potential_budget {ι : Type*} [Fintype ι] {n cost : ℕ} (v : ι → ℕ) {C : ℚ}
    (hC : 1 ≤ C) (rank : 33 ≤ selectorEll n) (half : ∀ i, 2 * v i ≤ n)
    (cover : n ≤ ∑ i, v i) (size : (∑ i, v i) ≤ n + 16 * (n / (selectorEll n)^8))
    (hc : cost ≤ n / (selectorEll n)^16) :
    (∑ i, orderPotential (v i)) + (cost : ℚ) / C ≤ orderPotential n := by
  let L := selectorEll n
  let S := ∑ i, v i
  have hL : 0 < L := Nat.succ_pos _
  have hL' : 0 < (L : ℚ) := Nat.cast_pos.mpr hL
  have hcov : n ≤ S := cover
  have hcov' : (n : ℚ) ≤ S := by exact_mod_cast hcov
  have dup : S - n ≤ 16 * (n / L^8) := Nat.sub_le_iff_le_add.mpr (size.trans_eq (Nat.add_comm ..))
  have hc' : cost ≤ n / L^8 := hc.trans (Nat.div_le_div_left
    (Nat.pow_le_pow_right hL (by decide : 8 ≤ 16)) (Nat.pow_pos hL))
  have rate : 33 * L^2 ≤ L^8 := calc
    _ ≤ L^6 * L^2 := Nat.mul_le_mul_right _ (rank.trans (Nat.le_pow (by decide)))
    _ = _ := (pow_add L 6 2).symm
  -- Each duplicated vertex costs at most two units of potential. Even charging
  -- each stripped cycle a full unit, these costs fit `n / L²`.
  have room : (2*(S-n) + cost) * L^2 ≤ n := calc
    _ ≤ (33 * (n / L^8)) * L^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (n / L^8) * (33 * L^2) := by ac_rfl
    _ ≤ (n / L^8) * L^8 := Nat.mul_le_mul_left _ rate
    _ ≤ n := Nat.div_mul_le_self ..
  have paid : 2 * ((S : ℚ) - n) + cost ≤ (n : ℚ) / (L : ℚ)^2 := by
    apply (le_div_iff₀ (pow_pos hL' 2)).mpr
    rw [← Nat.cast_sub hcov]
    exact_mod_cast room
  have child (i : ι) : orderPotential (v i) ≤ (v i : ℚ) * (orderWeight n - 1/(L : ℚ)^2) := by
    obtain hz | hv := Nat.eq_zero_or_pos (v i)
    · simp [hz, orderPotential]
    · have gap : 1/(L : ℚ)^2 ≤ orderWeight n - orderWeight (v i) := orderWeight_gap_of_half hv (half i)
      exact mul_le_mul_of_nonneg_left (by linarith only [gap]) (Nat.cast_nonneg (v i))
  have hs : (∑ i, orderPotential (v i)) ≤ (S : ℚ) * (orderWeight n - 1/(L : ℚ)^2) := calc
    _ ≤ ∑ i, (v i : ℚ) * (orderWeight n - 1/(L : ℚ)^2) := Finset.sum_le_sum fun i _ => child i
    _ = _ := by rw [← Finset.sum_mul, Nat.cast_sum]
  have excess : ((S : ℚ) - n) * orderWeight n ≤ ((S : ℚ) - n) * 2 :=
    mul_le_mul_of_nonneg_left (orderWeight_le_two n) (sub_nonneg.mpr hcov')
  have saving := div_le_div_of_nonneg_right hcov' (pow_pos hL' 2).le
  calc
    _ ≤ (S : ℚ) * (orderWeight n - 1/(L : ℚ)^2) + cost := add_le_add hs (div_le_self (by positivity) hC)
    _ ≤ _ := by
      rw [mul_sub, mul_one_div, orderPotential]
      rw [sub_mul] at excess
      linarith only [excess, paid, saving]

/-- For a bounded initial interval one may enlarge `C` once and pack each edge singly.
This includes the empty vertex type and does not require sparsity or an induction hypothesis. -/
theorem within_initial {V : Type u} [Fintype V] (G : SimpleGraph V) {C : ℚ}
    (hC : (Fintype.card V : ℚ) ≤ C) : Within C G := by
  classical
  let n := Fintype.card V
  have he : G.edgeFinset.card ≤ n^2 :=
    (card_edgeFinset_le_card_choose_two (G := G)).trans (Nat.choose_le_pow n 2)
  refine ⟨_, Packs.edgeFinset G, ?_⟩
  calc
    _ ≤ (n : ℚ)^2 := by exact_mod_cast he
    _ = (n : ℚ) * n := pow_two _
    _ ≤ C * orderPotential n := mul_le_mul hC (le_orderPotential n) (Nat.cast_nonneg n)
      ((Nat.cast_nonneg n).trans hC)

end SparseStep

/-- The large sparse case of the order induction. Recurse only on the assigned
edge graph of each bag, on its actual (possibly overlapping) vertex subtype. -/
theorem within_sparse {V : Type u} [Fintype V] (G : SimpleGraph V) [I : Fintype G.edgeSet]
    {C : ℚ} (hC : 16 ≤ C) (large : 2^64 ≤ selectorEll (Fintype.card V))
    (sparse : G.edgeFinset.card * (selectorEll (Fintype.card V))^32 ≤ (Fintype.card V)^2)
    (ih : Smaller.{u} C (Fintype.card V)) : Within C G := by
  classical
  let n := Fintype.card V
  rw [Subsingleton.elim I G.fintypeEdgeSet] at sparse
  clear I
  change 2^64 ≤ selectorEll n at large
  obtain ⟨ht, hm, hmhalf, hdup⟩ := SparseStep.scales large
  have hn : 0 < n := by omega
  obtain ⟨H, hHG, cost, stripped, charge, short⟩ := exists_strip_long_cycles G (SparseStep.t n)
  have hc := SparseStep.strip_cost hn charge sparse
  obtain ⟨b, P, A, split, sizes, -, lower, upper⟩ :=
    exists_sparse_piece_split H Finset.univ ht short hm (by rw [Finset.card_univ]; change _ ≤ 4*n; omega)
  rw [Finset.card_univ] at lower upper
  let v (i : Fin b) := (P i).card
  have half (i : Fin b) : 2 * v i ≤ n := (Nat.mul_le_mul_left _ (sizes i).2).trans hmhalf
  have children (i : Fin b) : ∃ k : ℕ, Packs (pieceGraph (P i) (A i)).edgeFinset k ∧
      (k : ℚ) ≤ C * orderPotential (v i) := by
    have lt_parent : Fintype.card (P i) < n := by
      rw [Fintype.card_coe]; change v i < n; have := half i; omega
    simpa only [Within, Fintype.card_coe, v] using ih (pieceGraph (P i) (A i)) lt_parent
  choose k hp hk using children
  have residual : Packs H.edgeFinset (∑ i, k i) := by
    simpa only [edgesWithin_univ] using split.packs hp
  refine ⟨_, stripped.sdiff_union residual (edgeFinset_mono hHG), ?_⟩
  have hC1 : 1 ≤ C := by linarith only [hC]
  have hCpos := lt_of_lt_of_le zero_lt_one hC1
  have budget := SparseStep.potential_budget v hC1 ((by decide : 33 ≤ 2^64).trans large) half
    ((Nat.le_add_right _ _).trans lower) (upper.trans (Nat.add_le_add_left hdup _)) hc
  have scaled := mul_le_mul_of_nonneg_left budget hCpos.le
  rw [mul_add, mul_div_cancel₀ _ hCpos.ne'] at scaled
  rw [Nat.cast_add, Nat.cast_sum]
  have sum_cost : (∑ i, (k i : ℚ)) ≤ ∑ i, C * orderPotential (v i) :=
    Finset.sum_le_sum fun i _ => hk i
  rw [← Finset.mul_sum] at sum_cost
  rw [add_comm (cost : ℚ)]
  exact (add_le_add_left sum_cost (cost : ℚ)).trans scaled

/-- Fixed-order-cutoff form, uniform in the universe, vertex type, graph, and coefficient. -/
theorem within_sparse_cutoff {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {C : ℚ} (hC : 16 ≤ C) (hn : 2^(2^64) ≤ Fintype.card V)
    (sparse : G.edgeFinset.card * (selectorEll (Fintype.card V))^32 ≤ (Fintype.card V)^2)
    (ih : Smaller.{u} C (Fintype.card V)) : Within C G :=
  within_sparse G hC (selector_large_of_le hn) sparse ih

end EG184
