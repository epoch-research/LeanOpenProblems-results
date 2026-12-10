import Submission.Statements
import Submission.Recurrence
import Submission.Greedy

/-! # Sparse and coarse bounds for cycle-and-edge partitions -/

namespace EG
open Filter

/-- The power saving in the hereditary edge bound pays for the logarithms in the split. -/
private theorem eventually_sparse_edge_bound : ∀ᶠ n : ℕ in atTop,
    6000 * (n : ℝ) ^ (1.9995 : ℝ) ≤ (n : ℝ) ^ 2 / (Real.log n) ^ 12 := by
  have h : ∀ᶠ x : ℝ in atTop,
      6000 * x ^ (1.9995 : ℝ) ≤ x ^ 2 / (Real.log x) ^ 12 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (isLittleO_log_rpow_rpow_atTop 12 (by norm_num : (0 : ℝ) < 0.0005)).bound
        (by norm_num : (0 : ℝ) < 1 / 6000)] with x hx hlog
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hl : 0 < Real.log x := Real.log_pos hx
    change ‖Real.log x ^ (12 : ℝ)‖ ≤ 1 / 6000 * ‖x ^ (0.0005 : ℝ)‖ at hlog
    rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hl.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hlog
    apply (le_div_iff₀ (pow_pos hl 12)).2
    calc
      _ = (6000 * (Real.log x) ^ 12) * x ^ (1.9995 : ℝ) := by ring
      _ ≤ x ^ (0.0005 : ℝ) * x ^ (1.9995 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hlog]) (Real.rpow_nonneg hx0.le _)
      _ = x ^ 2 := by rw [← Real.rpow_add hx0]; norm_num
  exact h.natCast_atTop

/-- The charged split gives a halving reduction with no retired mass: all children
are again hereditarily sparse, even though their vertex supports may overlap. -/
theorem sparse_proved : SparseClaim := by
  classical
  let size (Q : Vert × Edges) := Q.1.card
  let f (Q : Vert × Edges) : ℝ := cost Q.2
  let valid (Q : Vert × Edges) := On Q.1 Q.2 ∧ Sparsity Q.1 Q.2
  have hr : ∀ᶠ n : ℕ in atTop, Recurrence.ReductionAt size f valid 4 1 n := by
    filter_upwards [eventually_sparse_thresholds, eventually_sparse_edge_bound,
      (Real.tendsto_log_atTop.eventually_ge_atTop 1).natCast_atTop] with n hnum hbound hlog
    rintro ⟨S, E⟩ ⟨hOn, hSp⟩ hn
    change On S E at hOn
    change Sparsity S E at hSp
    change S.card = n at hn
    have hIn : inside E S = E := Finset.filter_eq_self.mpr (fun e he => (hOn e he).2)
    have he := hSp S (Finset.Subset.refl S)
    rw [hIn, hn] at he
    obtain ⟨_, D, _, _, hD, _, hm, hf⟩ :=
      sparse_split_with_fee hnum hOn (by omega) (he.trans hbound)
    have herr (j : ℕ) (hj : 2 ≤ j) : (n : ℝ) / (Real.log n) ^ j ≤ Recurrence.logError n :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos (zero_lt_one.trans_le hlog) 2)
        (pow_le_pow_right₀ hlog hj)
    refine ⟨0, D, le_rfl, ?_, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨hOnQ, hQS, hQE, hhalf⟩ := hD Q hQ
      refine ⟨⟨hOnQ, ?_⟩, hhalf⟩
      intro A hA
      have hsub : inside Q.2 A ⊆ inside E A := Finset.filter_subset_filter _ hQE
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hSp A (hA.trans hQS))
    · rw [hn, mul_div_assoc] at hm
      simpa only [size, sub_zero] using hm.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (herr 5 (by decide)) (by norm_num)))
    · simpa only [f, zero_add, one_mul, Nat.cast_list_sum, List.map_map, Function.comp_def] using
        hf.trans (add_le_add le_rfl (herr 4 (by decide)))
  have hb (Q : Vert × Edges) (hQ : valid Q) : f Q ≤ (size Q : ℝ) ^ 2 := by
    dsimp only [f, size]
    exact_mod_cast cost_le_order_sq hQ.1
  obtain ⟨C, _, hC⟩ := Recurrence.linear_of_reduction hb hr
  exact ⟨C, fun S E hOn hSp => hC (S, E) ⟨hOn, hSp⟩⟩

private theorem edge_card_le_square {S : Vert} {E : Edges} (hOn : On S E) :
    E.card ≤ S.card * S.card := by
  have hsub : E ⊆ S.sym2 := fun e he => Finset.mem_sym2_iff.mpr (hOn e he).2
  apply (Finset.card_le_card hsub).trans
  rw [Finset.sym2_eq_image, ← Finset.card_product]
  exact Finset.card_image_le

/-- Blocks of order at most `b` have at most `b` edges per vertex occurrence. -/
private theorem edge_card_of_blocks (b : ℕ) (D : List (Vert × Edges))
    (hD : ∀ Q ∈ D, On Q.1 Q.2 ∧ Q.1.card ≤ b) :
    (D.toFinset.biUnion Prod.snd).card ≤ b * (D.map (fun Q => Q.1.card)).sum := by
  induction D with
  | nil => simp
  | cons Q D ih =>
    obtain ⟨⟨hOn, hsize⟩, htail⟩ := List.forall_mem_cons.mp hD
    rw [List.toFinset_cons, Finset.biUnion_insert, List.map_cons, List.sum_cons, Nat.mul_add]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add
      ((edge_card_le_square hOn).trans (Nat.mul_le_mul_right _ hsize)) (ih htail))

/-- With `L = t`, the bounded-circumference split has blocks of order at most
`3t` and total order at most `2|S|`. -/
private theorem edge_card_of_short_cycles {S : Vert} {E : Edges} {t : ℕ} (hOn : On S E)
    (ht : 0 < t) (hshort : ∀ l : List ℕ, l.Nodup → 3 ≤ l.length → cycE l ⊆ E → l.length ≤ t) :
    E.card ≤ 6 * S.card * t := by
  obtain ⟨D, hD, _, hcover, hsum⟩ := sparse_split hOn ht ht hshort
  have hmass := hsum.trans (Nat.add_le_add_left (Nat.mul_div_le S.card t) _)
  calc
    E.card = (D.toFinset.biUnion Prod.snd).card := congrArg Finset.card hcover.symm
    _ ≤ (2 * t + t) * (D.map (fun Q => Q.1.card)).sum :=
      edge_card_of_blocks _ D fun Q hQ => ⟨(hD Q hQ).1, (hD Q hQ).2.2⟩
    _ ≤ (2 * t + t) * (S.card + S.card) := Nat.mul_le_mul_left _ hmass
    _ = _ := by ring

/-- In phase `k+1` delete cycles longer than `2^k`. The remainder fits the
edge budget for phase `k`, and the deleted cycles cost at most `12|S|`. -/
private theorem cost_dyadic (k : ℕ) {S : Vert} {E : Edges} (hOn : On S E)
    (hm : E.card ≤ 6 * S.card * 2 ^ k) : cost E ≤ 12 * S.card * (k + 1) := by
  induction k generalizing E with
  | zero =>
    simp only [pow_zero, mul_one] at hm
    simpa only [Nat.zero_add, mul_one] using
      (cost_le_card E).trans (hm.trans (by omega : 6 * S.card ≤ 12 * S.card))
  | succ k ih =>
    have ht : 0 < (2 : ℕ) ^ k := pow_pos (by decide) _
    obtain ⟨D, F, h⟩ := remove_long_cycles E (2 ^ k)
    have onF : On S F := fun e he => hOn e (h.remainder_subset he)
    have budget : E.card ≤ (12 * S.card) * 2 ^ k := hm.trans_eq (by rw [pow_succ]; ring)
    have fee : D.card ≤ 12 * S.card := (h.count_le ht).trans
      ((Nat.div_le_div_right budget).trans_eq (Nat.mul_div_cancel _ ht))
    calc
      cost E ≤ cost F + D.card := h.cost_le_remainder
      _ ≤ 12 * S.card * (k + 1) + 12 * S.card :=
        Nat.add_le_add (ih onF (edge_card_of_short_cycles onF ht h.short)) fee
      _ = _ := by ring

/-- There are at most `log₂ |S| + 2` linear-cost phases. Absorb their number
into a constant times `|S|^0.005`. -/
theorem rough_proved : RoughClaim := by
  refine ⟨12 * (200 / Real.log 2 + 2), ?_⟩
  intro S E hOn
  let n := S.card
  change (cost E : ℝ) ≤ 12 * (200 / Real.log 2 + 2) * (n : ℝ) ^ (1.005 : ℝ)
  have edges : E.card ≤ n * n := edge_card_le_square hOn
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hc : cost E = 0 := Nat.le_zero.mp (by simpa [hn] using (cost_le_card E).trans edges)
    simp [hn, hc, Real.zero_rpow (by norm_num : (1.005 : ℝ) ≠ 0)]
  have hm : E.card ≤ 6 * n * 2 ^ (n.log2 + 1) :=
    edges.trans (Nat.mul_le_mul (by omega) Nat.lt_log2_self.le)
  have hc : cost E ≤ 12 * n * (n.log2 + 2) := cost_dyadic (n.log2 + 1) hOn hm
  have log_bound : (n.log2 : ℝ) ≤ (200 / Real.log 2) * (n : ℝ) ^ (0.005 : ℝ) := calc
    _ ≤ Real.log n / Real.log 2 := Real.log2_le_logb n
    _ ≤ ((n : ℝ) ^ (0.005 : ℝ) / 0.005) / Real.log 2 := div_le_div_of_nonneg_right
      (Real.log_natCast_le_rpow_div n (by norm_num)) (Real.log_pos (by norm_num)).le
    _ = _ := by ring
  have hone : 1 ≤ (n : ℝ) ^ (0.005 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have phases : (n.log2 : ℝ) + 2 ≤ (200 / Real.log 2 + 2) * (n : ℝ) ^ (0.005 : ℝ) := by
    rw [add_mul]; linarith only [log_bound, hone]
  calc
    (cost E : ℝ) ≤ 12 * (n : ℝ) * ((n.log2 : ℝ) + 2) := by exact_mod_cast hc
    _ ≤ 12 * (n : ℝ) * ((200 / Real.log 2 + 2) * (n : ℝ) ^ (0.005 : ℝ)) :=
      mul_le_mul_of_nonneg_left phases (by positivity)
    _ = _ := by
      rw [show (1.005 : ℝ) = 0.005 + 1 by norm_num, Real.rpow_add_one (Nat.cast_pos.mpr hn).ne']
      ring

end EG
