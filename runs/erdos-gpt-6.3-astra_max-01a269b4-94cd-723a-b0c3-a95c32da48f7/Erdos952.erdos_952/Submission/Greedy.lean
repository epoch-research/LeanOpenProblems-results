import Submission.Experiment
/-! Construction of groups and prefix estimates. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h l m : ℕ} {I J : Finset SP} {z : Path}

private theorem chain_congr {P D : Pref} (hc : Chain P J) (he : ∀ i ∈ J, P i = D i) :
    Chain D J := by
  induction hc with
  | empty => exact .empty
  | @push J i _ hi hp ih =>
    exact .push (ih fun b hb ↦ he b (mem_insert_of_mem hb)) hi
      ((he i (mem_insert_self ..)).symm.trans hp)

/-- The exceptional allowance `a` is shared by all groups, not reset at a new prefix. -/
private def penReserve (ε a : ℝ) (U : Finset SP) := ε * U.card + min a (U.card : ℝ)

private theorem pen_charge {ε a p : ℝ} {A B : Finset SP} (he : 0 ≤ ε)
    (hs : A.card + 1 = B.card) (hp : p ≤ ε ∨ p ≤ 1 ∧ (B.card:ℝ) ≤ a) :
    p + penReserve ε a A ≤ penReserve ε a B := by
  have h : (A.card:ℝ) + 1 = B.card := by exact_mod_cast hs
  unfold penReserve
  rcases hp with hp | ⟨hp, hb⟩
  · have hmin := min_le_min_left a (show (A.card:ℝ) ≤ B.card by linarith only [h])
    linear_combination hp + hmin + ε * h
  · rw [min_eq_right hb]
    linear_combination hp + he + min_le_right a (A.card:ℝ) + (ε + 1) * h

/-- Appending `k` coordinates consumes at most the decrease in the reserve. -/
private theorem greedy_chain {a ε : ℝ} (he : 0 ≤ ε) (pen : Finset SP → SP → ℝ)
    (p1 : ∀ J ⊆ I, J.card < m → ∀ i ∈ I, i ∉ J → pen J i ≤ 1)
    (step : ∀ U ⊆ I, ∀ J ⊆ I, Disjoint J U → J.card < m →
      a < (U.card:ℝ) → ∃ i ∈ U, pen J i ≤ ε)
    {U : Finset SP} (hU : U ⊆ I) (k : ℕ) (hk : k ≤ U.card) (hkm : k ≤ m) :
    ∃ (J : Finset SP) (P : Pref), J ⊆ U ∧ J.card = k ∧ Chain P J ∧
      (∑ i ∈ J, pen (P i) i) + penReserve ε a (U \ J) ≤ penReserve ε a U := by
  induction k with
  | zero =>
    refine ⟨∅, fun _ ↦ ∅, empty_subset _, card_empty, .empty, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨J, P, hJ, hj, hc, hcost⟩ := ih (by omega) (by omega)
    have hjm : J.card < m := by omega
    obtain ⟨i, hi, hpen⟩ : ∃ i ∈ U \ J,
        pen J i ≤ ε ∨ pen J i ≤ 1 ∧ ((U \ J).card:ℝ) ≤ a := by
      by_cases h : a < ((U \ J).card:ℝ)
      · obtain ⟨i, hi, hp⟩ := step _ (sdiff_subset.trans hU) J (hJ.trans hU) disjoint_sdiff hjm h
        exact ⟨i, hi, .inl hp⟩
      · obtain ⟨i, hi⟩ : (U \ J).Nonempty :=
          card_pos.mp (by rw [card_sdiff_of_subset hJ]; omega)
        obtain ⟨hiU, hn⟩ := mem_sdiff.mp hi
        exact ⟨i, hi, .inr ⟨p1 J (hJ.trans hU) hjm i (hU hiU) hn, le_of_not_gt h⟩⟩
    obtain ⟨hiU, hn⟩ := mem_sdiff.mp hi
    have hsize : (U \ insert i J).card + 1 = (U \ J).card := by
      rw [card_sdiff_of_subset (insert_subset hiU hJ), card_insert_of_notMem hn,
        card_sdiff_of_subset hJ]
      omega
    let D : Pref := fun b ↦ if b = i then J else P b
    have old (b) (hb : b ∈ J) : P b = D b := (if_neg (ne_of_mem_of_not_mem hb hn)).symm
    have new : D i = J := if_pos rfl
    refine ⟨insert i J, D, insert_subset hiU hJ, by rw [card_insert_of_notMem hn, hj],
      .push (chain_congr hc old) hn new, ?_⟩
    have hs : ∑ b ∈ J, pen (D b) b = ∑ b ∈ J, pen (P b) b :=
      sum_congr rfl fun b hb ↦ by rw [old b hb]
    rw [sum_insert hn, new, hs]
    linarith only [hcost, pen_charge he hsize hpen]

/-- Split off groups of size `m`, with only the last group possibly smaller. -/
private theorem greedy_cover {a ε : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m)
    (pen : Finset SP → SP → ℝ)
    (build : ∀ U ⊆ I, ∃ (J : Finset SP) (P : Pref), J ⊆ U ∧ J.card = min m U.card ∧
      Chain P J ∧ (∑ i ∈ J, pen (P i) i) + penReserve ε a (U \ J) ≤ penReserve ε a U)
    (U : Finset SP) (hU : U ⊆ I) :
    ∃ D : Pref, Groups U m D ∧ ∑ i ∈ U, pen (D i) i ≤ penReserve ε a U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨J, P, hJ, hj, hc, hcost⟩ := build U hU
    by_cases hsmall : U.card ≤ m
    · rw [min_eq_right hsmall] at hj
      have heq := eq_of_subset_of_card_le hJ hj.ge
      subst J
      refine ⟨P, ⟨{U}, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simpa using hc
      · rw [coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
      · simp
      · simp
      · simpa [penReserve, min_eq_right ha] using hcost
    rw [min_eq_left (le_of_not_ge hsmall)] at hj
    have hlt : U \ J ⊂ U := by
      refine ⟨sdiff_subset, fun h ↦ ?_⟩
      have := card_le_card h
      rw [card_sdiff_of_subset hJ] at this
      omega
    obtain ⟨B, ⟨Cs, hBs, hdis, hUnion, hcount⟩, hBcost⟩ := ih _ hlt (sdiff_subset.trans hU)
    let D : Pref := fun i ↦ if i ∈ J then P i else B i
    have hP (i) (hi : i ∈ J) : P i = D i := (if_pos hi).symm
    have hB (i) (hi : i ∈ U \ J) : B i = D i := (if_neg (mem_sdiff.mp hi).2).symm
    have hsub (T) (hT : T ∈ Cs) : T ⊆ U \ J := by
      rw [← hUnion]; exact subset_biUnion_of_mem id hT
    refine ⟨D, ⟨insert J Cs, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro T hT
      rcases mem_insert.mp hT with rfl | hT
      · exact chain_congr hc hP
      exact chain_congr (hBs T hT) (fun i hi ↦ hB i (hsub T hT hi))
    · rw [coe_insert]
      exact hdis.insert fun T hT _ ↦ disjoint_of_subset_right (hsub T hT) disjoint_sdiff
    · rw [biUnion_insert, hUnion, id_eq, union_sdiff_of_subset hJ]
    · refine (Nat.mul_le_mul_right m (card_insert_le J Cs)).trans ?_
      rw [Nat.add_mul, one_mul]
      have := card_sdiff_add_card_eq_card hJ
      omega
    · rw [← sum_sdiff hJ, add_comm]
      refine le_trans (add_le_add ?_ (le_trans ?_ hBcost)) hcost
      · exact sum_le_sum fun i hi ↦ by rw [hP i hi]
      · exact sum_le_sum fun i hi ↦ by rw [hB i hi]

/-- Select low-penalty coordinates until ≤δ * n remain. -/
theorem greedy {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε) (hm : 1 ≤ m)
    (pen : Finset SP → SP → ℝ)
    (p1 : ∀ J ⊆ I, J.card < m → ∀ i ∈ I, i ∉ J → pen J i ≤ 1)
    (step : ∀ U ⊆ I, ∀ J ⊆ I, Disjoint J U → J.card < m →
      δ * I.card < (U.card:ℝ) → ∃ i ∈ U, pen J i ≤ ε) :
    ∃ D : Pref, Groups I m D ∧ (𝔼 i ∈ I, pen (D i) i) ≤ ε+δ := by
  have ha : 0 ≤ δ * I.card := by positivity
  obtain ⟨D, hD, hp⟩ := greedy_cover ha hm pen
    (fun U hU ↦ greedy_chain he pen p1 step hU (min m U.card) (min_le_right ..) (min_le_left ..))
    I (Subset.refl _)
  refine ⟨D, hD, ?_⟩
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [hI, expect_empty]; positivity
  rw [avg_le_sum hI]
  refine hp.trans ?_
  unfold penReserve
  linarith only [min_le_left (δ * I.card) (I.card:ℝ)]

/-- Number of cells defined by a small prefix. -/
theorem prior_card (hI : Band j I) (hJ : J ⊆ I) (l : ℕ) (z : Path) (M : Mask) :
    ((times l).image (prior z M J)).card ≤ 2^((j+2)*J.card) := by
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_pi, pow_mul]
  calc
    _ ≤ ∏ _i : J, (2:ℕ)^(j+2) := by
      refine prod_le_prod' fun i _ ↦ ?_
      simp only [Fintype.card_prod, F, ZMod.card, Fintype.card_bool]
      rw [pow_succ]
      exact Nat.mul_le_mul_right 2 (hI i (hJ i.property)).2.le
    _ = _ := by simp

private theorem groups_scale (sc : Scale K j h) (u : ℕ) :
    2 * (1000 * ((u:ℝ) + Real.log K + 1)) + 1000 * ((j:ℝ)+1) * ((u:ℝ)+1) ≤
      E (5*(h:ℤ)) * ((u:ℝ)+1) := by
  have hc : 6000 * E h ≤ E (5*(h:ℤ)) := by
    have h6 : (6000:ℝ) ≤ E 13 := by norm_num [E]
    refine (mul_le_mul_of_nonneg_right h6 (E_nonneg _)).trans ?_
    rw [E_mul, E_le]
    have := sc.hbig
    omega
  have hlog := (Real.log_le_self (by positivity)).trans sc.KE
  have hone : 1 ≤ E h := one_le_E (by omega)
  have hu : (0:ℝ) ≤ u := Nat.cast_nonneg u
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  linarith only [hlog, sc.jE, hone, hu, mul_le_mul_of_nonneg_right sc.jE hu,
    mul_le_mul_of_nonneg_right hone hu]

/-- Absolute mean bound for costs, using groups and `chain_transport`, here passed
as `bound` hypothesis so modules can compile independently. -/
theorem groups_cost {D : Pref} {M : Mask} {u : ℕ} (sc : Scale K j h)
    (hI : Band j I) (gr : Groups I m D) (hm : 1 ≤ m) (hmi : m ≤ I.card)
    (hM : regular I l M m) (hu : u ≤ l)
    (bound : ∀ J ⊆ I, Chain D J → ∑ i ∈ J, cost l u (predict l z M D) i ≤
      1000 * ((u:ℝ) + Real.log K + 1) + 1000 * ((j:ℝ)+1) *
        (𝔼 t ∈ times l, 𝔼 s ∈ blk u t, (changes J M s t : ℝ))) :
    (𝔼 i ∈ I, cost l u (predict l z M D) i) ≤ E (5*(h:ℤ)) * ((u:ℝ)+1) / m := by
  have _ := hI -- The band condition is only needed to obtain the chain estimate.
  obtain ⟨Cs, hCs, hdis, hUnion, hn⟩ := gr
  have hsub (J) (hJ : J ∈ Cs) : J ⊆ I := by
    rw [← hUnion]; exact subset_biUnion_of_mem id hJ
  have total (f : SP → ℝ) : ∑ i ∈ I, f i = ∑ J ∈ Cs, ∑ i ∈ J, f i := by
    rw [← hUnion]; exact sum_biUnion hdis
  -- Count flipped bits over the whole partition before applying regularity.
  have hchanges : (∑ J ∈ Cs, 𝔼 t ∈ times l, 𝔼 s ∈ blk u t, (changes J M s t : ℝ)) * m ≤
      I.card * ((u:ℝ)+1) := by
    rw [← expect_sum_comm, expect_mul]
    refine expect_le (times_ne l) fun t ht ↦ ?_
    rw [← expect_sum_comm, expect_mul]
    refine expect_le (blk_ne u t) fun s hs ↦ ?_
    have heq : (∑ J ∈ Cs, (changes J M s t : ℝ)) = (changes I M s t : ℝ) := by
      simp only [changes, ← sum_boole]
      exact (total _).symm
    rw [heq]
    exact hM u hu t ht s hs
  have hcount : (Cs.card:ℝ) * m ≤ 2 * I.card := by
    exact_mod_cast (show Cs.card * m ≤ 2 * I.card by omega)
  have hcost := sum_le_sum (s := Cs) fun J hJ ↦ bound J (hsub J hJ) (hCs J hJ)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hcost
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast sc.hK)
  rw [avg_le_sum (card_pos.mp (hm.trans hmi)), total, ← mul_div_assoc, le_div_iff₀ hmp]
  refine (mul_le_mul_of_nonneg_right hcost hmp.le).trans ?_
  rw [add_mul, mul_right_comm (Cs.card:ℝ) _ (m:ℝ), mul_assoc (1000 * ((j:ℝ)+1))]
  refine (add_le_add (mul_le_mul_of_nonneg_right hcount (by positivity))
    (mul_le_mul_of_nonneg_left hchanges (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (groups_scale sc u) (Nat.cast_nonneg I.card)]
end Moat
