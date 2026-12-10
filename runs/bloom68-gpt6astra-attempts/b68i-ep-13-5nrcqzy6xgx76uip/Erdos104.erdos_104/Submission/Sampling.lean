import Submission.Richness

/-!
# Sampling down to exactly three points on a unit circle

These lemmas count subsets, rather than invoking an unproved geometric estimate.
They show that it suffices to bound the number of circles containing exactly three
input points. Other circles of the same configuration may still have higher richness;
no global richness cap or definable extraction theorem is claimed.
-/

open Filter EuclideanGeometry

namespace Erdos104Aux

/-- A prescribed intersection with `U` is realized by at least `2^(|P|-|U|)` subsets. -/
lemma card_subsets_inter_eq_lower {α : Type*} [DecidableEq α] (P U T : Finset α)
    (hUP : U ⊆ P) (hTU : T ⊆ U) :
    2 ^ (P.card - U.card) ≤ (P.powerset.filter (fun Q => Q ∩ U = T)).card := by
  rw [← Finset.card_sdiff_of_subset hUP, ← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun R => T ∪ R)
  · intro R hR
    have hR' := Finset.mem_powerset.mp hR
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      exact Finset.union_subset (hTU.trans hUP) (hR'.trans Finset.sdiff_subset)
    · ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxU⟩
        · exact hx
        · exact False.elim ((Finset.mem_sdiff.mp (hR' hx)).2 hxU)
      · intro hx
        exact ⟨Or.inl hx, hTU hx⟩
  · intro R hR S hS heq
    have hdisj (V : Finset α) (hV : V ∈ (P \ U).powerset) : Disjoint T V := by
      apply Finset.disjoint_left.mpr
      intro x hxT hxV
      exact (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hV) hxV)).2 (hTU hxT)
    have := congrArg (fun V => V \ T) heq
    simpa only [Finset.union_sdiff_cancel_left (hdisj R hR),
      Finset.union_sdiff_cancel_left (hdisj S hS)] using this

open Classical in
/-- The points of the configuration lying on a specified sphere. -/
noncomputable def incidentPoints (P : Finset E) (s : Sphere E) : Finset E :=
  P.filter (fun p => p ∈ s)

lemma incidentPoints_card (P : Finset E) (s : Sphere E) :
    (incidentPoints P s).card = {p ∈ (P : Set E) | p ∈ s}.ncard := by
  simp only [incidentPoints, ← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe]

lemma mem_low_four_iff (P : Finset E) (s : Sphere E) :
    s ∈ lowQualifying P 4 ↔ s.radius = 1 ∧ (incidentPoints P s).card = 3 := by
  rw [incidentPoints_card]
  change ((s.radius = 1 ∧ 3 ≤ _) ∧ ¬ ((s.radius = 1 ∧ 3 ≤ _) ∧ 4 ≤ _)) ↔ _
  constructor
  · intro h
    have hn : ¬ 4 ≤ {p ∈ (P : Set E) | p ∈ s}.ncard := fun hn => h.2 ⟨h.1, hn⟩
    exact ⟨h.1.1, by omega⟩
  · rintro ⟨hr, hn⟩
    refine ⟨⟨hr, hn.ge⟩, fun h => ?_⟩
    have h4 := h.2
    rw [hn] at h4
    omega

open Classical in
/-- A qualifying circle appears as an exactly-three-point circle in many subsets. -/
lemma qualifying_subset_samples (P : Finset E) (s : Sphere E) (hs : s ∈ qualifying P) :
    2 ^ (P.card - (incidentPoints P s).card) ≤
      (P.powerset.filter (fun Q => s ∈ lowQualifying Q 4)).card := by
  let U := incidentPoints P s
  have hUP : U ⊆ P := Finset.filter_subset _ _
  have hU : 3 ≤ U.card := by
    simpa only [U, incidentPoints_card] using hs.2
  obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq hU
  apply (card_subsets_inter_eq_lower P U T hUP hTU).trans
  apply Finset.card_le_card
  intro Q hQ
  obtain ⟨hQ, hQT⟩ := Finset.mem_filter.mp hQ
  refine Finset.mem_filter.mpr ⟨hQ, (mem_low_four_iff Q s).mpr ⟨hs.1, ?_⟩⟩
  have heq : incidentPoints Q s = Q ∩ U := by
    ext x
    simp only [incidentPoints, Finset.mem_filter, Finset.mem_inter, U]
    exact ⟨fun h => ⟨h.1, (Finset.mem_powerset.mp hQ) h.1, h.2⟩,
      fun h => ⟨h.1, h.2.2⟩⟩
  rw [heq, hQT, hT]

open Classical in
/-- Counting circle/subset pairs transfers every fixed richness cutoff to the
exactly-three-point count, with loss at most `2^k`. -/
lemma sampling_inequality (P : Finset E) (k : ℕ) :
    (lowQualifying P k).ncard * 2 ^ P.card ≤
      2 ^ k * ∑ Q ∈ P.powerset, (lowQualifying Q 4).ncard := by
  let S := (lowQualifying_finite P k).toFinset
  let r : Sphere E → Finset E → Prop := fun s Q => s ∈ lowQualifying Q 4
  have hlocal (s : Sphere E) (hs : s ∈ S) :
      2 ^ P.card ≤ 2 ^ k * (P.powerset.bipartiteAbove r s).card := by
    have hs' : s ∈ lowQualifying P k := (lowQualifying_finite P k).mem_toFinset.mp hs
    have hsample := qualifying_subset_samples P s hs'.1
    have hbound : (incidentPoints P s).card ≤ k := by
      have hnot : ¬ k ≤ (incidentPoints P s).card := by
        intro h
        apply hs'.2
        exact ⟨hs'.1, by simpa only [incidentPoints_card] using h⟩
      omega
    have hcard : (incidentPoints P s).card ≤ P.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    calc
      2 ^ P.card = 2 ^ (incidentPoints P s).card *
          2 ^ (P.card - (incidentPoints P s).card) := by
        rw [← pow_add, Nat.add_sub_of_le hcard]
      _ ≤ 2 ^ k * (P.powerset.bipartiteAbove r s).card :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hbound) hsample
  have hupper (Q : Finset E) :
      (S.bipartiteBelow r Q).card ≤ (lowQualifying Q 4).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (lowQualifying_finite Q 4)]
    apply Finset.card_le_card
    intro s hs
    exact (lowQualifying_finite Q 4).mem_toFinset.mpr
      ((Finset.mem_bipartiteBelow r).mp hs).2
  calc
    _ = ∑ s ∈ S, 2 ^ P.card := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Set.ncard_eq_toFinset_card _ (lowQualifying_finite P k)]
      rfl
    _ ≤ ∑ s ∈ S, 2 ^ k * (P.powerset.bipartiteAbove r s).card :=
      Finset.sum_le_sum hlocal
    _ = 2 ^ k * ∑ Q ∈ P.powerset, (S.bipartiteBelow r Q).card := by
      rw [← Finset.mul_sum, Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun Q _ => hupper Q)

/-- A uniform real bound on the exact-three counts of subsets transfers to `P`. -/
lemma low_count_le_of_subset_bound (P : Finset E) (k : ℕ) (B : ℝ)
    (hB : ∀ Q ⊆ P, ((lowQualifying Q 4).ncard : ℝ) ≤ B) :
    ((lowQualifying P k).ncard : ℝ) ≤ (2 : ℝ) ^ k * B := by
  have hs : ((lowQualifying P k).ncard : ℝ) * (2 : ℝ) ^ P.card ≤
      (2 : ℝ) ^ k * ∑ Q ∈ P.powerset, ((lowQualifying Q 4).ncard : ℝ) := by
    exact_mod_cast sampling_inequality P k
  have hu : (∑ Q ∈ P.powerset, ((lowQualifying Q 4).ncard : ℝ)) ≤
      (2 : ℝ) ^ P.card * B := by
    calc
      _ ≤ ∑ _Q ∈ P.powerset, B :=
        Finset.sum_le_sum fun Q hQ => hB Q (Finset.mem_powerset.mp hQ)
      _ = _ := by simp [Finset.card_powerset]
  apply (mul_le_mul_iff_left₀ (show 0 < (2 : ℝ) ^ P.card by positivity)).mp
  calc
    _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ P.card * B) :=
      hs.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    _ = _ := by ring

lemma low_count_le_square (P : Finset E) (k : ℕ) :
    ((lowQualifying P k).ncard : ℝ) ≤ (P.card : ℝ) ^ 2 := by
  have hl : ((lowQualifying P k).ncard : ℝ) ≤ ((qualifying P).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard (lowQualifying_subset P k) (qualifying_finite P))
  have hq := (Nat.cast_le.mpr (count_le_maximum P)).trans (maximum_le_quadratic P.card)
  nlinarith [sq_nonneg (P.card : ℝ)]

/-- The original conjecture is equivalent to the same uniform estimate just for circles
containing exactly three input points. No bound for that remaining case is assumed here. -/
theorem maximum_isLittleO_iff_exact_three :
    ((fun n : ℕ => ((sSup (counts n) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset E, N ≤ P.card →
      ((lowQualifying P 4).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  rw [maximum_isLittleO_iff_low_richness]
  constructor
  · exact fun h => h 4
  · intro h k ε hε
    let δ : ℝ := ε / (2 * (2 : ℝ) ^ k)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδeq : (2 : ℝ) ^ k * δ = ε / 2 := by
      dsimp [δ]
      field_simp
    obtain ⟨N, hN⟩ := h δ hδ
    obtain ⟨M, hM⟩ := exists_nat_gt
      (max (1 : ℝ) ((2 : ℝ) ^ k * (N : ℝ) ^ 2 / (ε / 2)))
    refine ⟨M, fun P hP => ?_⟩
    have hMP : (M : ℝ) ≤ P.card := Nat.cast_le.mpr hP
    have hp1 : (1 : ℝ) ≤ P.card := (le_max_left _ _).trans (hM.le.trans hMP)
    have hpnonneg : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    have hsmall : (2 : ℝ) ^ k * (N : ℝ) ^ 2 ≤ (ε / 2) * (P.card : ℝ) ^ 2 := by
      have hc : (2 : ℝ) ^ k * (N : ℝ) ^ 2 / (ε / 2) < (P.card : ℝ) :=
        ((le_max_right _ _).trans_lt hM).trans_le hMP
      have hc' := (div_lt_iff₀ (half_pos hε)).mp hc
      have hsquare : (P.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by nlinarith
      have hm := mul_le_mul_of_nonneg_left hsquare (le_of_lt (half_pos hε))
      nlinarith
    have hbound : ((lowQualifying P k).ncard : ℝ) ≤
        (2 : ℝ) ^ k * (δ * (P.card : ℝ) ^ 2 + (N : ℝ) ^ 2) := by
      apply low_count_le_of_subset_bound
      intro Q hQP
      have hQP' : (Q.card : ℝ) ≤ P.card := Nat.cast_le.mpr (Finset.card_le_card hQP)
      have hQnonneg : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
      by_cases hQN : N ≤ Q.card
      · have hb := hN Q hQN
        have hsq : (Q.card : ℝ) ^ 2 ≤ (P.card : ℝ) ^ 2 := by nlinarith
        have hm := mul_le_mul_of_nonneg_left hsq (le_of_lt hδ)
        nlinarith [sq_nonneg (N : ℝ)]
      · have hQN' : (Q.card : ℝ) ≤ N := Nat.cast_le.mpr (by omega : Q.card ≤ N)
        have hb := low_count_le_square Q 4
        have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        have hpos : 0 ≤ δ * (P.card : ℝ) ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
        nlinarith
    calc
      _ ≤ (2 : ℝ) ^ k * (δ * (P.card : ℝ) ^ 2 + (N : ℝ) ^ 2) := hbound
      _ = (ε / 2) * (P.card : ℝ) ^ 2 + (2 : ℝ) ^ k * (N : ℝ) ^ 2 := by
        rw [mul_add, ← mul_assoc, hδeq]
      _ ≤ ε * (P.card : ℝ) ^ 2 := by linarith

/-- An asymptotically quadratic family of exactly-three-point circles would also suffice
for a disproof. This is a characterization, not an existence assertion. -/
theorem not_maximum_isLittleO_iff_exact_three :
    (¬ ((fun n : ℕ => ((sSup (counts n) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ P : Finset E, N ≤ P.card ∧
      ε * (P.card : ℝ) ^ 2 < ((lowQualifying P 4).ncard : ℝ) := by
  rw [maximum_isLittleO_iff_exact_three]
  push Not
  rfl

end Erdos104Aux
