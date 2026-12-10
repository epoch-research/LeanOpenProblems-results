import Submission.Core

/-! # Weighted deterministic multiple hitting

At each layer, only the demands that still need a hit are covered. Their
residual neighborhoods have size at least `M-t+1`. An efficient item exists
by double counting, and the price of the demands it removes is bounded by
the corresponding difference of harmonic numbers. All weights may be real
and nonnegative (in particular, zero-cost items are allowed).
-/

namespace EG
namespace Reserve

private lemma harmonic_mono : Monotone (fun n : ℕ ↦ (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro n; rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
  exact le_add_of_nonneg_right (by positivity)

private lemma harmonic_charge (m l n : ℕ) (hl : m+l ≤ n) :
    (harmonic m : ℝ) + (l:ℝ)/n ≤ harmonic (m+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h₁ := ih (by omega)
    have h₂ : (1:ℝ) / n ≤ 1 / (m+l+1 : ℕ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl)
    rw [show m + (l+1) = (m+l)+1 by omega, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_succ l, add_div, ← one_div]
    linarith

/-- Work only with items that hit at least one pending demand; this avoids
any strict positivity assumption on weights. -/
private lemma efficient {ι α : Type*} [DecidableEq α] (I : Finset ι) (T : Finset α)
    (N : ι → Finset α) (w : α → ℝ) {D : ℕ} (hD : 0 < D) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ z ∈ T, 0 ≤ w z) (hW : ∑ z ∈ T, w z ≤ C*D)
    (hi : I.Nonempty) (hn : ∀ i ∈ I, D ≤ (T ∩ N i).card) :
    ∃ z ∈ T, 0 < (I.filter (fun i ↦ z ∈ N i)).card ∧
      w z * I.card ≤ C*(I.filter (fun i ↦ z ∈ N i)).card := by
  classical
  let hit z := I.filter (fun i ↦ z ∈ N i)
  let U := T.filter fun z ↦ 0 < (hit z).card
  have inc (i) (hi' : i ∈ I) : T ∩ N i ⊆ U.bipartiteAbove (fun a b ↦ b ∈ N a) i := by
    intro z hz; obtain ⟨hT, hN⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hT, Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi',hN⟩⟩⟩, hN⟩
  have many (i) (hi' : i ∈ I) := (hn i hi').trans (Finset.card_le_card (inc i hi'))
  have cnt : I.card * D ≤ ∑ z ∈ U, (hit z).card := by
    change _ ≤ ∑ z ∈ U, (I.bipartiteBelow (fun a b ↦ b ∈ N a) z).card
    rw [← Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    simpa using Finset.sum_le_sum many
  have hU : U.Nonempty := by
    obtain ⟨i, hii⟩ := hi
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (hD.trans_le (many i hii))
    exact ⟨z,(Finset.mem_filter.mp hz).1⟩
  have paid : ∑ z ∈ U, w z ≤ C*D :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun z hz _ ↦ hw z hz)).trans hW
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty hU (fun z hz ↦ h z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
  change ∑ z ∈ U, C * ((hit z).card : ℝ) < ∑ z ∈ U, w z * I.card at hs
  rw [← Finset.mul_sum, ← Finset.sum_mul] at hs
  have cnt' : (I.card : ℝ) * D ≤ ∑ z ∈ U, ((hit z).card : ℝ) := by exact_mod_cast cnt
  have a := mul_le_mul_of_nonneg_left cnt' hC
  have b := mul_le_mul_of_nonneg_right paid (Nat.cast_nonneg I.card : (0:ℝ) ≤ I.card)
  linarith only [a, b, hs]

private lemma cover {ι α : Type*} [DecidableEq α] (I : Finset ι) (T : Finset α)
    (N : ι → Finset α) (w : α → ℝ) {D : ℕ} (hD : 0 < D) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ z ∈ T, 0 ≤ w z) (hW : ∑ z ∈ T, w z ≤ C*D)
    (hn : ∀ i ∈ I, D ≤ (T ∩ N i).card) :
    ∃ Z ⊆ T, (∀ i ∈ I, (Z ∩ N i).Nonempty) ∧ ∑ z ∈ Z, w z ≤ C*harmonic I.card := by
  classical
  by_cases hi : I.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hi]; exact ⟨∅, by simp⟩
  obtain ⟨z, hz, pos, gain⟩ := efficient I T N w hD hC hw hW hi hn
  let B := I.filter fun i ↦ z ∈ N i
  let J := I \ B
  have sumc : J.card + B.card = I.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  obtain ⟨Z, hZ, hit, bill⟩ := cover J T N w hD hC hw hW (fun i hii ↦ hn i (Finset.mem_sdiff.mp hii).1)
  refine ⟨insert z Z, Finset.insert_subset hz hZ, ?_, ?_⟩
  · intro i hii
    by_cases him : z ∈ N i
    · exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_insert_self .., him⟩⟩
    · exact (hit i (Finset.mem_sdiff.mpr ⟨hii, by simp [B, him]⟩)).mono
        (Finset.inter_subset_inter (Finset.subset_insert ..) Finset.Subset.rfl)
  · have a : ∑ y ∈ insert z Z, w y ≤ w z + ∑ y ∈ Z, w y := by
      by_cases hm : z ∈ Z
      · simp [Finset.insert_eq_of_mem hm, hw z hz]
      · exact (Finset.sum_insert hm).le
    have hh := harmonic_charge J.card B.card I.card sumc.le
    rw [sumc] at hh
    have hp : (0:ℝ) < I.card := by exact_mod_cast Finset.card_pos.mpr hi
    have price : w z ≤ C*((B.card:ℝ)/I.card) := by
      rw [← mul_div_assoc, le_div_iff₀ hp]; exact gain
    calc _ ≤ w z + ∑ y ∈ Z, w y := a
         _ ≤ C*((B.card:ℝ)/I.card) + C*harmonic J.card := add_le_add price bill
         _ = C*((harmonic J.card:ℝ) + (B.card:ℝ)/I.card) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hh hC
termination_by I.card
decreasing_by change J.card < I.card; change 0 < B.card at pos; omega

end Reserve

/-- Weighted multiple transversal with the harmonic-number bound. `N i` may
extend beyond the purchasable items `T`. The `t` hits in each demand are distinct. -/
theorem weighted_multiple_hitting {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (T : Finset α) (N : ι → Finset α) (w : α → ℝ) {M t : ℕ}
    (ht : t ≤ M) (hw : ∀ z ∈ T, 0 ≤ w z) (hn : ∀ i ∈ I, M ≤ (T ∩ N i).card) :
    ∃ Z ⊆ T, (∀ i ∈ I, t ≤ (Z ∩ N i).card) ∧
      ∑ z ∈ Z, w z ≤ (t:ℝ) * (∑ z ∈ T, w z) / (M-t+1 : ℕ) * harmonic I.card := by
  classical
  let D := M-t+1
  let C : ℝ := (∑ z ∈ T, w z) / D
  have hD : 0 < D := by dsimp [D]; omega
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hW : C*(D:ℝ) = ∑ z ∈ T, w z := div_mul_cancel₀ _ hD'.ne'
  have hC : 0 ≤ C := div_nonneg (Finset.sum_nonneg hw) hD'.le
  have layers (j : ℕ) (hj : j ≤ t) : ∃ Z ⊆ T, (∀ i ∈ I, j ≤ (Z ∩ N i).card) ∧
      ∑ z ∈ Z, w z ≤ (j:ℝ) * (C*harmonic I.card) := by
    induction j with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨Z, hZ, hits, bill⟩ := ih (by omega)
      let J := I.filter fun i ↦ (Z ∩ N i).card < j+1
      let U := T \ Z
      have hn' (i) (hii : i ∈ J) : D ≤ (U ∩ N i).card := by
        obtain ⟨hi, hj'⟩ := Finset.mem_filter.mp hii
        have eqn : (T ∩ N i) \ (Z ∩ N i) = U ∩ N i := by ext; simp [U]; tauto
        have hh := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter hZ (Finset.Subset.rfl (s := N i)))
        rw [eqn] at hh; dsimp only [D]; have := hn i hi; omega
      have hu : ∑ z ∈ U, w z ≤ C*(D:ℝ) := hW ▸
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun z hz _ ↦ hw z hz)
      obtain ⟨Y, hY, cov, paid⟩ := Reserve.cover J U N w hD hC
        (fun z hz ↦ hw z (Finset.mem_sdiff.mp hz).1) hu hn'
      have dis : Disjoint Z Y := Finset.disjoint_left.mpr fun z hz hy ↦ (Finset.mem_sdiff.mp (hY hy)).2 hz
      refine ⟨Z ∪ Y, Finset.union_subset hZ (hY.trans Finset.sdiff_subset), ?_, ?_⟩
      · intro i hi
        rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
          (dis.mono Finset.inter_subset_left Finset.inter_subset_left)]
        by_cases hh : (Z ∩ N i).card < j+1
        · have := Finset.card_pos.mpr (cov i (Finset.mem_filter.mpr ⟨hi,hh⟩)); have := hits i hi; omega
        · omega
      · rw [Finset.sum_union dis, Nat.cast_succ, add_mul, one_mul]
        apply add_le_add bill (paid.trans (mul_le_mul_of_nonneg_left _ hC))
        exact Reserve.harmonic_mono (Finset.card_filter_le ..)
  obtain ⟨Z,hZ,hits,bill⟩ := layers t le_rfl
  exact ⟨Z,hZ,hits,bill.trans_eq (by dsimp [C,D]; ring)⟩

/-- Logarithmic form of `weighted_multiple_hitting`, including an empty demand family. -/
theorem weighted_multiple_hitting_log {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (T : Finset α) (N : ι → Finset α) (w : α → ℝ) {M t : ℕ}
    (ht : t ≤ M) (hw : ∀ z ∈ T, 0 ≤ w z) (hn : ∀ i ∈ I, M ≤ (T ∩ N i).card) :
    ∃ Z ⊆ T, (∀ i ∈ I, t ≤ (Z ∩ N i).card) ∧
      ∑ z ∈ Z, w z ≤ (t:ℝ) * (∑ z ∈ T, w z) / (M-t+1 : ℕ) * (1 + Real.log I.card) := by
  obtain ⟨Z,hZ,hit,bill⟩ := weighted_multiple_hitting I T N w ht hw hn
  have hh := Finset.sum_nonneg hw
  exact ⟨Z,hZ,hit,bill.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log I.card) (by positivity))⟩

end EG
