import Submission.EG.ReservoirLayers

/-! # Deterministic multiple hitting

The elementary greedy set-cover argument costs `k` vertices per hit if the
remaining density is `c` and `c*k > log |family|`. Iterate on unused vertices
to obtain distinct hits. The caller can forbid an entire previously used set.
-/
namespace EG.Reservoir
noncomputable section
open Real

/-- Double counting finds a vertex that hits a `c`-fraction of the sets. -/
private theorem shrink_family (R : VSet) (F : Finset VSet) {c : ℝ} (hR : R.Nonempty)
    (hd : ∀ A ∈ F, c*R.card ≤ ((A ∩ R).card : ℝ)) :
    ∃ v ∈ R, ((F.filter (fun A => v ∉ A)).card : ℝ) ≤ (1-c)*F.card := by
  classical
  have incid : (∑ v ∈ R, (F.filter fun A => v ∈ A).card) = ∑ A ∈ F, (A ∩ R).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro A _
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  have hsum : ∑ _v ∈ R, c*(F.card : ℝ) ≤ ∑ v ∈ R, ((F.filter fun A => v ∈ A).card : ℝ) := calc
    _ = ∑ _A ∈ F, c*(R.card : ℝ) := by simp; ring
    _ ≤ ∑ A ∈ F, ((A ∩ R).card : ℝ) := Finset.sum_le_sum hd
    _ = _ := by exact_mod_cast incid.symm
  obtain ⟨v,hv,hcnt⟩ := Finset.exists_le_of_sum_le hR hsum
  have h := Finset.card_filter_add_card_filter_not (s := F) (fun A => v ∈ A)
  have h' : ((F.filter fun A => v ∈ A).card : ℝ) + (F.filter fun A => v ∉ A).card = F.card := by exact_mod_cast h
  exact ⟨v,hv,by linarith⟩

/-- One small simultaneous hitting set using only the available vertices `R`.
The family can contain overlaps or coincidences (stored just once). -/
theorem hit_once (R : VSet) (F : Finset VSet) {c M : ℝ} {k : ℕ} (hR : R.Nonempty)
    (hc : c ≤ 1) (hd : ∀ A ∈ F, c*R.card ≤ ((A ∩ R).card : ℝ))
    (hM : 0 < M) (hcard : (F.card : ℝ) ≤ M) (hk : log M < c*k) :
    ∃ W ⊆ R, W.card ≤ k ∧ ∀ A ∈ F, (A ∩ W).Nonempty := by
  classical
  have greedy (j : ℕ) : ∃ W ⊆ R, W.card ≤ j ∧
      ((F.filter (fun A => Disjoint A W)).card : ℝ) ≤ (1-c)^j * M := by
    induction j with
    | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simpa using hcard⟩
    | succ j ih =>
      obtain ⟨W,hW,hk,hprev⟩ := ih
      let G := F.filter fun A => Disjoint A W
      obtain ⟨v,hv,hvG⟩ := shrink_family R G hR (fun A hA => hd A (Finset.mem_filter.mp hA).1)
      have hid : (F.filter fun A => Disjoint A (insert v W)) = G.filter fun A => v ∉ A := by
        ext A; simp [G, Finset.disjoint_insert_right, and_assoc, and_left_comm, and_comm]
      refine ⟨insert v W, Finset.insert_subset hv hW, (Finset.card_insert_le ..).trans (by omega), ?_⟩
      rw [hid]
      exact hvG.trans ((mul_le_mul_of_nonneg_left hprev (by linarith : 0 ≤ 1-c)).trans_eq (by rw [pow_succ]; ring))
  obtain ⟨W,hW,hk',hleft⟩ := greedy k
  have hz : (F.filter fun A => Disjoint A W).card < 1 := by exact_mod_cast hleft.trans_lt (decay_lt_one hc hM hk)
  have hem : (F.filter fun A => Disjoint A W) = ∅ := Finset.card_eq_zero.mp (by omega)
  refine ⟨W,hW,hk',fun A hA => ?_⟩
  by_contra hn
  have hg : A ∈ F.filter fun A => Disjoint A W := Finset.mem_filter.mpr ⟨hA, Finset.disjoint_left.mpr
    (fun _ ha hw => hn ⟨_,Finset.mem_inter.mpr ⟨ha,hw⟩⟩)⟩
  simp [hem] at hg

/-- **Multiple hitting with previous exclusions.** `B` need not be a subset
of the universe. `t*k` budgets all picks, not just a single greedy pass. -/
theorem multi_hit {S B : VSet} (F : Finset VSet) {c M : ℝ} {t k : ℕ} (hS : S.Nonempty)
    (hc : 0 < c) (hc1 : c ≤ 1) (hs : ∀ A ∈ F, A ⊆ S)
    (hbudget : ∀ A ∈ F, c*S.card + B.card + (t*k : ℕ) ≤ (A.card : ℝ))
    (hM : 0 < M) (hcard : (F.card : ℝ) ≤ M) (hk : log M < c*k) :
    ∃ U ⊆ S \ B, U.card ≤ t*k ∧ ∀ A ∈ F, t ≤ (A ∩ U).card := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hFam
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  have many (j : ℕ) (hj : j ≤ t) : ∃ U ⊆ S \ B, U.card ≤ j*k ∧ ∀ A ∈ F, j ≤ (A ∩ U).card := by
    induction j with
    | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨U,hU,hsize,hcount⟩ := ih (by omega)
      let D := B ∪ U
      let R := S \ D
      have hD : D.card ≤ B.card + t*k := (Finset.card_union_le ..).trans (Nat.add_le_add_left
        (hsize.trans (Nat.mul_le_mul_right _ (by omega))) _)
      have hD' : (D.card : ℝ) ≤ B.card + ((t*k : ℕ) : ℝ) := by exact_mod_cast hD
      have havail (A) (hA : A ∈ F) : c*S.card ≤ ((A ∩ R).card : ℝ) := by
        have hid : A ∩ R = A \ D := by
          ext v; simp only [R, Finset.mem_inter, Finset.mem_sdiff]; exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hs A hA h.1,h.2⟩⟩
        rw [hid]
        have hh : (A.card : ℝ) ≤ (A \ D).card + (D.card : ℝ) := by exact_mod_cast Finset.card_le_card_sdiff_add_card (s := A) (t := D)
        linarith only [hbudget A hA, hD', hh]
      have hR : R.Nonempty := by
        obtain ⟨A,hA⟩ := hFam
        have hpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
        have ha : 0 < (A ∩ R).card := by exact_mod_cast (mul_pos hc hpos).trans_le (havail A hA)
        exact (Finset.card_pos.mp ha).mono Finset.inter_subset_right
      have hrS : (R.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      obtain ⟨W,hW,hwk,hWcount⟩ := hit_once R F hR hc1
        (fun A hA => (mul_le_mul_of_nonneg_left hrS hc.le).trans (havail A hA)) hM hcard hk
      have hWU : Disjoint U W := Finset.disjoint_left.mpr fun _ hu hw => (Finset.mem_sdiff.mp (hW hw)).2 (Finset.mem_union_right _ hu)
      refine ⟨U ∪ W, Finset.union_subset hU (hW.trans (Finset.sdiff_subset_sdiff_right S Finset.subset_union_left)),
        (Finset.card_union_le ..).trans ((Nat.add_le_add hsize hwk).trans_eq (Nat.succ_mul j k).symm), ?_⟩
      intro A hA
      rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint (hWU.mono Finset.inter_subset_right Finset.inter_subset_right)]
      exact Nat.add_le_add (hcount A hA) (Finset.card_pos.mpr (hWcount A hA))
  exact many t le_rfl

end
end EG.Reservoir
