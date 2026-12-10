import Submission.Proof.MixedCoverageBasics

/-! Exact finite interfaces for a future component-excess ledger. This file
proves only pool/count identities; it assumes no unfinished ledger theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset WeakSector
open scoped Classical
namespace MixedCoverage
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

lemma Y_subset_X (T G : SimpleGraph V) (hTG : T ≤ G) (A z : V) : Y T G A z ⊆ X G A z := by
  intro p hp
  exact mem_inter.mpr ⟨by simpa using hTG ((T.mem_neighborFinset A p).mp (mem_inter.mp hp).1),
    (mem_inter.mp hp).2⟩

lemma pool_eq_sdiff (T G B : SimpleGraph V) (p A z : V) :
    pool T G B p A z = if Admissible T G A z then
      Y T G A z \ insert p (B.neighborFinset p) else ∅ := by
  by_cases h : Admissible T G A z <;> ext c <;> simp [pool,h,and_assoc]

/-- All ambient rows whose ENTIRE uncolored gated centre pool is nonempty. -/
noncomputable def coveredRows (T G B : SimpleGraph V) (A z : V) : Finset V :=
  (X G A z).filter fun p => (pool T G B p A z).Nonempty
noncomputable def rstar (T G B : SimpleGraph V) (A z : V) : ℕ :=
  (coveredRows T G B A z).card

lemma mem_coveredRows (T G B : SimpleGraph V) (A z p : V) :
    p ∈ coveredRows T G B A z ↔ G.Adj A p ∧ G.Adj z p ∧ (pool T G B p A z).Nonempty := by
  simp [coveredRows,X,and_assoc]

/-- Equivalent ordered-outer definition of Wstar. Diagonal outers are omitted;
rows remain all of the physical common neighborhood, not only active roots. -/
theorem Wstar_eq_sum_rstar (T G B : SimpleGraph V) :
    Wstar T G B = ∑ A : V, ∑ z ∈ (univ.erase A), rstar T G B A z := by
  have hn (p : V) : G.neighborFinset p = univ.filter (G.Adj p) := by ext z; simp
  have hleft : Wstar T G B = ∑ p : V, ∑ A : V, ∑ z : V,
      if G.Adj p A ∧ G.Adj p z ∧ z ≠ A ∧ (pool T G B p A z).Nonempty then 1 else 0 := by
    unfold Wstar
    apply sum_congr rfl
    intro p _
    rw [hn p,sum_filter]
    apply sum_congr rfl
    intro A _
    by_cases h : G.Adj p A
    · simp only [h,true_and,if_true,Mstar,card_eq_sum_ones,hn p,sum_filter]
      apply sum_congr rfl
      intro z _
      split_ifs <;> simp_all
    · simp [h]
  have hcount (A z : V) : rstar T G B A z = ∑ p : V,
      if G.Adj p A ∧ G.Adj p z ∧ (pool T G B p A z).Nonempty then 1 else 0 := by
    have hx : X G A z = univ.filter (fun p => G.Adj p A ∧ G.Adj p z) := by
      ext p; simp [X,G.adj_comm]
    simp only [rstar,coveredRows,hx,filter_filter,card_eq_sum_ones,sum_filter]
    apply sum_congr rfl
    intro p _
    simp only [and_assoc]
  have hright : (∑ A : V, ∑ z ∈ (univ.erase A), rstar T G B A z) =
      ∑ A : V, ∑ z : V, ∑ p : V,
      if G.Adj p A ∧ G.Adj p z ∧ z ≠ A ∧ (pool T G B p A z).Nonempty then 1 else 0 := by
    apply sum_congr rfl
    intro A _
    have he : (univ.erase A : Finset V) = univ.filter (fun z => z ≠ A) := by ext z; simp
    rw [he,sum_filter]
    apply sum_congr rfl
    intro z _
    rw [hcount]
    by_cases h : z ≠ A <;> simp [h]
  rw [hleft,hright]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  exact sum_comm

lemma pool_size_lower (T G B : SimpleGraph V) (hTG : T ≤ G)
    (h9 : SquareCore.LocalNine G B) (p A z : V) (hp : p ∈ X G A z)
    (hg : Admissible T G A z) :
    (Y T G A z).card ≤ (pool T G B p A z).card + 10 := by
  have hB : ((Y T G A z).filter (B.Adj p)).card ≤ 9 := by
    apply (card_le_card (filter_subset_filter _ ((Y_subset_X T G hTG A z).trans inter_subset_left))).trans
      (h9 A p (by simpa using (mem_inter.mp hp).1))
  have hsub : Y T G A z ⊆ pool T G B p A z ∪ insert p ((Y T G A z).filter (B.Adj p)) := by
    intro c hc
    by_cases he : c=p
    · exact mem_union_right _ (by simp [he])
    by_cases hb : B.Adj p c
    · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hc,hb⟩))
    · exact mem_union_left _ (by simpa only [pool,if_pos hg,mem_filter] using ⟨hc,he,hb⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hi := card_insert_le p ((Y T G A z).filter (B.Adj p))
  omega

lemma large_admissible_all_rows (T G B : SimpleGraph V) (hTG : T ≤ G)
    (h9 : SquareCore.LocalNine G B) (A z : V) (hm : 80 < (X G A z).card)
    (hg : Admissible T G A z) : coveredRows T G B A z = X G A z := by
  apply filter_eq_self.mpr
  intro p hp
  have hl := pool_size_lower T G B hTG h9 p A z hp hg
  have hgate := hg
  unfold Admissible at hgate
  exact card_pos.mp (by omega)

lemma Qstar_le_degree_sum (T G B : SimpleGraph V) :
    Qstar T G B ≤ ∑ p : V, (G.degree p : ℝ) := by
  unfold Qstar
  apply sum_le_sum
  intro p _
  calc
    _ ≤ ∑ _A ∈ G.neighborFinset p, (1:ℝ) := by
      apply sum_le_sum
      intro A hA
      have hd : 0 < (G.degree p:ℝ) := by
        exact_mod_cast (G.degree_pos_iff_exists_adj p).mpr ⟨A,by simpa using hA⟩
      have hc : (Mstar T G B p A).card ≤ G.degree p :=
        (card_le_card (filter_subset _ _)).trans_eq (G.card_neighborFinset_eq_degree p)
      exact (div_le_one hd).mpr (Nat.cast_le.mpr hc)
    _ = _ := by simp

lemma Qstar_le_twice_edges (T G B : SimpleGraph V) :
    Qstar T G B ≤ 2*(G.edgeFinset.card:ℝ) := by
  have he : (∑ p : V, (G.degree p:ℝ)) = 2*(G.edgeFinset.card:ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  exact (Qstar_le_degree_sum T G B).trans_eq he

end MixedCoverage
