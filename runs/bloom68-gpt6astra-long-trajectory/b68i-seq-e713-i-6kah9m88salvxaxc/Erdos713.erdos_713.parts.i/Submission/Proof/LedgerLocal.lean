import Submission.Proof.ComponentExcess
import Submission.Proof.MixedCoverageLedgerAPI

/-!
# Local mixed component ledger on the actual finite pools

All component counts below are `ActualContext.k`; all rows and gated centres
are the canonical `MixedCoverage` definitions. The auxiliary unordered-pair
set is the existing `ActualContext.nonHPairSet` on the physical inactive pool.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Finset ActualContext MixedCoverage
open scoped BigOperators Classical
namespace ActualLedger
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma common_eq_X (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonNeighbors G u v = MixedCoverage.X G u v := by
  ext p
  simp [commonNeighbors,MixedCoverage.X]

omit [DecidableEq V] in
lemma X_swap (G : SimpleGraph V) (u v : V) :
    MixedCoverage.X G v u = MixedCoverage.X G u v := by
  ext p
  simp [MixedCoverage.X,and_comm]

lemma k_swap (G B : SimpleGraph V) (u v : V) : k G B v u = k G B u v := by
  rw [k_eq_sum,k_eq_sum,sum_comm]
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro D _
  simp only [overlap,inter_comm]

lemma k_le_X (G B : SimpleGraph V) (hcl : LocallyClustered G B) (A z : V) :
    k G B A z ≤ (MixedCoverage.X G A z).card := by
  simpa only [codeg,common_eq_X] using k_le_codeg G B hcl A z

lemma large_admissible_pays (T G B : SimpleGraph V) (hTG : T ≤ G)
    (hcl : LocallyClustered G B) (h9 : SquareCore.LocalNine G B) (A z : V)
    (hm : 80 < (MixedCoverage.X G A z).card) (hg : Admissible T G A z) :
    k G B A z - 1 ≤ rstar T G B A z := by
  have hr : rstar T G B A z = (MixedCoverage.X G A z).card :=
    congrArg Finset.card (large_admissible_all_rows T G B hTG h9 A z hm hg)
  have hk := k_le_X G B hcl A z
  omega

/-- Choosing one physical root from every component other than the component
of c gives an injection into the actual covered rows. -/
theorem active_center_pays (T G B : SimpleGraph V) (hTG : T ≤ G)
    (hcl : LocallyClustered G B) (A z c : V)
    (hg : Admissible T G A z) (hc : c ∈ Y T G A z) :
    k G B A z - 1 ≤ rstar T G B A z := by
  have hx : c ∈ commonNeighbors G A z := by
    rw [common_eq_X]
    exact Y_subset_X T G hTG A z hc
  have hcover : c ∈ (pairParts G B A z).biUnion piece := by
    rw [pairParts_cover]
    exact hx
  obtain ⟨p₀,hp₀,hc₀⟩ := mem_biUnion.mp hcover
  let rep (p : Finset V × Finset V) : V :=
    if hn : (piece p).Nonempty then hn.choose else c
  have hrep (p : Finset V × Finset V) (hp : p ∈ pairParts G B A z) :
      rep p ∈ piece p := by
    have hn := pairPart_nonempty G B hp
    simp only [rep,dif_pos hn]
    exact hn.choose_spec
  have hcard : ((pairParts G B A z).erase p₀).card ≤ (coveredRows T G B A z).card := by
    apply card_le_card_of_injOn rep
    · intro p hp
      obtain ⟨hne,hp⟩ := mem_erase.mp hp
      have hr := pairParts_not_related G B hcl hp hp₀ hne (hrep p hp) hc₀
      have hrow := (mem_commonNeighbors G A z _).mp (pairPart_subset G B hp (hrep p hp))
      apply (mem_coveredRows T G B A z (rep p)).mpr
      refine ⟨hrow.1,hrow.2,c,?_⟩
      apply (mem_pool_iff T G B (rep p) A z c).mpr
      have hcy : T.Adj A c ∧ G.Adj z c := by simpa only [Y,mem_inter,SimpleGraph.mem_neighborFinset] using hc
      exact ⟨hg,hcy.1,hcy.2,(fun he => hr (Or.inl he.symm)),fun hb => hr (Or.inr hb)⟩
    · intro p hp q hq he
      have hp' := mem_of_mem_erase hp
      have hq' := mem_of_mem_erase hq
      have hqr := hrep q hq'
      rw [← he] at hqr
      exact pairParts_eq_of_shared G B hcl hp' hq' (hrep p hp') hqr
  have he := card_erase_add_one hp₀
  change (pairParts G B A z).card - 1 ≤ (coveredRows T G B A z).card
  omega

/-- Exact identity of the single physical inactive common pool. Neither
active orientation is duplicated into a separate copy of the root set. -/
theorem inactive_pool (T G : SimpleGraph V) (A z : V) :
    MixedCoverage.X (G \ T) A z = MixedCoverage.X G A z \ (Y T G A z ∪ Y T G z A) := by
  ext p
  simp only [MixedCoverage.X,Y,mem_inter,mem_sdiff,mem_union,
    SimpleGraph.mem_neighborFinset,SimpleGraph.sdiff_adj]
  tauto

lemma inactive_pool_card (T G : SimpleGraph V) (A z : V) :
    (MixedCoverage.X G A z).card ≤
      (MixedCoverage.X (G \ T) A z).card + (Y T G A z).card + (Y T G z A).card := by
  have hs : MixedCoverage.X G A z ⊆ MixedCoverage.X (G \ T) A z ∪ (Y T G A z ∪ Y T G z A) := by
    rw [inactive_pool]
    intro p hp
    by_cases h : p ∈ Y T G A z ∪ Y T G z A
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le (Y T G A z) (Y T G z A)
  omega

lemma inactive_pool_eq_of_empty (T G : SimpleGraph V) (A z : V)
    (hA : ¬ (Y T G A z).Nonempty) (hz : ¬ (Y T G z A).Nonempty) :
    commonNeighbors (G \ T) A z = commonNeighbors G A z := by
  rw [common_eq_X,common_eq_X,inactive_pool,
    not_nonempty_iff_eq_empty.mp hA,not_nonempty_iff_eq_empty.mp hz]
  simp

section Ordered
variable [LinearOrder V]

lemma inactive_empty_pays (T G B : SimpleGraph V) (hcl : LocallyClustered G B) (A z : V)
    (hA : ¬ (Y T G A z).Nonempty) (hz : ¬ (Y T G z A).Nonempty) :
    k G B A z - 1 ≤ m (G \ T) B A z := by
  have he : m (G \ T) B A z = m G B A z := by
    unfold m
    rw [inactive_pool_eq_of_empty T G A z hA hz]
  rw [he]
  have hk := k_le_one_add_m G B hcl A z
  omega

omit [Fintype V] in
/-- Each physical unordered non-B pair has exactly two ordered endpoints. -/
lemma twice_nonHPairSet (B : SimpleGraph V) (S : Finset V) :
    2 * (nonHPairSet B S).card =
      ∑ p ∈ S, (S.filter fun c => c ≠ p ∧ ¬ B.Adj p c).card := by
  have hc : (nonHPairSet B S).card =
      ∑ p ∈ S, ∑ c ∈ S, if p < c ∧ ¬ B.Adj p c then (1:ℕ) else 0 := by
    simp only [nonHPairSet,card_eq_sum_ones,sum_filter,product_eq_sprod,sum_product]
  have hswap : (∑ p ∈ S, ∑ c ∈ S, if c < p ∧ ¬ B.Adj p c then (1:ℕ) else 0) =
      ∑ p ∈ S, ∑ c ∈ S, if p < c ∧ ¬ B.Adj p c then 1 else 0 := by
    rw [sum_comm]
    simp only [B.adj_comm]
  have he : (∑ p ∈ S, (S.filter fun c => c ≠ p ∧ ¬ B.Adj p c).card) =
      (∑ p ∈ S, ∑ c ∈ S, if p < c ∧ ¬ B.Adj p c then (1:ℕ) else 0) +
      (∑ p ∈ S, ∑ c ∈ S, if c < p ∧ ¬ B.Adj p c then 1 else 0) := by
    simp only [card_eq_sum_ones,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro c _
    rcases lt_trichotomy p c with h | rfl | h
    · simp [h,(ne_of_lt h).symm,not_lt_of_ge h.le]
    · simp
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
  rw [hswap,← two_mul,← hc] at he
  exact he.symm

omit [Fintype V] in
/-- Local B-degree nine removes at most ten choices per physical root,
including the root itself. This is an actual unordered-pair lower bound. -/
lemma nonHPairSet_degree_budget (B : SimpleGraph V) (S : Finset V)
    (h9 : ∀ p ∈ S, (S.filter (B.Adj p)).card ≤ 9) :
    S.card * S.card ≤ 2 * (nonHPairSet B S).card + 10 * S.card := by
  have hp (p : V) (hp : p ∈ S) :
      S.card ≤ (S.filter fun c => c ≠ p ∧ ¬ B.Adj p c).card + 10 := by
    have hs : S ⊆ (S.filter fun c => c ≠ p ∧ ¬ B.Adj p c) ∪ insert p (S.filter (B.Adj p)) := by
      intro c hc
      by_cases he : c = p
      · exact mem_union_right _ (by simp [he])
      by_cases hb : B.Adj p c
      · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hc,hb⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hc,he,hb⟩)
    have hc := (card_le_card hs).trans (card_union_le _ _)
    have hi := card_insert_le p (S.filter (B.Adj p))
    have hb := h9 p hp
    omega
  calc
    _ = ∑ _p ∈ S, S.card := by simp
    _ ≤ ∑ p ∈ S, ((S.filter fun c => c ≠ p ∧ ¬ B.Adj p c).card + 10) := sum_le_sum hp
    _ = _ := by rw [sum_add_distrib,← twice_nonHPairSet]; simp [mul_comm]

/-- If BOTH large-pool gates fail, the SINGLE inactive intersection has
more than half the ambient roots and its off-B pair count exceeds the whole
ambient pool. No active-edge or density oracle is used. -/
theorem large_failed_inactive (T G B : SimpleGraph V) (h9 : SquareCore.LocalNine G B)
    (A z : V) (hm : 80 < (MixedCoverage.X G A z).card)
    (hA : ¬ Admissible T G A z) (hz : ¬ Admissible T G z A) :
    (MixedCoverage.X G A z).card < m (G \ T) B A z := by
  have hAc : 4 * (Y T G A z).card < (MixedCoverage.X G A z).card := by
    unfold Admissible at hA
    omega
  have hzc : 4 * (Y T G z A).card < (MixedCoverage.X G A z).card := by
    unfold Admissible at hz
    rw [X_swap] at hz
    omega
  have hi := inactive_pool_card T G A z
  have hhalf : (MixedCoverage.X G A z).card < 2 * (commonNeighbors (G \ T) A z).card := by
    rw [common_eq_X]
    omega
  have hs : commonNeighbors (G \ T) A z ⊆ G.neighborFinset A := by
    intro p hp
    exact (G.mem_neighborFinset A p).mpr ((mem_commonNeighbors (G \ T) A z p).mp hp).1.1
  have hb (p : V) (hp : p ∈ commonNeighbors (G \ T) A z) :
      ((commonNeighbors (G \ T) A z).filter (B.Adj p)).card ≤ 9 :=
    (card_le_card (filter_subset_filter _ hs)).trans (h9 A p ((G.mem_neighborFinset A p).mp (hs hp)))
  have hquad := nonHPairSet_degree_budget B (commonNeighbors (G \ T) A z) hb
  have hr : 15 ≤ (commonNeighbors (G \ T) A z).card := by omega
  have hprod := Nat.mul_le_mul_left (commonNeighbors (G \ T) A z).card hr
  change (MixedCoverage.X G A z).card < (nonHPairSet B (commonNeighbors (G \ T) A z)).card
  nlinarith

/-- The four local cases, for every pair of physical outers (even diagonal
outers). The global square ledger restricts the inactive term to proper
outer pairs outside B. -/
theorem local_ledger (T G B : SimpleGraph V) (hTG : T ≤ G)
    (hcl : LocallyClustered G B) (h9 : SquareCore.LocalNine G B) (A z : V) :
    k G B A z - 1 ≤ rstar T G B A z + rstar T G B z A + m (G \ T) B A z := by
  by_cases hm : (MixedCoverage.X G A z).card ≤ 80
  · by_cases hA : (Y T G A z).Nonempty
    · obtain ⟨c,hc⟩ := hA
      have hp := active_center_pays T G B hTG hcl A z c (Or.inl hm) hc
      omega
    · by_cases hz : (Y T G z A).Nonempty
      · obtain ⟨c,hc⟩ := hz
        have hg : Admissible T G z A := Or.inl (by rw [X_swap]; exact hm)
        have hp := active_center_pays T G B hTG hcl z A c hg hc
        rw [k_swap] at hp
        omega
      · have hp := inactive_empty_pays T G B hcl A z hA hz
        omega
  · have hm' : 80 < (MixedCoverage.X G A z).card := by omega
    by_cases hA : Admissible T G A z
    · have hp := large_admissible_pays T G B hTG hcl h9 A z hm' hA
      omega
    · by_cases hz : Admissible T G z A
      · have hmz : 80 < (MixedCoverage.X G z A).card := by rw [X_swap]; exact hm'
        have hp := large_admissible_pays T G B hTG hcl h9 z A hmz hz
        rw [k_swap] at hp
        omega
      · have hp := large_failed_inactive T G B h9 A z hm' hA hz
        have hk := k_le_X G B hcl A z
        omega

end Ordered
end
end ActualLedger
