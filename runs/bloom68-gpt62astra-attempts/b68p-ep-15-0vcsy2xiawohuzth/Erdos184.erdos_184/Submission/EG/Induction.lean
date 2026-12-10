import Submission.EG.GlobalDefs
import Submission.EG.CostArithmetic
import Submission.EG.Energy

/-! # From uniform progress to a linear decomposition budget -/

open SimpleGraph
open scoped Classical

namespace Research184

universe u

private theorem good_of_sdiff {V : Type u} [Fintype V] {G J : SimpleGraph V} {a b : ℕ}
    (hle : J ≤ G) (hJ : Good J a) (hR : Good (G \ J) b) : Good G (a + b) := by
  simpa only [sup_sdiff_cancel_right hle] using good_merge disjoint_sdiff_self_right hJ hR

/-- The vertex budget pays for retirements; the degree energy pays for cycles. -/
private theorem good_amortized {K : ℕ}
    (hK : ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V), Progress G K)
    (m : ℕ) : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V + G.edgeSet.ncard = m →
      ∃ k : ℕ, Good G k ∧ (k : ℝ) ≤ (K : ℝ) * Fintype.card V + energy G := by
  induction m using Nat.strong_induction_on with | _ m ih
  intro V _ G rfl
  cases isEmpty_or_nonempty V
  · have hG : G = ⊥ := Subsingleton.elim _ _
    refine ⟨0, ?_, ?_⟩
    · simpa [hG, edgeFinset_card, Set.fintypeCard_eq_ncard] using good_edges G
    · simpa [Fintype.card_eq_zero] using energy_nonneg G
  rcases hK G with ⟨v, p, hp, hmass⟩ | ⟨B, J, hB, hr, hJ⟩
  · let H := G \ p.toSubgraph.spanningCoe
    have hdrop : mass p + energy H ≤ energy G := energy_drop hp
    have hlt : H < G := lt_of_le_of_ne sdiff_le (by
      intro heq
      rw [heq] at hdrop
      linarith only [hdrop, hmass])
    have he : H.edgeSet.ncard < G.edgeSet.ncard := Set.ncard_lt_ncard (edgeSet_strict_mono hlt)
    obtain ⟨k, hg, hk⟩ := ih _ (Nat.add_lt_add_left he (Fintype.card V)) H rfl
    refine ⟨1 + k, good_of_sdiff p.toSubgraph.spanningCoe_le (good_cycle hp) hg, ?_⟩
    push_cast
    linarith only [hk, hdrop, hmass]
  · let R := G \ J
    let s : Set V := ↑(Bᶜ : Finset V)
    let H := R.induce s
    have hrle : R ≤ G := sdiff_le
    -- Every edge left over has both endpoints outside the retired set.
    have hs : R.support ⊆ s := by
      rintro x ⟨y, hxy⟩
      exact Finset.mem_compl.mpr fun hx => hxy.2 (hr.2 hx hxy.1)
    have hcard : B.card + Fintype.card s = Fintype.card V := by
      rw [show Fintype.card s = Bᶜ.card from Fintype.card_coe Bᶜ]
      exact B.card_add_card_compl
    have hn : Fintype.card s < Fintype.card V := by have := hB.card_pos; omega
    have he : H.edgeSet.ncard ≤ G.edgeSet.ncard :=
      Finite.card_le_of_embedding ((Copy.ofLE R G hrle).comp (Copy.induce R s)).mapEdgeSet
    obtain ⟨k, hg, hk⟩ := ih _ (Nat.add_lt_add_of_lt_of_le hn he) H rfl
    have hR : Good R k := by
      rw [← (R.spanningCoe_induce_eq_self s).mpr hs]
      exact good_map (Function.Embedding.subtype _) hg
    refine ⟨K * B.card + k, good_of_sdiff hr.1 hJ hR, ?_⟩
    have henergy : energy H ≤ energy G := by
      convert! (energy_induce R s).trans (energy_mono hrle)
    rw [← hcard]
    push_cast
    linarith only [hk, henergy]

/-- A uniform progress constant yields a linear budget on every finite graph. -/
theorem linear_of_progress :
    (∃ K : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V), Progress G K) →
    ∃ L : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Good G (L * Fintype.card V) := by
  rintro ⟨K, hK⟩
  obtain ⟨M, hM⟩ := energy_bounded.{u}
  refine ⟨K + M, ?_⟩
  intro V _ G
  obtain ⟨k, hg, hk⟩ := good_amortized hK _ G rfl
  have hb : (k : ℝ) ≤ ((K : ℝ) + M) * Fintype.card V := by
    rw [add_mul]
    exact hk.trans (add_le_add le_rfl (hM G))
  exact good_mono hg (by exact_mod_cast hb)

end Research184
