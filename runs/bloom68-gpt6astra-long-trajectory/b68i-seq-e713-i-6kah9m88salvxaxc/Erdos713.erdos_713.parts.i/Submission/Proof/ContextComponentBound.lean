import Submission.Proof.ContextCommon
import Submission.Proof.OrdinarySquares

/-! Paying extra common-neighborhood components by actual non-H pairs. -/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- In fact this component bound holds for every root pair; the light budget
will use it only when the roots are distinct and outside H. -/
theorem k_le_one_add_m (h : LocallyClustered J H) (u v : V) :
    k J H u v ≤ 1 + m J H u v := by
  classical
  by_cases hn : (pairParts J H u v).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hn
    obtain ⟨a, ha⟩ := pairPart_nonempty J H hp₀
    let rep (p : Finset V × Finset V) : V :=
      if hn : (piece p).Nonempty then hn.choose else a
    have hrep (p : Finset V × Finset V) (hp : p ∈ pairParts J H u v) :
        rep p ∈ piece p := by
      have hn := pairPart_nonempty J H hp
      simp only [rep, dif_pos hn]
      exact hn.choose_spec
    have hcard : ((pairParts J H u v).erase p₀).card ≤
        (nonHPairSet H (commonNeighbors J u v)).card := by
      apply Finset.card_le_card_of_injOn (fun p => anchorPair a (rep p))
      · intro p hp
        obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
        apply anchorPair_mem H (pairPart_subset J H hp₀ ha) (pairPart_subset J H hp (hrep p hp))
        exact pairParts_not_related J H h hp₀ hp hne.symm ha (hrep p hp)
      · intro p hp q hq he
        have hpr := hrep p (Finset.mem_of_mem_erase hp)
        have hqr := hrep q (Finset.mem_of_mem_erase hq)
        have hr := anchorPair_injective a he
        rw [← hr] at hqr
        exact pairParts_eq_of_shared J H h (Finset.mem_of_mem_erase hp)
          (Finset.mem_of_mem_erase hq) hpr hqr
    have hc := Finset.card_erase_add_one hp₀
    change (pairParts J H u v).card ≤ 1 + (nonHPairSet H (commonNeighbors J u v)).card
    omega
  · have hz : pairParts J H u v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [k, hz]

end ActualContext
