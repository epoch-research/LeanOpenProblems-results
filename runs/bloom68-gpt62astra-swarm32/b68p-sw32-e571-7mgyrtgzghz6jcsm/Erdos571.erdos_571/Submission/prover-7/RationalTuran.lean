import Submission.Realization
import Submission.LowerKernel
import Submission.LowerBridge
import Submission.AnchorSeed
import Submission.AnchorCard
import Submission.AnchorConnected
import Submission.AnchorColor
import Submission.AnchorRoot
import Submission.Euclid
import Submission.PackedUpper

/-! # The rational exponent induction and the final two-sided estimate -/

namespace Erdos571

open Filter Asymptotics SimpleGraph

private noncomputable def RootWitness.seed : RootWitness 0 where
  R := Unit
  U := Bool
  T := anchorSeed
  c := seedColor
  proper := @seedColor_ne
  conn := seed_connected.preconnected
  roots := seed_root_indep
  interior := seed_internal_edge
  shape := by rw [seed_card_edge]; simp
  upper := fun t _ ↦ seed_uniform_upper t

/-- Gluing together the upper and lower constructions: to obtain all rational
exponents it suffices that the anchored operation has the packed-shadow bound. -/
theorem rational_turan_of_packed
    (hpack : ∀ {x : ℚ} (W : RootWitness x) (m t : ℕ), 0 < t →
      PackedShadowBound (m+1) (rootedPower W.T (Fin t))
        (rootedPower (Anchor.graph W.T W.c m) (Fin t))) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n : ℝ)^(α:ℝ)) := by
  intro α hα hα'
  obtain ⟨W⟩ : Nonempty (RootWitness (α-1)) := by
    apply anchorFraction_induction (P := fun x ↦ Nonempty (RootWitness x)) ⟨RootWitness.seed⟩ _ (α-1) (by linarith) (by linarith)
    rintro x hx hx' ⟨W⟩ (_|m) hk
    · omega
    rw [one_div, Nat.cast_succ, show (m:ℚ) + 1 + 1 = m + 2 by ring]
    refine ⟨W.step m hx' (Anchor.newColor W.T W.c m) (Anchor.newColor_proper W.T W.c m W.proper)
       (Anchor.roots_independent W.T W.c m W.roots)
       (Anchor.internalEdge_graph W.T W.c m W.proper W.interior)
       (Anchor.graph_preconnected W.T W.c m W.conn W.proper W.interior) ?_ ?_⟩
    · rw [Anchor.natCard_edgeSet_graph, Nat.add_comm]
    · intro t ht
      exact anchored_uniform_of_packed (by exact_mod_cast hx) (by exact_mod_cast hx')
        (W.upper t ht) (hpack W m t ht)
  obtain ⟨u,v,h⟩ := W.interior
  obtain ⟨s, hs⟩ := Lower.power_lower_of_kernel Lower.host_kernel W.T W.roots u (W.card_le (by linarith))
  have hgoal := W.realize ⟨s,hs s (le_refl s)⟩
  simpa only [Rat.cast_sub, Rat.cast_one, add_sub_cancel] using hgoal

end Erdos571
