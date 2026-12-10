import Submission.NonFano.Valley
import Submission.NonFano.FavoriteMass
import Submission.NonFano.CompressedSequence
import Submission.NonFano.ReimanRigidity
import Submission.NonFano.Latin
import Submission.NonFano.PeaksLowerOnly

/-! # The valley gap from the two compiler tests

A valley lower bound would give capped gadget-free hosts of orders `18 * 4^(J t)`.
The star test on these same hosts gives vanishing normalized favorite-list failure mass.
Compressing the hosts by nine therefore gives pattern-free quotients of orders `m t`
with `m t / 4^(J t) → 2`. Rigidity produces dense Latin tables of orders `d t` with
`(d t)^2 / m t → 1`. Their required power-of-two window is impossible since
`d t / 2^(J t) → √2`.

The compiler tests enter only as hypotheses. Applying `Gadget.refute_of_not_valleyLower`
to the result gives the negation of the universal power law.
-/

namespace NonFano.Gadget

open Filter SimpleGraph Topology

/-- The sampler sums over the product, while compression iterates two sums. Both
omit the diagonal and count the same common neighbors in the whole host. -/
private theorem sampler_excess_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    StarTest.excess G k = TwinQuotient.excess G k := by
  rw [StarTest.excess, Fintype.sum_prod_type, TwinQuotient.excess]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y <;>
    simp [h, TwinQuotient.excessAt, TwinQuotient.codeg_eq_card_inter, ThickUI.codeg]

/-- Identify the quotient's excess at one without identifying its equality decider
with the one chosen in `Reiman.extra`. -/
private theorem reiman_extra_eq {n : ℕ} (Q : SimpleGraph (Fin n)) :
    Reiman.extra Q = TwinQuotient.excess Q 1 := by
  unfold Reiman.extra TwinQuotient.excess
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y <;> simp [h, TwinQuotient.excessAt, TwinQuotient.codeg]

private theorem quotient_order_limit {m J : ℕ → ℕ}
    (h : Tendsto (fun t => (m t : ℝ) / ((valleyOrder (J t) : ℝ) / 9)) atTop (𝓝 1)) :
    Tendsto (fun t => (m t : ℝ) / (4 : ℝ) ^ J t) atTop (𝓝 2) := by
  have hscale (j : ℕ) : (valleyOrder j : ℝ) / 9 = (4 : ℝ)^j * 2 := by
    simp only [valleyOrder, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  simpa only [hscale, ← div_div, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul]
    using h.mul_const 2

/-- The coarse wiring and separated readiness obstructions alone rule out saturation
on the valley orders. No edge upper bound or rigidity hypothesis is needed. -/
theorem not_valleyLower_of_signals
    (hw : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      graph.Free G → NoGroupWire 23 4 1000 G)
    (hr : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      graph.Free G → StarTest.NoReadySample G) :
    ¬ NonFano.ValleyLower graph := by
  intro hl
  obtain ⟨s⟩ := exists_valleySequence graph (fun n G _ hf =>
    ⟨hw n G hf, (hr n G hf).noRichSample⟩) hl
  have hmass := StarTest.tendsto_failureMass_ratio atTop s.G
    (by simpa only [Fintype.card_fin] using s.tendsto_order)
    (.of_forall fun t => by simpa only [Fintype.card_fin] using s.maxDegree_le t)
    (by simpa only [Fintype.card_fin] using s.Z_tendsto)
    (by simpa only [Fintype.card_fin] using s.dev_tendsto)
    (.of_forall fun t => hw _ (s.G t) (s.free t))
    (.of_forall fun t => hr _ (s.G t) (s.free t))
  obtain ⟨m, Q, hfree, hm, hsize, hedges, hexcess⟩ :=
    exists_compressed_sequence s.G s.tendsto_order s.free
      (fun t w => (Nat.cast_le.mpr ((s.G t).degree_le_maxDegree w)).trans (s.maxDegree_le t))
      (by simpa only [scale32] using s.edges_tendsto)
      (by simpa only [sampler_excess_eq] using s.excess_tendsto)
      (by simpa only [Favorite.degreeVariance] using s.variance_tendsto)
      (by simpa only [Fintype.card_fin] using hmass)
  have hm4 := quotient_order_limit (J := s.J) hsize
  obtain ⟨d, hd, htables⟩ := Reiman.quotient_tables m Q (10^12) hm hfree
    (by
      classical
      simpa only [Reiman.edgeCount, Reiman.scale, SimpleGraph.edgeFinset_card,
        Nat.card_eq_fintype_card] using hedges)
    (by simpa only [reiman_extra_eq] using hexcess)
  apply FinalAnalysis.not_eventually_powerWindow_of_sqrt_two
    (FinalAnalysis.tendsto_div_two_pow_of_quotient (by norm_num : (0 : ℝ) < 2) hm4 hd)
  filter_upwards [htables] with t ht
  obtain ⟨hp, T, hT⟩ := ht
  exact Latin.power_window hp T hT

end NonFano.Gadget
