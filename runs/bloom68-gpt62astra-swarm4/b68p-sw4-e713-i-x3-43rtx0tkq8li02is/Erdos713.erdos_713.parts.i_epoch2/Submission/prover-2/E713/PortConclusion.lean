import Submission.E713.PortPlane
import Submission.E713.PortProjection
import Submission.E713.PortAdmissible
import Submission.E713.PortWrap
import Submission.E713.PortMoment
import Submission.E713.PortAssemble
import Submission.E713.PortCoarseCap
import Submission.E713.PortCoarseRecord
import Submission.E713.PortFDRC

/-!
# Failure of a leading power-law equivalent for the port graph

The fixed bipartite graph `F` has 367 vertices and 528 edges. The sharp upper
bound for its extremal number is `(1 + o(1)) n^(3/2)`, and binary constructions
attain this coefficient along a sequence. Conversely, along any sequence that
attains it, the host orders are asymptotic to powers of four. This rules out
attaining it along orders `8 * 4^j`, hence rules out a power-law equivalent.
-/

/- The lower bound needs no assumption. For the converse we translate the actual
support-order theorem on the support of a `Base` back to the order of the host. -/
open SimpleGraph Filter
open scoped Topology
namespace E713.Port.Conclusion

theorem binary_peaks (c : ℝ) (hc : c < 1) : ∃ᶠ n : ℕ in atTop,
    c * (n : ℝ) * Real.sqrt n < (extremalNumber n F : ℝ) :=
  (frequently_high_iff_div _ c).mpr (F_frequently_high hc)

theorem host_order_of_base {n : ℕ → ℕ} {G : ∀ j, SimpleGraph (Fin (n j))}
    (hn : Tendsto n atTop atTop) (hF : ∀ j, F.Free (G j)) (B : Base G) :
    ∃ k : ℕ → ℕ, Tendsto (fun j => (n j : ℝ) / (4 * (4 : ℝ) ^ (k j))) atTop (𝓝 1) := by
  have hn' : ∀ᶠ j in atTop, (n j : ℝ) ≠ 0 := by
    filter_upwards [hn.eventually_gt_atTop 0] with j hj using by exact_mod_cast hj.ne'
  have hm : Tendsto B.m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have t := B.ratio.pos_mul_atTop (by norm_num : 0 < (1 / 4 : ℝ))
      (tendsto_natCast_atTop_atTop.comp hn : Tendsto (fun j => (n j : ℝ)) atTop atTop)
    apply t.congr'
    filter_upwards [hn'] with j hj using div_mul_cancel₀ _ hj
  obtain ⟨k, hk⟩ := supportOrderOfJFree B.U hm B.dense B.linear fun j h =>
    hF j (h.trans (B.lifts j))
  have hlim := hk.div (B.ratio.const_mul 4) (by norm_num : (4 : ℝ) * (1 / 4) ≠ 0)
  norm_num only [show (1 / (4 * (1 / 4)) : ℝ) = 1 by norm_num] at hlim
  refine ⟨k, hlim.congr' ?_⟩
  filter_upwards [hn', hm.eventually_gt_atTop 0] with j hnj hmj
  have h : (B.m j : ℝ) ≠ 0 := by exact_mod_cast hmj.ne'
  change (B.m j : ℝ) / (4 : ℝ) ^ (k j) / (4 * ((B.m j : ℝ) / n j)) = _
  field_simp

end E713.Port.Conclusion

/- Conditional endpoint. The only input not proved in this import closure is
existence of a reduction for each ordinary `F`-free sequence of tending orders.
The high examples, sharp bound, support-order restriction and analytic
contradiction are proved, not assumed. This client does not import the Spec. -/

open SimpleGraph Filter
open scoped Classical Topology
namespace E713.Port.Conclusion

/-- Host orders at the sharp dart density must approach `4 * 4^k` in ratio. -/
theorem host_order_at_peak {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hf : ∀ i, F.Free (G i)) (r : Reduction G)
    (hpeak : Tendsto (fun i => (Darts (G i) : ℝ) / (n i * Real.sqrt (n i))) atTop (𝓝 2)) :
    ∃ k : ℕ → ℕ, Tendsto (fun i => (n i : ℝ) / (4 * (4 : ℝ) ^ (k i))) atTop (𝓝 1) := by
  obtain ⟨B⟩ := Moments.base_at_peak hn r hpeak
  exact host_order_of_base hn hf B

/-- The exact negation in the problem, conditional only on `Reduction`, for
ordinary hosts rather than a presumed extremal or near-extremal subsequence. -/
theorem negative_of_reduction
    (reduce : ∀ {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i, F.Free (G i)) → Nonempty (Reduction G)) :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α) := by
  apply disproof_of_peaks F F_isBipartite F_two_le_card_edgeFinset
    (fun c _ hc => binary_peaks c hc)
  · intro n G hn hf ε hε
    obtain ⟨r⟩ := reduce G hn hf
    exact Moments.sparse_upper r hn ε hε
  · intro n G hn hf hpeak
    obtain ⟨r⟩ := reduce G hn hf
    exact host_order_at_peak G hn hf r hpeak

end E713.Port.Conclusion

/- Unconditionally discharge the reduction hypothesis in `negative_of_reduction`
by the global finite-graph estimates and the regular panel/trim assembly. -/

open SimpleGraph Filter
open scoped Classical
namespace E713.Port.Conclusion

theorem all_reductions {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hf : ∀ i, F.Free (G i)) : Nonempty (Reduction G) := by
  have hArc : ∀ {m : ℕ} (H : SimpleGraph (Fin m)), F.Free H →
      (arcCount H : ℝ) ≤ 16 * (m : ℝ) ^ (5/3 : ℝ) :=
    fun H h => by simpa only [Fintype.card_fin] using arcCount_le_of_free H h
  exact reduction_of_global_free_bounds G hn hf (coarseRecord F 16 (coarseCap 16) hArc) ⟨16, hArc⟩

theorem negative :
    ¬ ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α) :=
  negative_of_reduction all_reductions

end E713.Port.Conclusion
