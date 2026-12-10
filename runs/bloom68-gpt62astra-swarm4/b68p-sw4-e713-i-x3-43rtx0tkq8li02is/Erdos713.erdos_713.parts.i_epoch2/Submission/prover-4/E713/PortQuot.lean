import Submission.E713.PortStats
import Submission.E713.QuotLift
import Submission.E713.QuotSquare

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology

noncomputable section
namespace E713.Port
open E713.Port.Quotient

/-- Quotient the four-sets by taking only full blocks and deleting square edges. The
result is an actual blow-up subgraph, with asymptotically all of the original darts. -/
theorem base_of_pack {n : ℕ → ℕ} {X : ∀ i, SimpleGraph (Fin (n i))}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto (fun i => (Darts (X i) : ℝ)/(n i * Real.sqrt (n i)))
      Filter.atTop (nhds 2))
    (hs : Filter.Tendsto (fun i => ((Darts (X i) : ℝ) - PoorDarts (X i))/(n i * Real.sqrt (n i)))
      Filter.atTop (nhds 0)) (p : ClusterPack X) : Nonempty (Base X) := by
  let m (i : ℕ) := (p.sets i).card
  let W (i : ℕ) : SimpleGraph (Fin (m i)) := fullGraph (X i) (p.sets i) (p.card4 i)
  let U (i : ℕ) := trim (W i)
  let F (i : ℕ) : Copy (Blow4 (W i)) (X i) := fullCopy (X i) (p.sets i) (p.card4 i) (p.disj i)
  have bounds (i : ℕ) : 16 * Darts (U i) ≤ Darts (X i) ∧
      PoorDarts (X i) ≤ 16 * Darts (U i) + 16 * error (X i) (p.sets i) + 2 * lost (X i) (p.sets i) := by
    have hf := full_mass (X i) (p.sets i) (p.card4 i) (p.disj i)
    rw [← fullGraph_darts (X i) (p.sets i) (p.card4 i)] at hf
    change 16 * Darts (W i) ≤ _ ∧ Darts (X i) ≤ 16 * Darts (W i) + _ + _ at hf
    have ht := trim_budget (F i)
    change Darts (U i) ≤ Darts (W i) ∧ 16 * Darts (W i) + _ ≤ 16 * Darts (U i) + _ at ht
    omega
  have ratio : Tendsto (fun i => (m i : ℝ) / (n i : ℝ)) atTop (𝓝 (1/4 : ℝ)) := by
    apply (p.cover.div_const 4).congr
    intro i
    simp only [covered_card (p.sets i) (p.card4 i) (p.disj i), Nat.cast_mul, Nat.cast_ofNat, m]
    ring
  let N (i : ℕ) := (n i : ℝ) * Real.sqrt (n i)
  have hN (i : ℕ) : 0 ≤ N i := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hE : Tendsto (fun i => (error (X i) (p.sets i) : ℝ) / N i) atTop (𝓝 0) := p.error
  have hL : Tendsto (fun i => (lost (X i) (p.sets i) : ℝ) / N i) atTop (𝓝 0) := p.lost
  have hdef : Tendsto (fun i => ((Darts (X i) : ℝ) - 16 * Darts (U i)) / N i) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => div_nonneg (sub_nonneg.mpr (by exact_mod_cast (bounds i).1)) (hN i)) ?_
      (by simpa only [mul_zero, add_zero] using (hs.add (hE.const_mul 16)).add (hL.const_mul 2))
    intro i
    have hb : (PoorDarts (X i) : ℝ) ≤ 16 * Darts (U i) + 16 * (error (X i) (p.sets i) : ℝ) +
        2 * (lost (X i) (p.sets i) : ℝ) := by exact_mod_cast (bounds i).2
    have hh : (Darts (X i) : ℝ) - 16 * Darts (U i) ≤ ((Darts (X i) : ℝ) - PoorDarts (X i)) +
        16 * (error (X i) (p.sets i) : ℝ) + 2 * (lost (X i) (p.sets i) : ℝ) := by linarith only [hb]
    simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hh (hN i)
  have hnum : Tendsto (fun i => (Darts (U i) : ℝ) / N i) atTop (𝓝 (1/8 : ℝ)) := by
    have hh := (hg.sub hdef).div_const 16
    norm_num only [sub_zero, show (2 / 16 : ℝ) = 1 / 8 by norm_num] at hh
    apply hh.congr
    intro i
    change ((Darts (X i) : ℝ) / N i - ((Darts (X i) : ℝ) - 16 * Darts (U i)) / N i) / 16 = _
    ring
  have hden : Tendsto (fun i => ((m i : ℝ) / n i) * Real.sqrt ((m i : ℝ) / n i)) atTop (𝓝 (1/8 : ℝ)) := by
    have hh := ratio.mul ratio.sqrt
    convert hh using 1; norm_num
  refine ⟨{ m := m, U := U, ratio := ratio, dense := ?_,
            linear := fun i => trim_linear (W i), lifts := fun i => trim_lift (F i) }⟩
  have hq := hnum.div hden (by norm_num : (1 / 8 : ℝ) ≠ 0)
  rw [div_self (by norm_num : (1 / 8 : ℝ) ≠ 0)] at hq
  apply hq.congr'
  filter_upwards [hn.eventually_ge_atTop 1] with i hi
  have hn' : 0 < (n i : ℝ) := by exact_mod_cast (show 0 < n i from hi)
  change (Darts (U i) : ℝ) / N i / (((m i : ℝ) / n i) * Real.sqrt ((m i : ℝ) / n i)) = _
  rw [Real.sqrt_div (Nat.cast_nonneg _) _, div_mul_div_comm]
  exact div_div_div_cancel_right₀ (mul_ne_zero hn'.ne' (Real.sqrt_pos.mpr hn').ne') _ _

end E713.Port
