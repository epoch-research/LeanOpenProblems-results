import Submission.Proof713.LatinExtract713.LimitInputs
import Submission.Proof713.Seq713

/-! # Midpoint bridge in the two-sheet quotient's `Seq713` notation

If `C ≤ J` is the spanning graph obtained by isolating the bad roots of the
quotient `J`, use the **ambient** maximum degree as the padded side for `C`.
Only `C` needs the density lower limit; the excess and cap estimates may be
supplied on `J`. Taking `C = J` gives the unpruned form. No construction of
a root pruning or lifting of a copy through a quotient is asserted here.
-/

namespace Erdos713.LatinExtract
open Filter Topology SimpleGraph Finset
open scoped Classical

/-- Compare the two different implementations of ordered off-diagonal excess
in one direction, allowing edge deletion at the same time. -/
private theorem excess_le_seq {V : Type*} [Fintype V] {C J : SimpleGraph V} (h : C ≤ J) (j : ℕ) :
    Twins.excess C j ≤ Seq.exc J j := by
  rw [Twins.excess, Seq.exc, Fintype.sum_prod_type]
  apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
  by_cases e : x = y
  · simp [e]
  · simp only [if_pos e, if_neg e]
    apply Nat.sub_le_sub_right
    apply card_le_card
    intro z hz
    obtain ⟨hx, hy⟩ := Twins.mem_cn.mp hz
    exact Seq.mem_common.mpr ⟨h hx, h hy⟩

variable {R : ℕ → Type*} [∀ k, Fintype (R k)]
variable {C J : (k : ℕ) → SimpleGraph (R k)} {n t : ℕ → ℕ}

/-- Keep the ambient side `Δ(J k)` when applying Latin extraction to a
spanning core `C k`. In particular no independent variance, rate, or
`maxDegree` lower estimate for the pruned core is needed. -/
theorem normalized_of_seq_core (hn : Tendsto (fun k ↦ Fintype.card (R k)) atTop atTop)
    (hle : ∀ᶠ k in atTop, C k ≤ J k)
    (hd : Tendsto (fun k ↦ Seq.density (C k)) atTop (𝓝 1))
    (he : Seq.Rare (n := fun k ↦ Fintype.card (R k)) (fun k ↦ Seq.exc (J k) 1) 2)
    (hcap : Tendsto (fun k ↦ ((J k).maxDegree : ℝ) / Real.sqrt (Fintype.card (R k))) atTop (𝓝 1)) :
    Normalized C (fun k ↦ (J k).maxDegree) := by
  refine ⟨hn, ?_, ?_, hcap, ?_⟩
  · simpa only [flagRatio, Twins.card_flags_eq_twice_edges, Nat.cast_mul, Nat.cast_ofNat, Seq.density] using hd
  · apply (tendsto_const_nhds (x := (0 : ℝ))).squeeze'
      (show Tendsto (fun k ↦ (Seq.exc (J k) 1 : ℝ) / ordR (R k)^2) atTop (𝓝 0) from he)
    · exact .of_forall (fun k ↦ by unfold spillRatio; positivity)
    · filter_upwards [hle] with k hk
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast excess_le_seq hk 1
  · filter_upwards [hle] with k hk x
    rw [deg_eq_degree]
    exact (degree_le_of_le hk).trans ((J k).degree_le_maxDegree x)

/-- In the actual `Seq.density`/`Seq.exc` API, a near-linear quotient or its
density-preserving spanning core contains an ordinary `Binary.D` eventually. -/
theorem eventually_contains_seq_core (hn : Tendsto n atTop atTop)
    (hdouble : Tendsto (fun k ↦ 2 * (Fintype.card (R k) : ℝ) / (n k : ℝ)) atTop (𝓝 1))
    (horder : Tendsto (fun k ↦ (n k : ℝ) / (4 * (4 : ℝ)^t k)) atTop (𝓝 1))
    (hle : ∀ᶠ k in atTop, C k ≤ J k)
    (hd : Tendsto (fun k ↦ Seq.density (C k)) atTop (𝓝 1))
    (he : Seq.Rare (n := fun k ↦ Fintype.card (R k)) (fun k ↦ Seq.exc (J k) 1) 2)
    (hcap : Tendsto (fun k ↦ ((J k).maxDegree : ℝ) / Real.sqrt (Fintype.card (R k))) atTop (𝓝 1)) :
    ∀ᶠ k in atTop, Binary.D ⊑ C k :=
  (normalized_of_seq_core (quotient_grows_of_double hn hdouble) hle hd he hcap).eventually_contains_at_midpoint
    (quotient_midpoint_scale hdouble horder)

/-- Direct contradiction on an already split-Fano-free quotient; `hfree`
can be supplied by `hf.frequently` for any eventual freeness proof `hf`. -/
theorem no_free_at_midpoint_seq (hn : Tendsto n atTop atTop)
    (hdouble : Tendsto (fun k ↦ 2 * (Fintype.card (R k) : ℝ) / (n k : ℝ)) atTop (𝓝 1))
    (horder : Tendsto (fun k ↦ (n k : ℝ) / (4 * (4 : ℝ)^t k)) atTop (𝓝 1))
    (hd : Tendsto (fun k ↦ Seq.density (J k)) atTop (𝓝 1))
    (he : Seq.Rare (n := fun k ↦ Fintype.card (R k)) (fun k ↦ Seq.exc (J k) 1) 2)
    (hcap : Tendsto (fun k ↦ ((J k).maxDegree : ℝ) / Real.sqrt (Fintype.card (R k))) atTop (𝓝 1))
    (hfree : ∃ᶠ k in atTop, Binary.D.Free (J k)) : False := by
  have hc := eventually_contains_seq_core hn hdouble horder (.of_forall fun _ ↦ le_rfl) hd he hcap
  obtain ⟨k, hf, h⟩ := (hfree.and_eventually hc).exists
  exact hf h

end Erdos713.LatinExtract
