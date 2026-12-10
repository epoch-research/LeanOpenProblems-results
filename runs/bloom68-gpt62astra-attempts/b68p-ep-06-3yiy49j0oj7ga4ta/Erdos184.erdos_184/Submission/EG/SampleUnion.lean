import Submission.EG.SampleTails

namespace EG.Sampling

/-- Sum the tail allowances for two events on each nonempty vertex subset.
Counting subsets by the product formula avoids a separate binomial-coefficient estimate. -/
theorem double_budget {α : Type*} [DecidableEq α] (U : Finset α) (z : ℝ)
    (hz : 0 ≤ z) (hsmall : (U.card : ℝ) * z ≤ 1 / 4) :
    (∑ A ∈ U.powerset.erase ∅, (z ^ A.card + z ^ A.card)) < 1 := by
  classical
  have hsum : (∑ A ∈ U.powerset, z ^ A.card) = (1 + z) ^ U.card := by
    simpa using (Finset.prod_one_add (f := fun _ : α => z) U).symm
  have hprod : (1 + z) ^ U.card ≤ Real.exp ((U.card : ℝ) * z) := by
    simpa using Real.prod_one_add_le_exp_sum U (f := fun _ => z) (fun _ => hz)
  have he := U.powerset.sum_erase_add (fun A => z ^ A.card) (show ∅ ∈ U.powerset by simp)
  simp only [Finset.card_empty, pow_zero, hsum] at he
  have hexp : Real.exp ((1:ℝ)/4) ≤ 4 / 3 := by
    convert Real.exp_bound_div_one_sub_of_interval (x := (1:ℝ)/4) (by norm_num) (by norm_num) using 1; norm_num
  rw [Finset.sum_add_distrib]
  linarith only [he, hprod.trans ((Real.exp_le_exp.mpr hsmall).trans hexp)]

/-- Sample existence under explicit margins for the two tails and their union budget. -/
theorem sample_of_margins (E : Edges ℕ) (U : Finset ℕ) {p g h d t X : ℝ} {n0 : ℕ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hX : (U.card : ℝ) ≤ X) (hn0 : 0 < n0)
    (hex : Expands E U g) (hcut : h + d ≤ p * g / 2) (hscale : p * Real.exp t * X ^ eps ≤ 1)
    (hdense : ∀ w : ℕ, n0 ≤ w → d * w ≤ (t - 1) * (w : ℝ) ^ (2 - eps))
    (hbudget : (U.card : ℝ) * Real.exp (-d) ≤ 1 / 4) :
    ∃ R ⊆ E, Expands R U h ∧ HerSparse R U n0 := by
  classical
  let I := U.powerset.erase ∅
  let bad (A : Finset ℕ) (R : Edges ℕ) := badCut U h A R ∨ badDense n0 A R
  have hle : ∀ A ∈ I, mass E p (bad A) ≤ Real.exp (-d) ^ A.card + Real.exp (-d) ^ A.card := by
    intro A hA
    have ha := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
    have hw : (A.card : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.card_le_card ha)).trans hX
    exact (mass_or_le E hp hp' _ _).trans (add_le_add (cut_tail E U A hp hp' ha hex hcut)
      (dense_tail E A hp hp' ht hw hscale (fun hlarge =>
        ⟨Nat.cast_pos.mpr (hn0.trans_le hlarge), hdense _ hlarge⟩)))
  obtain ⟨R, hR, hgood⟩ := exists_avoiding E hp hp' I bad ((Finset.sum_le_sum hle).trans_lt
    (double_budget U _ (Real.exp_nonneg _) hbudget))
  have memI {A : Finset ℕ} (ha : A ⊆ U) (hne : A.Nonempty) : A ∈ I :=
    Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_powerset.mpr ha⟩
  refine ⟨R, hR, expands_of_small_side ?_, ?_⟩
  · intro A ha hne hs
    exact le_of_not_gt fun hfail => hgood A (memI ha hne) (Or.inl ⟨hs, hfail⟩)
  · intro A ha hlarge
    have hne := Finset.card_pos.mp (hn0.trans_le hlarge)
    exact le_of_not_gt fun hfail => hgood A (memI ha hne) (Or.inr ⟨hlarge, hfail⟩)

end EG.Sampling
