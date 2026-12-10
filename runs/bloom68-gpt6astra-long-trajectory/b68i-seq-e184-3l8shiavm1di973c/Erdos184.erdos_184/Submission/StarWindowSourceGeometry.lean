import Submission.StarWindowSourceBounds

/-!
# Graph-derived normal and source-private prospective source rows

The prospective coefficient tables are frozen from ORIGINAL graph adjacency,
fixed good anchors, exceptions and the pre-sampling orientation. Both the
`t/32` coefficient cap and the `pt` mean are proved from the good anchors'
actual external exposure. The random good-row test is NOT used in these sums.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSource
open StarWindowReturn StarWindowAtom StarWindowBernoulli
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (A X : Finset V) (home : V → Option H)

/-- Freeze size-qualified normal rows BEFORE sample-dependent omissions. -/
def normalProspectivePorts (y : V) : Finset V := Finset.univ.filter fun x =>
  x ∉ X ∧ 32 ≤ (StarWindowReturn.externalAnchors G A home x).card ∧ y ∈ normalRow G A home x

/-- Freeze size-qualified exceptional rows at ONE source host. -/
def exceptionalProspectivePorts (i : H) (y : V) : Finset V := Finset.univ.filter fun x =>
  x ∈ X ∧ home x ≠ some i ∧ 32 ≤ (exceptionalRow G A home i x).card ∧ y ∈ exceptionalRow G A home i x

lemma mem_external_of_cross {v x : V} (ha : G.Adj v x) (hc : home x ≠ home v) :
    x ∈ StarWindowAtom.externalRow G home v := by
  apply Finset.mem_sdiff.mpr
  exact ⟨(G.mem_neighborFinset _ _).mpr ha, by simp [hc]⟩

lemma normal_ports_receiver {y : V} : normalProspectivePorts G A X home y ⊆ StarWindowAtom.externalRow G home y := by
  intro x hx
  have hxc := (Finset.mem_filter.mp hx).2.2.2
  have hg := normalRow_geometry G A home hxc
  exact mem_external_of_cross G home hg.1.symm hg.2.2

lemma normal_ports_source {y v : V} :
    (normalProspectivePorts G A X home y).filter (fun x => v ∈ StarWindowReturn.externalAnchors G A home x) ⊆
      StarWindowAtom.externalRow G home v := by
  intro x hx
  have hs := (StarWindowReturn.mem_externalAnchors G A home x v).mp (Finset.mem_filter.mp hx).2
  exact mem_external_of_cross G home hs.1.symm (Ne.symm hs.2.2)

lemma normal_coefficient_bounds {t : ℝ} (ht : 0 ≤ t)
    (hexposure : ∀ v ∈ A, ((StarWindowAtom.externalRow G home v).card : ℝ) ≤ t) (y v : V) :
    0 ≤ coefficient (StarWindowReturn.externalAnchors G A home) (normalProspectivePorts G A X home y) v ∧
    coefficient (StarWindowReturn.externalAnchors G A home) (normalProspectivePorts G A X home y) v ≤ t / 32 := by
  refine ⟨coefficient_nonneg _ _ _, coefficient_le _ _ _ ?_ ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.2.1
  · by_cases hv : v ∈ A
    · have hc : (((normalProspectivePorts G A X home y).filter fun x => v ∈ StarWindowReturn.externalAnchors G A home x).card : ℝ) ≤
          (StarWindowAtom.externalRow G home v).card := by exact_mod_cast Finset.card_le_card (normal_ports_source G A X home)
      exact hc.trans (hexposure v hv)
    · have he : ((normalProspectivePorts G A X home y).filter fun x => v ∈ StarWindowReturn.externalAnchors G A home x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hv ((StarWindowReturn.mem_externalAnchors G A home x v).mp (Finset.mem_filter.mp hx).2).2.1
      rw [he, Finset.card_empty, Nat.cast_zero]
      exact ht

lemma normal_coefficient_mean {t p : ℝ} (hp : 0 ≤ p)
    (hexposure : ∀ v ∈ A, ((StarWindowAtom.externalRow G home v).card : ℝ) ≤ t)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) (hqp : ∀ v, q v ≤ p)
    {y : V} (hy : y ∈ A) :
    (∑ v, coefficient (StarWindowReturn.externalAnchors G A home) (normalProspectivePorts G A X home y) v * q v) ≤ p * t := by
  apply coefficient_mean_le _ _ q hq0 hq1 hp hqp
  · intro x hx
    have := (Finset.mem_filter.mp hx).2.2.1
    omega
  · exact (show ((normalProspectivePorts G A X home y).card : ℝ) ≤
        (StarWindowAtom.externalRow G home y).card by exact_mod_cast Finset.card_le_card (normal_ports_receiver G A X home)).trans
      (hexposure y hy)

lemma exceptional_ports_source {i : H} {y v : V} :
    (exceptionalProspectivePorts G A X home i y).filter (fun x => v ∈ exceptionalRow G A home i x) ⊆
      StarWindowAtom.externalRow G home v := by
  intro x hx
  have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  have hs := (mem_exceptionalRow G A home i x v).mp (Finset.mem_filter.mp hx).2
  exact mem_external_of_cross G home hs.1.symm (by rw [hs.2.2]; exact hp.2.1)

lemma exceptional_ports_receiver {i : H} {y : V} :
    exceptionalProspectivePorts G A X home i y ⊆ StarWindowAtom.externalRow G home y := by
  intro x hx
  have hp := (Finset.mem_filter.mp hx).2
  have hs := (mem_exceptionalRow G A home i x y).mp hp.2.2.2
  exact mem_external_of_cross G home hs.1.symm (by rw [hs.2.2]; exact hp.2.1)

lemma exceptional_coefficient_bounds {t : ℝ} (ht : 0 ≤ t)
    (hexposure : ∀ v ∈ A, ((StarWindowAtom.externalRow G home v).card : ℝ) ≤ t) (i : H) (y v : V) :
    0 ≤ coefficient (exceptionalRow G A home i) (exceptionalProspectivePorts G A X home i y) v ∧
    coefficient (exceptionalRow G A home i) (exceptionalProspectivePorts G A X home i y) v ≤ t / 32 := by
  refine ⟨coefficient_nonneg _ _ _, coefficient_le _ _ _ ?_ ?_⟩
  · intro x hx; exact (Finset.mem_filter.mp hx).2.2.2.1
  · by_cases hv : v ∈ A
    · have hc : (((exceptionalProspectivePorts G A X home i y).filter fun x => v ∈ exceptionalRow G A home i x).card : ℝ) ≤
          (StarWindowAtom.externalRow G home v).card := by exact_mod_cast Finset.card_le_card (exceptional_ports_source G A X home)
      exact hc.trans (hexposure v hv)
    · have he : ((exceptionalProspectivePorts G A X home i y).filter fun x => v ∈ exceptionalRow G A home i x) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hv ((mem_exceptionalRow G A home i x v).mp (Finset.mem_filter.mp hx).2).2.1
      rw [he, Finset.card_empty, Nat.cast_zero]
      exact ht

lemma exceptional_coefficient_mean {t p : ℝ} (hp : 0 ≤ p)
    (hexposure : ∀ v ∈ A, ((StarWindowAtom.externalRow G home v).card : ℝ) ≤ t)
    (q : V → ℝ) (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) (hqp : ∀ v, q v ≤ p)
    (i : H) {y : V} (hy : y ∈ A) :
    (∑ v, coefficient (exceptionalRow G A home i) (exceptionalProspectivePorts G A X home i y) v * q v) ≤ p * t := by
  apply coefficient_mean_le _ _ q hq0 hq1 hp hqp
  · intro x hx; have := (Finset.mem_filter.mp hx).2.2.2.1; omega
  · exact (show ((exceptionalProspectivePorts G A X home i y).card : ℝ) ≤
        (StarWindowAtom.externalRow G home y).card by exact_mod_cast Finset.card_le_card (exceptional_ports_receiver G A X home)).trans
      (hexposure y hy)

end StarWindowSource
