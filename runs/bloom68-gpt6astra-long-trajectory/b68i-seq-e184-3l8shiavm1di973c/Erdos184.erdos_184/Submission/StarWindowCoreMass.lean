import Submission.StarWindowCoreAnchors

/-!
# Eligible mass survives actual trim/split preparation

Trimmed eligible stars and bad surviving anchors are charged to the same
pre-discard original edge ledger. The density gate is explicit and purely
numeric; it is not an assumed partition or an assumed desired conclusion.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma incidence_markov (L : Finset (Sym2 V)) (hL : L ⊆ G.edgeFinset)
    (S : Finset V) {r : ℝ} (hr : 0 < r) (hrow : ∀ v ∈ S, r ≤ (incidence L v : ℝ)) :
    (S.card : ℝ) ≤ 2 * (L.card : ℝ) / r := by
  apply (le_div_iff₀ hr).mpr
  calc
    (S.card : ℝ) * r = ∑ _ ∈ S, r := by simp
    _ ≤ ∑ v ∈ S, (incidence L v : ℝ) := Finset.sum_le_sum hrow
    _ ≤ ∑ v, (incidence L v : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = _ := sum_incidence_real G L hL

variable {Ω P : Finset V} (hP : P ⊆ Ω)
variable (hclosed : ∀ v ∈ P, ∀ w, G.Adj v w → w ∈ Ω)
variable {d a h t : ℝ} (T : Peeling (fullStarGraph G Ω P) d a Ω)
include hP hclosed

/-- Original eligible labels that survive trimming but fail their own reference's
external-degree test. This is a sampling exclusion only. -/
def badSurvivors : Finset V := P \ (T.trimmed ∪ anchors G P t T.cores)

lemma trimmed_eligible_card_le (hh : 0 < h) (hdegree : ∀ v ∈ P, h ≤ (G.degree v : ℝ)) :
    ((P ∩ T.trimmed).card : ℝ) ≤ 2 * (T.loss.card : ℝ) / h := by
  apply incidence_markov (fullStarGraph G Ω P) T.loss T.loss_subset_edges _ hh
  intro v hv
  have hv' := Finset.mem_inter.mp hv
  have hi : (G.degree v : ℝ) ≤ incidence T.loss v := by
    exact_mod_cast eligible_trimmed_degree_le_loss G Ω P hP hclosed T hv'.1 hv'.2
  exact (hdegree v hv'.1).trans hi

lemma badSurvivors_row {v : V} (hv : v ∈ badSurvivors G T (t := t)) :
    t < (incidence T.loss v : ℝ) := by
  have hv' := Finset.mem_sdiff.mp hv
  have hvT : v ∉ T.trimmed := fun ht => hv'.2 (Finset.mem_union_left _ ht)
  have hvA : v ∉ anchors G P t T.cores := fun ha => hv'.2 (Finset.mem_union_right _ ha)
  have hvpart : v ∈ T.trimmed ∪ T.cores.biUnion id := by
    rw [T.labels_partition]
    exact hP hv'.1
  obtain ⟨U, hU, hvU⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hvpart).resolve_left hvT)
  have ht : t < (externalDegree G U v : ℝ) := by
    apply lt_of_not_ge
    intro he
    apply hvA
    exact Finset.mem_biUnion.mpr ⟨U, hU,
      (mem_goodEligible G P t U v).mpr ⟨hv'.1, hvU, he⟩⟩
  have hi : (externalDegree G U v : ℝ) ≤ incidence T.loss v := by
    exact_mod_cast eligible_external_le_loss G Ω P hP hclosed T hU hv'.1 hvU
  exact ht.trans_le hi

lemma badSurvivors_card_le (ht : 0 < t) :
    ((badSurvivors G T (t := t)).card : ℝ) ≤ 2 * (T.loss.card : ℝ) / t := by
  apply incidence_markov (fullStarGraph G Ω P) T.loss T.loss_subset_edges _ ht
  intro v hv
  exact (badSurvivors_row G hP hclosed T hv).le

lemma eligible_card_le_parts :
    (P.card : ℝ) ≤ ((P ∩ T.trimmed).card : ℝ) +
      (badSurvivors G T (t := t)).card + (anchors G P t T.cores).card := by
  classical
  have hs : P ⊆ (P ∩ T.trimmed) ∪
      (badSurvivors G T (t := t) ∪ anchors G P t T.cores) := by
    intro v hv
    by_cases hvt : v ∈ T.trimmed
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvt⟩)
    by_cases hva : v ∈ anchors G P t T.cores
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hva)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨hv, by simp [hvt, hva]⟩))
  have hcard := (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  exact_mod_cast (by simpa only [Nat.add_assoc] using hcard)

/-- At least `3N/16` good eligible labels remain after low-density whole-core
discards. All numerical gates are exposed and all partitions come from the
proved finite execution. -/
theorem retained_anchor_mass (hh : 0 < h) (ht : 0 < t)
    (hdegree : ∀ v ∈ P, h ≤ (G.degree v : ℝ))
    (hdensity : (Ω.card : ℝ) / 4 ≤ (P.card : ℝ))
    (hloss : (T.loss.card : ℝ) < 2 * (Ω.card : ℝ) * d)
    (hmass : 4 * d / h + 4 * d / t ≤ (1 / 32 : ℝ)) :
    3 * (Ω.card : ℝ) / 16 ≤
      (anchors G P t (retainedCores G P t T.cores)).card := by
  have htrim := trimmed_eligible_card_le G hP hclosed T hh hdegree
  have hbad := badSurvivors_card_le G hP hclosed T ht
  have hboth : ((P ∩ T.trimmed).card : ℝ) + (badSurvivors G T (t := t)).card ≤
      (Ω.card : ℝ) / 32 := by
    calc
      ((P ∩ T.trimmed).card : ℝ) + (badSurvivors G T (t := t)).card ≤
          2 * (T.loss.card : ℝ) / h + 2 * (T.loss.card : ℝ) / t := add_le_add htrim hbad
      _ ≤ (4 * (Ω.card : ℝ) * d) / h + (4 * (Ω.card : ℝ) * d) / t := by
        exact add_le_add (div_le_div_of_nonneg_right (by linarith) hh.le)
          (div_le_div_of_nonneg_right (by linarith) ht.le)
      _ = (Ω.card : ℝ) * (4 * d / h + 4 * d / t) := by ring
      _ ≤ (Ω.card : ℝ) * (1 / 32) :=
        mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)
      _ = _ := by ring
  have hparts := eligible_card_le_parts G (hP := hP) (hclosed := hclosed) T (t := t)
  have hdiscard := discarded_good_mass_le G P t T.cores_disjoint
  have horder : (∑ U ∈ T.cores, (U.card : ℝ)) ≤ (Ω.card : ℝ) := by
    exact_mod_cast T.sum_core_card_le
  linarith

end StarWindow
