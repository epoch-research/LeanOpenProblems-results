import Submission.CoronaFrontierTail

/-!
# Ranked frontier tail DAG with fixed thresholds

Every nonterminal label has a downward frontier. Every registered parent and
ordinary component has strictly smaller finite rank. The uniform lower test
threshold and the input threshold are fixed before choosing the P2 cutoff.
The restoration budget is proved from the actual core/root ledgers. Thus the
one-step tail theorem has no source, cover, or numerical-budget assumptions.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset StationaryTree TreeCut
variable {A B V : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- The common test threshold for all lower-ranked labels in one step. It is
independent of the P2 cutoff; tails at this threshold are charged to their
already fixed canonical (possibly smaller) thresholds. -/
def lowerThreshold (r : A ⊕ B) (Q : ℕ) (N : Finset (A ⊕ B)) : ℕ :=
  C.scale ^ C.rank r N * (Q+1)

lemma lowerThreshold_pos (r : A ⊕ B) (Q : ℕ) (N : Finset (A ⊕ B)) :
    0 < C.lowerThreshold r Q N := by
  unfold lowerThreshold
  have hs : 0 < C.scale := lt_of_lt_of_le (by omega : 0 < 2) C.scale_two_le
  exact Nat.mul_pos (Nat.pow_pos hs) (Nat.zero_lt_succ _)

lemma parent_label_lower {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (r : A ⊕ B) (hr : r ∉ C.pendant p) (j : C.ParentIndex p) :
    C.labelRank r (C.parentLabel hN f p j) < C.labelRank r ⟨⟨N,hN⟩,f⟩ :=
  C.parent_rank_lt hN p r hr j.property.1 j.property.2.1

lemma ordinary_label_lower {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (r : A ⊕ B) (hr : r ∉ C.pendant p) (j : C.OrdinaryIndex p) :
    C.labelRank r (C.ordinaryLabel p j) < C.labelRank r ⟨⟨N,hN⟩,f⟩ :=
  C.component_rank_lt hN p r hr j.property.1

/-- No implicit root budget: g is the actual number of new parent roots. -/
theorem ranked_restoration_budget {N K : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hK : K ⊆ C.pendant p) (r : A ⊕ B) (Q : ℕ) (hp : Fintype.card (C.Port N) ≠ 1) :
    C.restorationQ hN p hK (C.lowerThreshold r Q N) ≤ C.threshold r Q ⟨⟨N,hN⟩,f⟩ := by
  let H := C.lowerThreshold r Q N
  have hH : 1 ≤ H := C.lowerThreshold_pos r Q N
  have ha := C.restoration_core_budget hN p hK
  have hg := C.restoration_root_budget hN p hK
  have hs : Fintype.card (A ⊕ B) + (Fintype.card (A ⊕ B) + Fintype.card A) ≤ C.scale := by
    unfold scale
    omega
  have hmul := Nat.mul_le_mul_right H ha
  have hsub : (N.card+K.card)*H - N.card ≤ (N.card+K.card)*H := Nat.sub_le _ _
  have hbudget : (N.card+K.card)*H - N.card + Fintype.card (C.NewRoots hN p hK) ≤ C.scale*H := by
    nlinarith
  calc
    _ ≤ C.scale*H := hbudget
    _ = C.threshold r Q ⟨⟨N,hN⟩,f⟩ := by
      rw [threshold,if_neg hp,pow_succ]
      dsimp [H,lowerThreshold,labelRank]
      ring

/-- The kernel-checked nonterminal tail DAG inequality. Every term on the
right is a literal-source tail at its own fixed lower-rank threshold, or the
actual P2 error, or the exact whole-pendant clean term. -/
theorem ranked_tail_step [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ v, 0 < G.degree v) {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    {N : Finset (A ⊕ B)} (hN : C.Admissible N) (f : C.Fold N) (p : C.Port N)
    (hM : C.Admissible (N ∪ C.pendant p)) (r : A ⊕ B) (hr : r ∉ C.pendant p)
    (hp : Fintype.card (C.Port N) ≠ 1) (Q ℓ : ℕ) (hℓ : 0 < ℓ)
    (side : V → Bool) (hside : ProperColor G side) :
    C.labelTail G side ⟨⟨N,hN⟩,f⟩ (C.threshold r Q ⟨⟨N,hN⟩,f⟩) ≤
      (Nat.choose (Fintype.card (C.SourceVertex _ (C.fullFold hN f p))) 2 : ℝ)/d +
      C.cleanTerm (V := V) p d (C.lowerThreshold r Q N) ℓ +
      (∑ j : C.ParentIndex p, C.labelTail G side (C.parentLabel hN f p j)
        (C.threshold r Q (C.parentLabel hN f p j))) +
      (∑ j : C.OrdinaryIndex p, C.labelTail G side (C.ordinaryLabel p j)
        (C.threshold r Q (C.ordinaryLabel p j))) +
      Fintype.card (C.PathIndex hN f p) * C.p2Error G side ℓ := by
  have hh := C.tail_step G hG hd hmin hN f p hM (C.threshold r Q ⟨⟨N,hN⟩,f⟩)
    (C.lowerThreshold r Q N) ℓ (C.lowerThreshold_pos r Q N) hℓ
    (fun K hK _ _ => C.ranked_restoration_budget hN f p hK r Q hp) side hside
  have hparents :
      (∑ j : C.ParentIndex p, C.labelTail G side (C.parentLabel hN f p j) (C.lowerThreshold r Q N)) ≤
      ∑ j : C.ParentIndex p, C.labelTail G side (C.parentLabel hN f p j)
        (C.threshold r Q (C.parentLabel hN f p j)) := by
    apply Finset.sum_le_sum
    intro j _
    apply C.labelTail_antitone
    exact C.threshold_of_lower_rank r Q (C.parent_label_lower hN f p r hr j)
  have hordinary :
      (∑ j : C.OrdinaryIndex p, C.labelTail G side (C.ordinaryLabel p j) (C.lowerThreshold r Q N)) ≤
      ∑ j : C.OrdinaryIndex p, C.labelTail G side (C.ordinaryLabel p j)
        (C.threshold r Q (C.ordinaryLabel p j)) := by
    apply Finset.sum_le_sum
    intro j _
    apply C.labelTail_antitone
    exact C.threshold_of_lower_rank r Q (C.ordinary_label_lower hN f p r hr j)
  exact hh.trans (add_le_add (add_le_add (add_le_add le_rfl hparents) hordinary) le_rfl)

/-- A nonretained admissible label has at least two ports. No zero-port labels
are silently treated as terminals. -/
lemma nonterminal_ports {N : Finset (A ⊕ B)} (hN : C.Admissible N)
    (hp : Fintype.card (C.Port N) ≠ 1) : 2 ≤ Fintype.card (C.Port N) := by
  have hh : 0 < Fintype.card (C.Port N) := Fintype.card_pos_iff.mpr (Admissible.port_nonempty C hN)
  omega

/-- A canonical geometric selector, independent of the host and every cutoff. -/
def frontier (r : A ⊕ B) (v : C.Label) (hv : Fintype.card (C.Port v.1.val) ≠ 1) : C.Port v.1.val :=
  Classical.choose (C.exists_downward_port v.1.property (C.nonterminal_ports v.1.property hv) r)

lemma frontier_down (r : A ⊕ B) (v : C.Label) (hv : Fintype.card (C.Port v.1.val) ≠ 1) :
    r ∉ C.pendant (C.frontier r v hv) :=
  (Classical.choose_spec (C.exists_downward_port v.1.property (C.nonterminal_ports v.1.property hv) r)).1

lemma frontier_parent_admissible (r : A ⊕ B) (v : C.Label) (hv : Fintype.card (C.Port v.1.val) ≠ 1) :
    C.Admissible (v.1.val ∪ C.pendant (C.frontier r v hv)) := by
  obtain ⟨q,hq⟩ := (Classical.choose_spec
    (C.exists_downward_port v.1.property (C.nonterminal_ports v.1.property hv) r)).2
  exact C.pendant_parent_admissible v.1.property (C.frontier r v hv) q hq

/-- Universal geometric closure of the whole finite source catalogue. -/
theorem catalogue_closure (r : A ⊕ B) (v : C.Label) (hv : Fintype.card (C.Port v.1.val) ≠ 1) :
    C.Admissible (v.1.val ∪ C.pendant (C.frontier r v hv)) ∧
    (∀ j : C.ParentIndex (C.frontier r v hv),
      C.labelRank r (C.parentLabel v.1.property v.2 (C.frontier r v hv) j) < C.labelRank r v) ∧
    (∀ j : C.OrdinaryIndex (C.frontier r v hv),
      C.labelRank r (C.ordinaryLabel (C.frontier r v hv) j) < C.labelRank r v) := by
  exact ⟨C.frontier_parent_admissible r v hv,
    fun j => C.parent_label_lower v.1.property v.2 _ r (C.frontier_down r v hv) j,
    fun j => C.ordinary_label_lower v.1.property v.2 _ r (C.frontier_down r v hv) j⟩

end Erdos571.CoronaFrontier.Core
