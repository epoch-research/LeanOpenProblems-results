import Submission.CompactBudget

/-!
# The working and reserved graphs of the compact reduction

Only vertices outside the core and its heavy attachments can send a working edge into
the core. After routing, the reserved graph still has high minimum degree on the union.
-/

namespace Erdos184.Compact

open Finset SimpleGraph CutDense CoreThreshold CoreThreshold.LocalRouting
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {s C S A : Finset V} {d c : ℝ}

lemma union_subset_support [DecidableEq V] (h : Selection G s d C S c) : C ∪ S ⊆ s :=
  Finset.union_subset h.isCore.subset (fun _ hv ↦ (h.mem_heavy_iff.mp hv).1)

private lemma degreeIn_congr_adj {F H : SimpleGraph V} {W : Finset V} {v : V}
    (h : ∀ w ∈ W, F.Adj v w ↔ H.Adj v w) : degreeIn F W v = degreeIn H W v := by
  classical
  unfold degreeIn
  congr 1
  ext w
  simp only [Finset.mem_filter]
  exact and_congr_right (h w)

private lemma degreeIn_restrict_eq {W : Finset V} {v : V} (hv : v ∈ A) (hW : W ⊆ A) :
    degreeIn (DFS.restrict G A) W v = degreeIn G W v := by
  apply degreeIn_congr_adj
  intro w hw
  simp [hv, hW hw]

lemma cutDense_restrict [DecidableEq V] {W : Finset V} {α : ℝ} (hW : W ⊆ A)
    (hdense : IsCutDense G α W) : IsCutDense (DFS.restrict G A) α W := by
  intro X hX
  have heq : crossEdges (DFS.restrict G A) X (W \ X) = crossEdges G X (W \ X) :=
    Finset.sum_congr rfl fun _ hv ↦ degreeIn_restrict_eq (hW (hX hv)) (Finset.sdiff_subset.trans hW)
  rw [heq]
  exact hdense X hX

lemma working_independent {v w : V} (hv : v ∈ A) (hw : w ∈ A) :
    ¬(G \ DFS.restrict G A).Adj v w :=
  fun h ↦ (outside_adj_iff.mp h).2.elim (fun hv' ↦ hv' hv) (fun hw' ↦ hw' hw)

private lemma degreeIn_zero {F : SimpleGraph V} {W : Finset V} {v : V}
    (h : ∀ w ∈ W, ¬F.Adj v w) : degreeIn F W v = 0 := by
  classical
  unfold degreeIn
  rw [Finset.filter_eq_empty_iff.mpr (fun _ hw ↦ h _ hw), Finset.card_empty]

lemma working_degree_sdiff [DecidableEq V] {W : Finset V} {v : V} (hv : v ∈ A) (hW : W ⊆ A) :
    degreeIn (G \ DFS.restrict G A) (s \ W) v = degreeIn (G \ DFS.restrict G A) s v := by
  classical
  unfold degreeIn
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
    fun h ↦ ⟨⟨h.1, fun hw ↦ working_independent hv (hW hw) h.2⟩, h.2⟩⟩

/-- The same crossing budget holds for all of `C`, not just for each cluster. -/
lemma working_crossEdges_le [DecidableEq V] (h : Selection G s d C S c) {W : Finset V}
    (hW : W ⊆ C) : (crossEdges (G \ DFS.restrict G (C ∪ S)) W (s \ W) : ℝ) ≤
      requestMass (s.card : ℝ) c := by
  let A := C ∪ S
  let F := G \ DFS.restrict G A
  have hWA : W ⊆ A := hW.trans Finset.subset_union_left
  have hfar : crossEdges F (s \ A) W = crossEdges F (s \ W) W := by
    refine Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hvfar ↦ ?_)
    · obtain ⟨hvs, hvA⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨hvs, fun hvW ↦ hvA (hWA hvW)⟩
    · have hvA : v ∈ A := by
        by_contra hnot
        exact hvfar (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hnot⟩)
      exact degreeIn_zero (fun _ hw ↦ working_independent hvA (hWA hw))
  have hdeg (v : V) (hv : v ∈ s \ A) : (degreeIn F W v : ℝ) ≤ attachment (s.card : ℝ) c := by
    have ⟨hvs, hvA⟩ := Finset.mem_sdiff.mp hv
    have hvC : v ∉ C := fun hvC ↦ hvA (Finset.mem_union_left _ hvC)
    have hvS : v ∉ S := fun hvS ↦ hvA (Finset.mem_union_right _ hvS)
    have heta : (degreeIn G C v : ℝ) < attachment (s.card : ℝ) c :=
      lt_of_not_ge (fun hdeg ↦ hvS (h.mem_heavy_iff.mpr ⟨hvs, hvC, hdeg⟩))
    have heq : degreeIn F W v = degreeIn G W v :=
      degreeIn_congr_adj (fun _ _ ↦ outside_adj_iff.trans
        ⟨And.left, fun ha ↦ ⟨ha, Or.inl hvA⟩⟩)
    rw [heq]
    exact (Nat.cast_le.mpr (degreeIn_mono G hW v)).trans heta.le
  calc
    (crossEdges F W (s \ W) : ℝ) = ∑ v ∈ s \ A, (degreeIn F W v : ℝ) := by
      rw [crossEdges_comm F W, ← hfar, crossEdges, Nat.cast_sum]
    _ ≤ ∑ _v ∈ s \ A, attachment (s.card : ℝ) c := Finset.sum_le_sum hdeg
    _ = ((s \ A).card : ℝ) * attachment (s.card : ℝ) c := by simp
    _ ≤ (s.card : ℝ) * attachment (s.card : ℝ) c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
        ((Real.rpow_nonneg (Nat.cast_nonneg s.card) _).trans h.attachment_lower)
    _ = requestMass (s.card : ℝ) c := (requestMass_eq _ _).symm

lemma working_edgeCount_le [DecidableEq V] (h : Selection G s d C S c) (hG : On G s) :
    (edgeCount (G \ DFS.restrict G (C ∪ S)) : ℝ) ≤
      c * (s.card : ℝ) * ((s.card : ℝ) - C.card) := by
  have hle : G \ DFS.restrict G (C ∪ S) ≤ G \ DFS.restrict G C :=
    sdiff_le_sdiff_left (DFS.restrict_mono Finset.subset_union_left)
  have hF : On (G \ DFS.restrict G C) s := fun _ _ hv ↦ hG ((sdiff_adj _ _ _ _).mp hv).1
  have hcount : edgeCount (G \ DFS.restrict G (C ∪ S)) ≤ edgeCount (G \ DFS.restrict G C) :=
    Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr hle) (finite_edgeSet_of_on hF)
  exact (Nat.cast_le.mpr hcount).trans h.outside_edges_le

/-- The reserved graph after routing still qualifies for the high-minimum-degree bound. -/
lemma reserve_highMin [DecidableEq V] (h : Selection G s d C S c) (hb : Budget (s.card : ℝ) c)
    {U : SimpleGraph V} (hU : U ≤ DFS.restrict G (C ∪ S)) (hUC : On U C)
    (hUdeg : ∀ v, degreeIn U s v ≤ endpointCap (s.card : ℝ) c + 2 * visitCap (s.card : ℝ) c) :
    MinDegreeOn (DFS.restrict G (C ∪ S) \ U) (C ∪ S) (((C ∪ S).card : ℝ) ^ (999 / 1000 : ℝ)) := by
  let A := C ∪ S
  let H := DFS.restrict G A
  let q : ℝ := s.card
  have hAs : A ⊆ s := union_subset_support h
  have htarget : (A.card : ℝ) ^ (999 / 1000 : ℝ) ≤ attachment q c := calc
    _ ≤ q ^ (999 / 1000 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Finset.card_le_card hAs)) (by norm_num)
    _ ≤ q ^ (1999 / 2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.one_le_order (by norm_num)
    _ ≤ _ := h.attachment_lower
  intro v hv
  apply htarget.trans
  have hsplit : (degreeIn U A v : ℝ) + (degreeIn (H \ U) A v : ℝ) = (degreeIn H A v : ℝ) := by
    exact_mod_cast degreeIn_subgraph_add_sdiff hU A v
  have hbase : (degreeIn G C v : ℝ) ≤ (degreeIn H A v : ℝ) := by
    rw [degreeIn_restrict_eq hv (Finset.Subset.refl A)]
    exact Nat.cast_le.mpr (degreeIn_mono G Finset.subset_union_left v)
  rcases Finset.mem_union.mp hv with hvC | hvS
  · have hbase' := (h.isCore.minDegree v hvC).trans hbase
    have hused : (degreeIn U A v : ℝ) ≤ lossScale q c / 8 :=
      (Nat.cast_le.mpr ((degreeIn_mono U hAs v).trans (hUdeg v))).trans hb.degree_le
    have hroom := attachment_add_loss_le (q := q) (Nat.cast_nonneg _) h.scale_pos.le
      (h.scale_upper.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
    change attachment q c ≤ (degreeIn (H \ U) A v : ℝ)
    linarith only [hsplit, hbase', hused, hroom]
  · have ⟨_, hvC, hvη⟩ := h.mem_heavy_iff.mp hvS
    have hzero : degreeIn U A v = 0 := degreeIn_zero (fun _ _ hvw ↦ hvC (hUC hvw).1)
    rw [hzero, Nat.cast_zero, zero_add] at hsplit
    exact (hvη.trans hbase).trans_eq hsplit.symm

end Erdos184.Compact
