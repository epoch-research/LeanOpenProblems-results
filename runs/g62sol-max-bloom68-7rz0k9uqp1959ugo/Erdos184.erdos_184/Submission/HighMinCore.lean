import Submission.PoolClose
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Quotient edge accounting for the high minimum degree reduction

The working graph consists exactly of the edges between different connected
components of the heavy quotient. Counting across the disjoint core partition
bounds the whole working graph, not just a single cut.
-/

namespace Erdos184.HighMin

open SimpleGraph CutDense Pool
open scoped BigOperators

universe u
variable {V : Type u} {G : SimpleGraph V} {s : Finset V}

private lemma degreeIn_congr_adj {G H : SimpleGraph V} {a : Finset V} {v : V}
    (h : ∀ w ∈ a, G.Adj v w ↔ H.Adj v w) : degreeIn G a v = degreeIn H a v := by
  classical
  unfold degreeIn
  congr 1
  ext w
  simp only [Finset.mem_filter]
  exact and_congr_right (h w)

private lemma crossEdges_congr_adj {G H : SimpleGraph V} {a b : Finset V}
    (h : ∀ v ∈ a, ∀ w ∈ b, G.Adj v w ↔ H.Adj v w) : crossEdges G a b = crossEdges H a b :=
  Finset.sum_congr rfl (fun v hv ↦ degreeIn_congr_adj (h v hv))

private lemma crossEdges_eq_zero {G : SimpleGraph V} {a b : Finset V}
    (h : ∀ v ∈ a, ∀ w ∈ b, ¬G.Adj v w) : crossEdges G a b = 0 := by
  have he : crossEdges G a b = crossEdges ⊥ a b :=
    crossEdges_congr_adj (fun v hv w hw ↦ by simp [h v hv w hw])
  rw [he]
  simp [crossEdges, degreeIn]

private lemma crossEdges_graph_mono {G H : SimpleGraph V} (h : G ≤ H) (a b : Finset V) :
    crossEdges G a b ≤ crossEdges H a b := by
  classical
  exact Finset.sum_le_sum (fun v _ ↦ Finset.card_le_card (fun w hw ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, h (Finset.mem_filter.mp hw).2⟩))

private lemma crossEdges_parts_left [DecidableEq V] (G : SimpleGraph V) (P : Finpartition s)
    (t : Finset V) : ∑ a ∈ P.parts, crossEdges G a t = crossEdges G s t := by
  simp only [crossEdges]
  have h := Finset.sum_biUnion (f := degreeIn G t) P.disjoint
  rw [P.biUnion_parts] at h
  exact h.symm

private lemma crossEdges_parts_right [DecidableEq V] (G : SimpleGraph V) (P : Finpartition s)
    (t : Finset V) : ∑ a ∈ P.parts, crossEdges G t a = crossEdges G t s := by
  simp_rw [crossEdges_comm G t]
  exact crossEdges_parts_left G P t

/-- The ordered edge count on a finite support counts each edge twice. -/
lemma crossEdges_self [Fintype V] (hG : On G s) : crossEdges G s s = 2 * edgeCount G := by
  classical
  have hdeg (v : V) : degreeIn G s v = G.degree v := by
    rw [← degreeIn_univ]
    unfold degreeIn
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨(hG h).2, h⟩⟩
  simp only [crossEdges, hdeg]
  rw [edgeCount_eq_card_edgeFinset, ← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv ↦ ?_)
  exact (G.degree_eq_zero_iff_notMem_support v).mpr fun h ↦ by
    obtain ⟨w, hw⟩ := (G.mem_support).mp h
    exact hv (hG hw).1

/-- A simple graph on a small support can be packed by single edges. -/
lemma edgeCount_le_card_sq [Fintype V] (hG : On G s) : edgeCount G ≤ s.card ^ 2 := by
  have h : crossEdges G s s ≤ s.card ^ 2 := by
    calc
      crossEdges G s s ≤ ∑ _v ∈ s, s.card := Finset.sum_le_sum (fun v _ ↦ degreeIn_le_card G s v)
      _ = _ := by simp [pow_two]
  rw [crossEdges_self hG] at h
  omega

variable [DecidableEq V]

/-- The original heavy-core quotient; isolated core labels are allowed. -/
def quotient (G : SimpleGraph V) (P : Finpartition s) (E : ℝ) : SimpleGraph (Finset V) :=
  PoolClose.heavyQuotient P.parts (Heavy G s P.part E) (fun {_ _} h ↦ h.symm)
    (not_heavy_self G s P.part E)

/-- Original edges whose two labels are not reachable in the heavy quotient. -/
def working (G : SimpleGraph V) (P : Finpartition s) (E : ℝ) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ ¬(quotient G P E).Reachable (P.part v) (P.part w)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hr ↦ h.2 hr.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

lemma working_le (P : Finpartition s) (E : ℝ) : working G P E ≤ G := fun _ _ h ↦ h.1

lemma working_independent (P : Finpartition s) (E : ℝ) {i : Finset V} (hi : i ∈ P.parts)
    {v w : V} (hv : v ∈ i) (hw : w ∈ i) : ¬(working G P E).Adj v w := by
  intro h
  apply h.2
  rw [P.part_eq_of_mem hi hv, P.part_eq_of_mem hi hw]

private lemma working_not_on_heavy (P : Finpartition s) {E : ℝ} {i j : Finset V}
    (hi : i ∈ P.parts) (hj : j ∈ P.parts) (hh : Heavy G s P.part E i j)
    {v w : V} (hv : v ∈ i) (hw : w ∈ j) : ¬(working G P E).Adj v w := by
  intro h
  apply h.2
  rw [P.part_eq_of_mem hi hv, P.part_eq_of_mem hj hw]
  exact (show (quotient G P E).Adj i j from ⟨hh, hi, hj⟩).reachable

private lemma working_pair_le (P : Finpartition s) (E : ℕ) {i j : Finset V}
    (hi : i ∈ P.parts) (hj : j ∈ P.parts) : crossEdges (working G P E) i j ≤ E := by
  classical
  by_cases hij : i = j
  · subst j
    rw [crossEdges_eq_zero (fun _ hv _ hw ↦ working_independent P E hi hv hw)]
    exact Nat.zero_le _
  by_cases hh : Heavy G s P.part E i j
  · rw [crossEdges_eq_zero (fun _ hv _ hw ↦ working_not_on_heavy P hi hj hh hv hw)]
    exact Nat.zero_le _
  · refine (crossEdges_graph_mono (working_le P E) _ _).trans (Nat.le_of_lt ?_)
    have h : (crossEdges G i j : ℝ) < E := by
      apply lt_of_not_ge
      intro hE
      apply hh
      exact ⟨hij, by simpa only [core_finpartition_full P hi, core_finpartition_full P hj] using hE⟩
    exact_mod_cast h

/-- The sum over all ordered pairs of parts charges at most `E` per pair. -/
lemma working_ordered_count (P : Finpartition s) (E : ℕ) :
    crossEdges (working G P E) s s ≤ P.parts.card ^ 2 * E := by
  rw [← crossEdges_parts_left _ P s]
  calc
    _ = ∑ i ∈ P.parts, ∑ j ∈ P.parts, crossEdges (working G P E) i j :=
      Finset.sum_congr rfl (fun i _ ↦ (crossEdges_parts_right _ P i).symm)
    _ ≤ ∑ _i ∈ P.parts, ∑ _j ∈ P.parts, E :=
      Finset.sum_le_sum (fun _ hi ↦ Finset.sum_le_sum (fun _ hj ↦ working_pair_le P E hi hj))
    _ = _ := by simp [pow_two, mul_assoc]

omit [DecidableEq V] in
/-- Charging each port at least `D` incidences bounds the number of ports. -/
lemma card_ports_mul_le [Fintype V] {F : SimpleGraph V} (hF : On F s)
    {B : Finset V} {D : ℕ} (hB : B ⊆ s) (hdeg : ∀ v ∈ B, D ≤ degreeIn F s v) :
    B.card * D ≤ 2 * edgeCount F := by
  rw [← crossEdges_self hF]
  calc
    B.card * D = ∑ _v ∈ B, D := by simp
    _ ≤ crossEdges F B s := Finset.sum_le_sum hdeg
    _ ≤ crossEdges F s s := crossEdges_mono F hB Finset.Subset.rfl

/-- The complement of the working edges (and any further edges) stays within
components of the original heavy quotient. -/
lemma remainder_reachable (P : Finpartition s) (E : ℝ) (U : SimpleGraph V) {v w : V}
    (h : (G \ (working G P E ⊔ U)).Adj v w) :
    (quotient G P E).Reachable (P.part v) (P.part w) := by
  classical
  obtain ⟨hG, hnot⟩ := (sdiff_adj _ _ _ _).mp h
  by_contra hbad
  exact hnot (Or.inl ⟨hG, hbad⟩)

/-- Every original bridge of a heavy pair survives the crossing lift. -/
lemma remainder_heavy_count (P : Finpartition s) {E : ℝ} {U : SimpleGraph V}
    (hU : ∀ ⦃v w⦄, U.Adj v w → ∃ i ∈ P.parts, v ∈ i ∧ w ∈ i)
    {i j : Finset V} (hi : i ∈ P.parts) (hj : j ∈ P.parts) (hh : Heavy G s P.part E i j) :
    crossEdges (G \ (working G P E ⊔ U)) (core s P.part i) (core s P.part j) =
      crossEdges G (core s P.part i) (core s P.part j) := by
  rw [core_finpartition_full P hi, core_finpartition_full P hj]
  apply crossEdges_congr_adj
  intro v hv w hw
  rw [sdiff_adj]
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rintro (hF | hu)
  · exact working_not_on_heavy P hi hj hh hv hw hF
  · obtain ⟨a, ha, hva, hwa⟩ := hU hu
    exact hh.1 ((P.eq_of_mem_parts hi ha hv hva).trans (P.eq_of_mem_parts hj ha hw hwa).symm)

/-- Inside one core, the only spent edges belong to the routing graph. -/
lemma remainder_core_loss (P : Finpartition s) (E : ℝ) {U : SimpleGraph V} (hU : U ≤ G)
    {J : ℕ} (hdeg : ∀ v, degreeIn U s v ≤ J) {i : Finset V} (hi : i ∈ P.parts)
    {v : V} (hv : v ∈ i) : degreeIn (G \ (G \ (working G P E ⊔ U))) i v ≤ J := by
  rw [sdiff_sdiff_eq_self (sup_le (working_le P E) hU)]
  have heq : degreeIn (working G P E ⊔ U) i v = degreeIn U i v := by
    apply degreeIn_congr_adj
    intro w hw
    rw [sup_adj, or_iff_right (working_independent P E hi hv hw)]
  rw [heq]
  exact (degreeIn_mono U (P.subset hi) v).trans (hdeg v)

end Erdos184.HighMin
