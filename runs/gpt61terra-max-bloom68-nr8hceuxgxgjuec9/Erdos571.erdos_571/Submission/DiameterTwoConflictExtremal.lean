import Submission.VertexEdgeConflict

/-!
# A diameter-two extremal transfer for local conflicts

For an arbitrary diameter-two pattern, adding locally bounded vertex
conflicts to an edge-conflict problem costs at most a linear number of
host edges and an explicit increase in the *local* edge-conflict bound.
The result does not assume or imply a global conflict bound.
-/

open Finset SimpleGraph Filter Asymptotics
open scoped Classical

namespace E571DiameterTwoConflict

open E571EdgeConflict E571VertexEdgeConflict

variable {U : Type*} (F : SimpleGraph U)

/-- Finite hosts admitting some symmetric locally bounded edge relation
for which no edge-clean copy exists. -/
noncomputable def edgeAdmissible (q n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter fun G => ∃ RE : Sym2 (Fin n) → Sym2 (Fin n) → Prop,
    Std.Symm RE ∧ LocallyBounded G RE q ∧ ¬ CleanCopy F G RE

/-- Finite hosts admitting simultaneous vertex and edge conflicts for
which no jointly clean copy exists. -/
noncomputable def jointAdmissible (qV qE n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  univ.filter fun G => ∃ (RV : Fin n → Fin n → Prop) (RE : Sym2 (Fin n) → Sym2 (Fin n) → Prop),
    Std.Symm RV ∧ Std.Symm RE ∧ LocallyVertexBounded G RV qV ∧ LocallyBounded G RE qE ∧
      ¬ JointCleanCopy G RV RE F

/-- Maximum of the edge count over all edge-admissible hosts. -/
noncomputable def edgeExtremal (q n : ℕ) : ℕ :=
  (edgeAdmissible F q n).sup fun G => G.edgeFinset.card

/-- Maximum of the edge count over all jointly admissible hosts. -/
noncomputable def jointExtremal (qV qE n : ℕ) : ℕ :=
  (jointAdmissible F qV qE n).sup fun G => G.edgeFinset.card

/-- Every edge-admissible host is bounded by the edge robust maximum. -/
theorem edges_le_edgeExtremal (q n : ℕ) (G : SimpleGraph (Fin n))
    (RE : Sym2 (Fin n) → Sym2 (Fin n) → Prop)
    (hsym : Std.Symm RE) (hE : LocallyBounded G RE q)
    (hfree : ¬ CleanCopy F G RE) : G.edgeFinset.card ≤ edgeExtremal F q n := by
  have hmem : G ∈ edgeAdmissible F q n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, RE, hsym, hE, hfree⟩
  exact Finset.le_sup (f := fun H : SimpleGraph (Fin n) => H.edgeFinset.card) hmem

/-- Every jointly admissible host is bounded by the joint robust maximum. -/
theorem edges_le_jointExtremal (qV qE n : ℕ) (G : SimpleGraph (Fin n))
    (RV : Fin n → Fin n → Prop) (RE : Sym2 (Fin n) → Sym2 (Fin n) → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (hV : LocallyVertexBounded G RV qV) (hE : LocallyBounded G RE qE)
    (hfree : ¬ JointCleanCopy G RV RE F) : G.edgeFinset.card ≤ jointExtremal F qV qE n := by
  have hmem : G ∈ jointAdmissible F qV qE n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, RV, RE, hsymV, hsymE, hV, hE, hfree⟩
  exact Finset.le_sup (f := fun H : SimpleGraph (Fin n) => H.edgeFinset.card) hmem

/-- A diameter-two pattern satisfies a uniform joint-to-edge extremal
comparison.  The coefficient on `n` and the local bound are explicit. -/
theorem jointExtremal_le_edgeExtremal_add (hdiam : DiameterTwo F) (qV qE n : ℕ) :
    jointExtremal F qV qE n ≤ edgeExtremal F (qE+2*qV+2) n + qV*n := by
  classical
  change (jointAdmissible F qV qE n).sup (fun G => G.edgeFinset.card) ≤ _
  apply Finset.sup_le
  intro G hG
  obtain ⟨RV, RE, hsymV, hsymE, hV, hE, hfree⟩ := (Finset.mem_filter.mp hG).2
  let H := vertexCleanGraph G RV hsymV
  let S := combined RV RE
  have hsymS : Std.Symm S := combined_symm RV RE hsymV hsymE
  have hlocalS : LocallyBounded G S (qE+2*qV+2) :=
    combined_locally_bounded G RV RE qV qE hV hE
  have hlocalH : LocallyBounded H S (qE+2*qV+2) :=
    locally_bounded_of_le G S H (vertexCleanGraph_le G RV hsymV) _ hlocalS
  have hfreeH : ¬ CleanCopy F H S := by
    intro hcopy
    exact hfree (joint_of_clean_diameterTwo G RV RE F hdiam hsymV hcopy)
  have hH : H.edgeFinset.card ≤ edgeExtremal F (qE+2*qV+2) n :=
    edges_le_edgeExtremal F _ n H S hsymS hlocalH hfreeH
  have hG : G.edgeFinset.card ≤ H.edgeFinset.card + qV*n := by
    simpa only [Fintype.card_fin] using edges_le_vertexClean_add G RV qV hsymV hV
  exact hG.trans (Nat.add_le_add_right hH (qV*n))

/-- The edge-only robust problem is contained in the joint problem, by
using the empty vertex relation.  No diameter assumption is required. -/
theorem edgeExtremal_le_jointExtremal (qV qE n : ℕ) :
    edgeExtremal F qE n ≤ jointExtremal F qV qE n := by
  classical
  change (edgeAdmissible F qE n).sup (fun G => G.edgeFinset.card) ≤ _
  apply Finset.sup_le
  intro G hG
  obtain ⟨RE, hsymE, hE, hfree⟩ := (Finset.mem_filter.mp hG).2
  let RV : Fin n → Fin n → Prop := fun _ _ => False
  have hsymV : Std.Symm RV := ⟨fun _ _ h => h.elim⟩
  have hV : LocallyVertexBounded G RV qV := by
    intro z v
    simp [RV]
  have hjointfree : ¬ JointCleanCopy G RV RE F := by
    rintro ⟨f, _, he⟩
    exact hfree ⟨f, he⟩
  exact edges_le_jointExtremal F qV qE n G RV RE hsymV hsymE hV hE hjointfree

/-- Ordinary extremal avoidance is contained in edge-conflict avoidance:
choose the empty physical-edge relation.  This holds for every pattern. -/
theorem ordinaryExtremal_le_edgeExtremal (q n : ℕ) :
    SimpleGraph.extremalNumber n F ≤ edgeExtremal F q n := by
  classical
  have h := (SimpleGraph.extremalNumber_le_iff (V := Fin n) F (edgeExtremal F q n)).mpr (by
    intro G _ hfree
    let : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
    let RE : Sym2 (Fin n) → Sym2 (Fin n) → Prop := fun _ _ => False
    have hsym : Std.Symm RE := ⟨fun _ _ h => h.elim⟩
    have hlocal : LocallyBounded G RE q := by
      intro e he v
      simp [RE]
    have hcleanfree : ¬ CleanCopy F G RE := by
      rintro ⟨f, _⟩
      exact hfree ⟨f⟩
    convert! edges_le_edgeExtremal F q n G RE hsym hlocal hcleanfree)
  simpa only [Fintype.card_fin] using h

/-- When the pattern has no isolated vertices, zero locally bounded vertex
conflicts do not change the edge-only robust extremal number. -/
theorem jointExtremal_vertex_zero_eq (hnoisolates : ∀ b, ∃ c, F.Adj c b)
    (qE n : ℕ) : jointExtremal F 0 qE n = edgeExtremal F qE n := by
  classical
  apply Nat.le_antisymm _ (edgeExtremal_le_jointExtremal F 0 qE n)
  change (jointAdmissible F 0 qE n).sup (fun G => G.edgeFinset.card) ≤ _
  apply Finset.sup_le
  intro G hG
  obtain ⟨RV, RE, _, hsymE, hV, hE, hfree⟩ := (Finset.mem_filter.mp hG).2
  have hfreeE : ¬ CleanCopy F G RE := by
    intro hc
    exact hfree (joint_of_edge_clean_locally_vertex_zero G RV RE F hnoisolates hV hc)
  exact edges_le_edgeExtremal F qE n G RE hsymE hE hfreeE

/-- Any edge-conflict-robust `O(n^a)` bound for a diameter-two pattern,
with `a ≥ 1`, upgrades to simultaneous vertex/edge robustness.  Only the
single displayed locally bounded edge-conflict parameter is needed. -/
theorem joint_isBigO_of_edge_isBigO (hdiam : DiameterTwo F) (qV qE : ℕ) (a : ℝ)
    (ha : 1 ≤ a)
    (hedge : (fun n : ℕ => (edgeExtremal F (qE+2*qV+2) n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^a)) :
    (fun n : ℕ => (jointExtremal F qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^a) := by
  have hlinear : (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^a) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) ≤ (n : ℝ)^a := Real.rpow_nonneg hn0 _
    have hle : (n : ℝ) ≤ (n : ℝ)^a := by
      by_cases hn : n = 0
      · have hane : a ≠ 0 := by linarith
        simp [hn, Real.zero_rpow hane]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 ha
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn0, abs_of_nonneg hp0] using hle
  have hdom : (fun n : ℕ => (jointExtremal F qV qE n : ℝ)) =O[atTop]
      (fun n : ℕ => (edgeExtremal F (qE+2*qV+2) n : ℝ) + (qV : ℝ)*(n : ℝ)) := by
    apply Asymptotics.isBigO_of_le
    intro n
    have hj : (0 : ℝ) ≤ (jointExtremal F qV qE n : ℝ) := Nat.cast_nonneg _
    have hs : (0 : ℝ) ≤ (edgeExtremal F (qE+2*qV+2) n : ℝ) + (qV : ℝ)*(n : ℝ) := by positivity
    have hle : (jointExtremal F qV qE n : ℝ) ≤
        (edgeExtremal F (qE+2*qV+2) n : ℝ) + (qV : ℝ)*(n : ℝ) := by
      exact_mod_cast jointExtremal_le_edgeExtremal_add F hdiam qV qE n
    simpa only [Real.norm_eq_abs, abs_of_nonneg hj, abs_of_nonneg hs] using hle
  exact hdom.trans (hedge.add (hlinear.const_mul_left (qV : ℝ)))

end E571DiameterTwoConflict
