import Submission.AnchoredGraph.Properties

/-!
# Local incidence formulas for the rooted anchored subdivision

These formulas separate the contribution of the anchors from the contribution
of each replacement path. They are purely combinatorial, with no balancedness
or positivity hypotheses, and are intended for the subsequent balancedness proof.
-/

namespace Erdos571Proof
namespace AnchoredGraph
namespace P

open SimpleGraph

variable {R U : Type*} (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ)

/-- Whether a vertex is one of the selected nonroots. Roots are never selected. -/
def Selected (S : Finset (PNonroot F c k)) (v : PVertex F c k) : Prop :=
  ∃ u ∈ S, Sum.inr u = v

@[simp] theorem not_selected_root (S : Finset (PNonroot F c k)) (r : PRoot F c) :
    ¬ Selected F c k S (Sum.inl r) := by simp [Selected]

@[simp] theorem selected_old (S : Finset (PNonroot F c k)) (u : U) :
    Selected F c k S (old F c k u) ↔ Sum.inl u ∈ S := by simp [Selected]

@[simp] theorem selected_inner (S : Finset (PNonroot F c k)) (e : F.OrientedEdge c)
    (i : Fin (k - 1)) :
    Selected F c k S (inner F c k e i) ↔ Sum.inr (e, i) ∈ S := by simp [Selected]

variable [Fintype R] [Fintype U]

/-- The anchor edge at `u` is incident to `S` exactly when `u` is selected. -/
@[simp] theorem mem_incidentEdges_anchor (S : Finset (PNonroot F c k)) (u : U) :
    (edgeEquiv F c k (.inl u)).val ∈ (P F c k).incidentEdges S ↔ Sum.inl u ∈ S := by
  rw [RootedGraph.mem_incidentEdges, and_iff_right (edgeEquiv F c k (.inl u)).property]
  simp [edgeEquiv_inl_val]

/-- A path edge is incident to `S` exactly when at least one consecutive endpoint
is selected; an edge with both endpoints selected is still counted only once. -/
@[simp] theorem mem_incidentEdges_path (S : Finset (PNonroot F c k))
    (e : F.OrientedEdge c) (j : Fin k) :
    (edgeEquiv F c k (.inr (e, j))).val ∈ (P F c k).incidentEdges S ↔
      Selected F c k S (pathVertex F c k e j.castSucc) ∨
      Selected F c k S (pathVertex F c k e j.succ) := by
  rw [RootedGraph.mem_incidentEdges,
    and_iff_right (edgeEquiv F c k (.inr (e, j))).property, edgeEquiv_inr_val]
  simp only [Sym2.mem_iff, Selected, and_or_left, exists_or]

/-- Selected old nonroots. -/
noncomputable def oldSelected (S : Finset (PNonroot F c k)) : Finset U := by
  classical
  exact Finset.univ.filter (fun u => Sum.inl u ∈ S)

/-- Selected private vertices on one replacing path. -/
noncomputable def innerSelected (S : Finset (PNonroot F c k))
    (e : F.OrientedEdge c) : Finset (Fin (k - 1)) := by
  classical
  exact Finset.univ.filter (fun i => Sum.inr (e, i) ∈ S)

/-- Number of incident segments on the replacing path of one base edge. -/
noncomputable def pathIncidence (S : Finset (PNonroot F c k)) (e : F.OrientedEdge c) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j : Fin k =>
    Selected F c k S (pathVertex F c k e j.castSucc) ∨
    Selected F c k S (pathVertex F c k e j.succ))).card

omit [Fintype R] in
@[simp] theorem mem_oldSelected (S : Finset (PNonroot F c k)) (u : U) :
    u ∈ oldSelected F c k S ↔ Sum.inl u ∈ S := by
  classical
  simp [oldSelected]

omit [Fintype R] [Fintype U] in
@[simp] theorem mem_innerSelected (S : Finset (PNonroot F c k))
    (e : F.OrientedEdge c) (i : Fin (k - 1)) :
    i ∈ innerSelected F c k S e ↔ Sum.inr (e, i) ∈ S := by
  classical
  simp [innerSelected]

/-- Partition the selected vertices into old ones and the private vertices on
each base edge. -/
theorem card_selected (S : Finset (PNonroot F c k)) :
    S.card = (oldSelected F c k S).card + ∑ e : F.OrientedEdge c, (innerSelected F c k S e).card := by
  classical
  have h : Finset.univ.filter (fun v : PNonroot F c k => v ∈ S) = S := by ext v; simp
  calc
    S.card = ∑ v : PNonroot F c k, if v ∈ S then 1 else 0 := by
      simpa only [h] using (Finset.card_filter (fun v : PNonroot F c k => v ∈ S) Finset.univ)
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [oldSelected, innerSelected, Finset.card_filter]

/-- Exact incidence decomposition into the anchor contribution and the sum of
local path contributions. No edge is counted twice. -/
theorem incidentCount_eq (S : Finset (PNonroot F c k)) :
    (P F c k).incidentCount S =
      (oldSelected F c k S).card + ∑ e : F.OrientedEdge c, pathIncidence F c k S e := by
  classical
  let L : Finset (U ⊕ (F.OrientedEdge c × Fin k)) :=
    Finset.univ.filter (fun l => (edgeEquiv F c k l).val ∈ (P F c k).incidentEdges S)
  have hcount : L.card = (P F c k).incidentCount S := by
    apply Finset.card_bij (fun l _ => (edgeEquiv F c k l).val)
    · intro l hl
      exact (Finset.mem_filter.mp hl).2
    · intro l hl l' hl' he
      exact (edgeEquiv F c k).injective (Subtype.ext he)
    · intro e he
      have he' := ((P F c k).mem_incidentEdges S e).mp he
      obtain ⟨l, hl⟩ := (edgeEquiv F c k).surjective ⟨e, he'.1⟩
      refine ⟨l, ?_, congrArg Subtype.val hl⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, hl]
      exact he
  rw [← hcount]
  simp only [L, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [mem_incidentEdges_anchor, mem_incidentEdges_path]
  simp only [oldSelected, pathIncidence, Finset.card_filter]

omit [Fintype R] [Fintype U] in
/-- At most all `k` segments on any one base edge are incident. -/
theorem pathIncidence_le (S : Finset (PNonroot F c k)) (e : F.OrientedEdge c) :
    pathIncidence F c k S e ≤ k := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

end P
end AnchoredGraph
end Erdos571Proof
