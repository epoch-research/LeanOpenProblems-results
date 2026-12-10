import Submission.AnchoredGraph

/-!
# Balancedness of anchored subdivisions

For a set of selected nonroots, an incident replacement path with `x` selected
private vertices has at least `x + 1` incident segments. If private vertices
are selected, map each to its preceding segment and add the segment following
the rightmost selected vertex. Otherwise a selected old endpoint supplies a
segment. This avoids any decomposition into contiguous components.

Writing `a = card U`, `b = F.edgeCount`, `a' = a + (k - 1) * b` and
`b' = a + k * b`, the local bound implies `b' * x + a ≤ a' * p` on
paths incident to the selected old vertices, and `b' * x ≤ a' * p` on
all other paths. Summing and including the anchor edges proves the deficit
inequality over the natural numbers, and hence balancedness. No positivity
assumption on `a` or `b` is needed for balancedness.
-/

namespace Erdos571Proof

namespace RootedGraph

variable {R U : Type*} [Fintype R] [Fintype U]
    (F : RootedGraph R U) (c : F.Bicoloring)

open scoped Classical in
/-- Count incident base edges using their unique Boolean orientations. -/
theorem incidentCount_eq_sum_oriented (T : Finset U) :
    F.incidentCount T = ∑ e : F.OrientedEdge c,
      if (F.orientedEdgeEquiv c e).val ∈ F.incidentEdges T then 1 else 0 := by
  classical
  let E := Finset.univ.filter (fun e : F.OrientedEdge c =>
    (F.orientedEdgeEquiv c e).val ∈ F.incidentEdges T)
  have hcount : E.card = F.incidentCount T := by
    apply Finset.card_bij (fun e _ => (F.orientedEdgeEquiv c e).val)
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro e he f hf h
      exact (F.orientedEdgeEquiv c).injective (Subtype.ext h)
    · intro e he
      obtain ⟨f, hf⟩ := (F.orientedEdgeEquiv c).surjective
        ⟨e, ((F.mem_incidentEdges T e).mp he).1⟩
      refine ⟨f, ?_, congrArg Subtype.val hf⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hf]
      exact he
  rw [← hcount]
  exact Finset.card_filter _ _

end RootedGraph

namespace AnchoredGraph
namespace P

/-- The preceding segments of selected private vertices, together with the
segment following the rightmost one, are distinct. -/
private theorem card_add_one_le_segments {k : ℕ}
    (I : Finset (Fin (k - 1))) (E : Finset (Fin k))
    (hl : ∀ i ∈ I, (⟨i.val, by omega⟩ : Fin k) ∈ E)
    (hr : ∀ i ∈ I, (⟨i.val + 1, by omega⟩ : Fin k) ∈ E)
    (hI : I.Nonempty) : I.card + 1 ≤ E.card := by
  let f : Fin (k - 1) → Fin k := fun i => ⟨i.val, by omega⟩
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun t : Fin k => t.val) h)
  let m := I.max' hI
  let j : Fin k := ⟨m.val + 1, by have := m.isLt; omega⟩
  have hj : j ∈ E := hr m (I.max'_mem hI)
  have hjnot : j ∉ I.image f := by
    rintro hj'
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj'
    have hle : i.val ≤ m.val := I.le_max' i hi
    have heq : i.val = m.val + 1 := congrArg Fin.val hij
    omega
  calc
    I.card + 1 = (insert j (I.image f)).card := by
      rw [Finset.card_insert_of_notMem hjnot, Finset.card_image_of_injective I hf]
    _ ≤ E.card := Finset.card_le_card (Finset.insert_subset hj (by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      exact hl i hi))

variable {R U : Type*} (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ)

/-- A path has at most `k - 1` selected private vertices. -/
theorem innerSelected_card_le (S : Finset (PNonroot F c k)) (e : F.OrientedEdge c) :
    (innerSelected F c k S e).card ≤ k - 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- A nonempty selection of private path vertices meets strictly more segments
than its number of vertices. This also covers paths whose endpoints are unselected. -/
theorem innerSelected_card_add_one_le_pathIncidence
    (S : Finset (PNonroot F c k)) (e : F.OrientedEdge c)
    (hX : (innerSelected F c k S e).Nonempty) :
    (innerSelected F c k S e).card + 1 ≤ pathIncidence F c k S e := by
  classical
  unfold pathIncidence
  apply card_add_one_le_segments (innerSelected F c k S e) _ _ _ hX
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
    change Selected F c k S (pathVertex F c k e ⟨i.val + 1, by omega⟩)
    rw [pathVertex_inner, selected_inner]
    exact (mem_innerSelected F c k S e i).mp hi
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
    change Selected F c k S (pathVertex F c k e ⟨i.val + 1, by omega⟩)
    rw [pathVertex_inner, selected_inner]
    exact (mem_innerSelected F c k S e i).mp hi

variable [Fintype R] [Fintype U]

omit [Fintype R] in
/-- Selection of an old vertex is exactly membership in `oldSelected`; old roots
are never selected. -/
@[simp] theorem selected_oldVertex (S : Finset (PNonroot F c k)) (v : R ⊕ U) :
    Selected F c k S (oldVertex F c k v) ↔
      ∃ u ∈ oldSelected F c k S, Sum.inr u = v := by
  cases v <;> simp [oldVertex, Selected]

/-- An oriented base edge meets the selected old nonroots exactly when at least
one endpoint of its replacement path is selected. -/
theorem mem_base_incidentEdges_iff (S : Finset (PNonroot F c k))
    (e : F.OrientedEdge c) :
    (F.orientedEdgeEquiv c e).val ∈ F.incidentEdges (oldSelected F c k S) ↔
      Selected F c k S (oldVertex F c k e.val.1) ∨
        Selected F c k S (oldVertex F c k e.val.2) := by
  rw [RootedGraph.mem_incidentEdges,
    and_iff_right (F.orientedEdgeEquiv c e).property]
  simp only [RootedGraph.orientedEdgeEquiv_apply, RootedGraph.unorientEdge,
    Sym2.mem_iff, and_or_left, exists_or, selected_oldVertex]

/-- A selected old endpoint meets at least one segment when `k ≥ 1`. -/
theorem pathIncidence_pos_of_old_incident (hk : 1 ≤ k)
    (S : Finset (PNonroot F c k)) (e : F.OrientedEdge c)
    (he : (F.orientedEdgeEquiv c e).val ∈ F.incidentEdges (oldSelected F c k S)) :
    0 < pathIncidence F c k S e := by
  classical
  rw [pathIncidence, Finset.card_pos]
  rcases (mem_base_incidentEdges_iff F c k S e).mp he with hl | hr
  · refine ⟨⟨0, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩⟩
    simpa only [show (⟨0, hk⟩ : Fin k).castSucc = 0 from rfl, pathVertex_zero] using hl
  · let j : Fin k := ⟨k - 1, by omega⟩
    have hj : j.succ = Fin.last k := Fin.ext (by dsimp [j]; omega)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩⟩
    simpa only [hj, pathVertex_last F c k hk] using hr

/-- If either a private vertex or an old endpoint is selected, a replacement
path meets at least one more segment than its selected private vertices. -/
theorem innerSelected_card_add_one_le_pathIncidence_of_incident (hk : 1 ≤ k)
    (S : Finset (PNonroot F c k)) (e : F.OrientedEdge c)
    (h : (F.orientedEdgeEquiv c e).val ∈ F.incidentEdges (oldSelected F c k S) ∨
      (innerSelected F c k S e).Nonempty) :
    (innerSelected F c k S e).card + 1 ≤ pathIncidence F c k S e := by
  by_cases hX : (innerSelected F c k S e).Nonempty
  · exact innerSelected_card_add_one_le_pathIncidence F c k S e hX
  · have hzero := Finset.not_nonempty_iff_eq_empty.mp hX
    rw [hzero, Finset.card_empty, zero_add]
    exact pathIncidence_pos_of_old_incident F c k hk S e (h.resolve_right hX)

open scoped Classical in
/-- The contribution of one replacement path to the weighted incidence bound.
The weights `a` and `b` can be arbitrary natural numbers, including zero. -/
theorem path_weighted_incidence_le (hk : 1 ≤ k)
    (S : Finset (PNonroot F c k)) (e : F.OrientedEdge c) (a b : ℕ) :
    (a + k * b) * (innerSelected F c k S e).card +
        a * (if (F.orientedEdgeEquiv c e).val ∈
          F.incidentEdges (oldSelected F c k S) then 1 else 0) ≤
      (a + (k - 1) * b) * pathIncidence F c k S e := by
  classical
  have hcoeff : a + k * b = (a + (k - 1) * b) + b := by
    calc
      a + k * b = a + ((k - 1) + 1) * b := by rw [Nat.sub_add_cancel hk]
      _ = _ := by ring
  by_cases h : (F.orientedEdgeEquiv c e).val ∈
      F.incidentEdges (oldSelected F c k S) ∨ (innerSelected F c k S e).Nonempty
  · have hp := innerSelected_card_add_one_le_pathIncidence_of_incident F c k hk S e h
    have hx := innerSelected_card_le F c k S e
    have hbound : (a + k * b) * (innerSelected F c k S e).card + a ≤
        (a + (k - 1) * b) * pathIncidence F c k S e := by
      calc
        _ ≤ (a + (k - 1) * b) * ((innerSelected F c k S e).card + 1) := by
          rw [hcoeff]
          nlinarith [Nat.mul_le_mul_left b hx]
        _ ≤ _ := Nat.mul_le_mul_left _ hp
    split_ifs <;> simp only [mul_one, mul_zero, add_zero] <;> omega
  · have he : (F.orientedEdgeEquiv c e).val ∉
        F.incidentEdges (oldSelected F c k S) := fun he => h (Or.inl he)
    have hX : innerSelected F c k S e = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun hX => h (Or.inr hX))
    simp only [if_neg he, hX, Finset.card_empty, mul_zero, add_zero, Nat.zero_le]

/-- At positive length the new edge count exceeds the new nonroot count by
exactly the old edge count. -/
theorem edgeCount_eq_card_nonroots_add (hk : 1 ≤ k) :
    (P F c k).edgeCount = Fintype.card (PNonroot F c k) + F.edgeCount := by
  rw [edgeCount, card_nonroots]
  calc
    Fintype.card U + k * F.edgeCount =
        Fintype.card U + ((k - 1) + 1) * F.edgeCount := by rw [Nat.sub_add_cancel hk]
    _ = _ := by ring

/-- The incidence deficit comparison without subtraction or integer casts.
The right-hand correction is the deficit of the selected old nonroots in `F`.
This holds whether or not `F` is balanced, and includes the empty selection. -/
theorem incidentCount_deficit_le (hk : 1 ≤ k) (S : Finset (PNonroot F c k)) :
    (P F c k).edgeCount * S.card +
        Fintype.card U * F.incidentCount (oldSelected F c k S) ≤
      Fintype.card (PNonroot F c k) * (P F c k).incidentCount S +
        F.edgeCount * (oldSelected F c k S).card := by
  classical
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun (e : F.OrientedEdge c) _ =>
      path_weighted_incidence_le F c k hk S e (Fintype.card U) F.edgeCount)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← F.incidentCount_eq_sum_oriented c (oldSelected F c k S)] at hsum
  have hcoeff : Fintype.card U + k * F.edgeCount =
      (Fintype.card U + (k - 1) * F.edgeCount) + F.edgeCount := by
    simpa only [edgeCount, card_nonroots] using edgeCount_eq_card_nonroots_add F c k hk
  rw [edgeCount, card_nonroots, card_selected, incidentCount_eq]
  rw [hcoeff] at hsum ⊢
  nlinarith only [hsum]

/-- Equivalently, the integer incidence deficit can only increase under the
anchored construction, relative to the selected old nonroots. -/
theorem incidentCount_deficit_int (hk : 1 ≤ k) (S : Finset (PNonroot F c k)) :
    (Fintype.card U : ℤ) * F.incidentCount (oldSelected F c k S) -
        (F.edgeCount : ℤ) * (oldSelected F c k S).card ≤
      (Fintype.card (PNonroot F c k) : ℤ) * (P F c k).incidentCount S -
        ((P F c k).edgeCount : ℤ) * S.card := by
  have h : ((P F c k).edgeCount : ℤ) * S.card +
        (Fintype.card U : ℤ) * F.incidentCount (oldSelected F c k S) ≤
      (Fintype.card (PNonroot F c k) : ℤ) * (P F c k).incidentCount S +
        (F.edgeCount : ℤ) * (oldSelected F c k S).card := by
    exact_mod_cast incidentCount_deficit_le F c k hk S
  linarith only [h]

/-- Anchored subdivision preserves balancedness at every positive length.
Neither connectedness nor positive vertex/edge counts are required. -/
theorem balanced (hk : 1 ≤ k) (hF : F.Balanced) : (P F c k).Balanced := by
  intro S
  have h := incidentCount_deficit_le F c k hk S
  have hbase := hF (oldSelected F c k S)
  omega

/-- Positive nonroot counts are preserved, even at length zero. -/
theorem card_nonroots_pos (ha : 0 < Fintype.card U) :
    0 < Fintype.card (PNonroot F c k) := by
  rw [card_nonroots]
  omega

/-- An old nonroot already supplies an anchor edge, so positive nonroot counts
imply positive edge counts at every length. -/
theorem edgeCount_pos (ha : 0 < Fintype.card U) : 0 < (P F c k).edgeCount := by
  rw [edgeCount]
  omega

/-- Positive edge counts are also preserved directly at positive length. -/
theorem edgeCount_pos_of_edgeCount_pos (hk : 1 ≤ k) (hb : 0 < F.edgeCount) :
    0 < (P F c k).edgeCount := by
  rw [edgeCount]
  have h := Nat.mul_pos hk hb
  omega

/-- With a positive old edge count, the new density is strictly greater than
one (in the division-free form). -/
theorem card_nonroots_lt_edgeCount (hk : 1 ≤ k) (hb : 0 < F.edgeCount) :
    Fintype.card (PNonroot F c k) < (P F c k).edgeCount := by
  rw [edgeCount_eq_card_nonroots_add F c k hk]
  omega

/-- Balancedness and both positive counts, packaged for iterated constructions.
Positivity of the old edge count is not needed. -/
theorem balanced_and_positive (hk : 1 ≤ k) (hF : F.Balanced)
    (ha : 0 < Fintype.card U) :
    (P F c k).Balanced ∧ 0 < Fintype.card (PNonroot F c k) ∧
      0 < (P F c k).edgeCount :=
  ⟨balanced F c k hk hF, card_nonroots_pos F c k ha, edgeCount_pos F c k ha⟩

end P
end AnchoredGraph

/-- Dot-notation form of anchored balancedness preservation. -/
theorem RootedGraph.Balanced.anchored {R U : Type*} [Fintype R] [Fintype U]
    {F : RootedGraph R U} (hF : F.Balanced) (c : F.Bicoloring) {k : ℕ} (hk : 1 ≤ k) :
    (F.anchored c k).Balanced :=
  AnchoredGraph.P.balanced F c k hk hF

end Erdos571Proof
