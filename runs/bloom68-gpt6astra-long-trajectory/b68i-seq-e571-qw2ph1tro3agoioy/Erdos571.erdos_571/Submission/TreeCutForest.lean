import Submission.TreeCutLaw

/-!
# The actual exterior forest and its component count

The recursive incident-edge count is identified with an ordinary simple graph
containing exactly the incident edges. Euler's identity is proved for every
finite forest, including empty forests and singleton components. Consequently
removing `L` vertices incident with `m` edges from a tree leaves `m - L + 1`
components whenever the exterior is nonempty.
-/

noncomputable section
open scoped Classical

namespace Erdos571.TreeCut
open Finset SimpleGraph StationaryTree
universe u
variable {W : Type u}

/-- The spanning subgraph consisting of all edges incident with `D`. -/
abbrev incidentGraph (T : SimpleGraph W) (D : W → Prop) : SimpleGraph W where
  Adj v w := T.Adj v w ∧ (D v ∨ D w)
  symm.symm := by intro v w h; exact ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := by intro v h; exact T.irrefl h.1

/-- The genuine induced exterior forest, with singleton components retained. -/
abbrev exteriorGraph (T : SimpleGraph W) (D : W → Prop) : SimpleGraph (Exterior D) :=
  T.induce {w | ¬D w}

/-- Degree summation, independent of the enumeration of a neighbor set. -/
lemma degree_sum [Fintype W] (T : SimpleGraph W) (v : W) [Fintype (T.neighborSet v)] :
    T.degree v = ∑ w : W, if T.Adj v w then 1 else 0 := by
  simpa only [degree_eq_natCard] using degree_eq_sum T v

/-- The recursive count counts both directions of every incident edge exactly once each. -/
lemma twice_cutEdges {T : SimpleGraph W} {r : W} (g : Growth T r) :
    ∀ [Fintype W] (D : W → Prop),
      (∑ v : W, ∑ w : W, if T.Adj v w ∧ (D v ∨ D w) then 1 else 0) = 2 * cutEdges g D := by
  induction g with
  | @singleton W T r hr =>
    intro _ D
    have hn (v w) : ¬T.Adj v w := by simpa only [hr v, hr w] using (T.loopless.irrefl r)
    simp [cutEdges, hn]
  | @leaf W T v p hl r old ih =>
    intro _ D
    let c : ℕ := if D v ∨ D p then 1 else 0
    have hrow : (∑ w : W, if T.Adj v w ∧ (D v ∨ D w) then 1 else 0) = c := by
      simp only [show ∀ w, T.Adj v w ↔ w = p from hl]
      simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    have hcol (w : Without v) :
        (if T.Adj w.val v ∧ (D w.val ∨ D v) then 1 else 0) = if w = ⟨p, hl.ne.symm⟩ then c else 0 := by
      rw [T.adj_comm, hl]
      by_cases hw : w.val = p
      · have he : w = ⟨p, hl.ne.symm⟩ := Subtype.ext hw
        simp [he, c, or_comm]
      · have he : w ≠ ⟨p, hl.ne.symm⟩ := fun h => hw (congrArg Subtype.val h)
        simp [hw, he]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ v, hrow]
    simp_rw [Fintype.sum_eq_add_sum_subtype_ne (fun w : W =>
      if T.Adj _ w ∧ (D _ ∨ D w) then (1 : ℕ) else 0) v]
    simp_rw [hcol]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hi : (∑ x : Without v, ∑ y : Without v,
        if T.Adj x.val y.val ∧ (D x.val ∨ D y.val) then 1 else 0) =
          2 * cutEdges old (fun w => D w.val) := by
      simpa only [prune_adj] using ih (fun w => D w.val)
    rw [hi, cutEdges]
    dsimp only [c]
    omega

/-- `m` is the number of actual (unoriented) edges incident with the moving set. -/
theorem cutEdges_eq_incident [Fintype W] {T : SimpleGraph W} {r : W}
    (g : Growth T r) (D : W → Prop) : cutEdges g D = (incidentGraph T D).edgeFinset.card := by
  have hsum := (incidentGraph T D).sum_degrees_eq_twice_card_edges
  have he : (∑ v : W, (incidentGraph T D).degree v) = 2 * cutEdges g D := by
    simp_rw [degree_sum]
    convert twice_cutEdges g D using 1
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : T.Adj v w ∧ (D v ∨ D w) <;> simp [incidentGraph, h]
  omega

lemma component_degree [Fintype W] (H : SimpleGraph W) (c : H.ConnectedComponent) (v : c) :
    c.toSimpleGraph.degree v = H.degree v.val := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact {
    toFun := fun w => ⟨w.val.val, w.property⟩
    invFun := fun w => ⟨⟨w.val, c.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma sum_components [Fintype W] (H : SimpleGraph W) (f : W → ℕ) :
    (∑ c : H.ConnectedComponent, ∑ v : c, f v.val) = ∑ v : W, f v := by
  exact Fintype.sum_fiberwise H.connectedComponentMk f

/-- Euler's identity for a finite forest; no component is required to have an edge. -/
theorem forest_euler [Fintype W] (H : SimpleGraph W) (hH : H.IsAcyclic) :
    H.edgeFinset.card + Fintype.card H.ConnectedComponent = Fintype.card W := by
  have ht (c : H.ConnectedComponent) : c.toSimpleGraph.IsTree :=
    ⟨c.connected_toSimpleGraph, hH.induce c.supp⟩
  have hc := sum_components H (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hc
  have he : (∑ c : H.ConnectedComponent, c.toSimpleGraph.edgeFinset.card) +
      Fintype.card H.ConnectedComponent = Fintype.card W := by
    have heq := Finset.sum_congr (s₁ := (Finset.univ : Finset H.ConnectedComponent)) rfl
      (fun c _ => (ht c).card_edgeFinset)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one, hc] using heq
  have hs := sum_components H (fun v => H.degree v)
  simp_rw [← component_degree H] at hs
  simp_rw [SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  rw [← Finset.mul_sum] at hs
  omega

lemma sum_exterior [Fintype W] (D : W → Prop) [Fintype (Exterior D)] (f : W → ℕ) :
    (∑ v : Exterior D, f v.val) = ∑ v : W, if ¬D v then f v else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

/-- Incident and wholly exterior edges partition the edge set. -/
theorem edge_partition [Fintype W] (T : SimpleGraph W) (D : W → Prop) :
    (incidentGraph T D).edgeFinset.card + (exteriorGraph T D).edgeFinset.card = T.edgeFinset.card := by
  have hi := (incidentGraph T D).sum_degrees_eq_twice_card_edges
  have he := (exteriorGraph T D).sum_degrees_eq_twice_card_edges
  have ht := T.sum_degrees_eq_twice_card_edges
  have hs : (∑ v : W, (incidentGraph T D).degree v) +
      (∑ v : Exterior D, (exteriorGraph T D).degree v) = ∑ v : W, T.degree v := by
    simp_rw [degree_sum]
    simp only [incidentGraph, exteriorGraph, SimpleGraph.induce_adj]
    have hinner (v : Exterior D) :
        (∑ w : Exterior D, if T.Adj v.val w.val then 1 else 0) =
          ∑ w : W, if ¬D w then (if T.Adj v.val w then 1 else 0) else 0 :=
      sum_exterior D (fun w => if T.Adj v.val w then 1 else 0)
    simp_rw [hinner]
    rw [sum_exterior D (fun v => ∑ w : W,
      if ¬D w then (if T.Adj v w then 1 else 0) else 0)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : D v
    · simp [hv]
    · simp only [hv, not_false_eq_true, if_true, false_or]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : D w <;> by_cases ha : T.Adj v w <;> simp [hw, ha]
  omega

/-- Exact component identity, valid even for an empty exterior. -/
theorem exterior_components_add [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (D : W → Prop) :
    Fintype.card (exteriorGraph T D).ConnectedComponent + Fintype.card (Moving D) =
      (incidentGraph T D).edgeFinset.card + 1 := by
  have hf := forest_euler (exteriorGraph T D) (hT.isAcyclic.induce _)
  have hp := edge_partition T D
  have ht := hT.card_edgeFinset
  have hc : Fintype.card (Moving D) + Fintype.card (Exterior D) = Fintype.card W := by
    simpa using Fintype.sum_subtype_add_sum_subtype D (fun _ => (1 : ℕ))
  simp only [edgeCard_eq_natCard, ← Nat.card_eq_fintype_card, Moving, Exterior] at *
  omega

/-- Removing `L` moving vertices incident with `m` edges leaves `m-L+1`
components when at least one exterior vertex remains. -/
theorem exterior_components [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (D : W → Prop) (hr : ∃ r, ¬D r) :
    Fintype.card (exteriorGraph T D).ConnectedComponent =
      (incidentGraph T D).edgeFinset.card - Fintype.card (Moving D) + 1 := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨g⟩ := exists_growth hT r
  have hm := moving_le_cutEdges g D hr
  rw [cutEdges_eq_incident] at hm
  have hc := exterior_components_add hT D
  omega

/-- The generic tree-cut bound, stated using only an ordinary tree, the moving
set, and the actual incident-edge count. No growth order is an input. -/
theorem stationary_cut_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : ∀ v, 0 < G.degree v)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v, d ≤ (G.degree v : ℝ))
    [Fintype W] {T : SimpleGraph W} (hT : T.IsTree)
    (D : W → Prop) (hr : ∃ r, ¬D r) (E : (W → V) → Prop) (B : ℕ)
    (hB : ∀ ψ : Exterior D → V,
      (Finset.univ.filter (fun φ : W → V => E φ ∧ (fun w => φ w.val) = ψ)).card ≤ B) :
    prob G T E ≤ B * (Fintype.card V : ℝ) ^
      ((incidentGraph T D).edgeFinset.card - Fintype.card (Moving D)) /
        d ^ (incidentGraph T D).edgeFinset.card := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨g⟩ := exists_growth hT r
  simpa only [cutEdges_eq_incident] using prob_le_cut G hG hd hmin g D hr E B hB

end Erdos571.TreeCut
