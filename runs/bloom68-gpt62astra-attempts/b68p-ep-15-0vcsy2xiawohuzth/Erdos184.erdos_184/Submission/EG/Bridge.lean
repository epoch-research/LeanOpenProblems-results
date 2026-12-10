import Submission.EG.Base

/-! # From simple transition orbits to an edge decomposition

Use `π.cycleOf e` to label each edge. A piece contains exactly the edges with its
label, and its vertices are their sources. Thus it has no extra isolated vertices.
-/

namespace Research184
open SimpleGraph Equiv
open scoped Classical

namespace Bridge

variable {V : Type*} {G : SimpleGraph V} {o : Orientation G} {π : Perm G.edgeSet}

private theorem step_eq (hp : Compat o.src o.dst π) (e : G.edgeSet) :
    s(o.src e, o.src (π e)) = e.val := by rw [hp e, o.edge_eq]

private theorem moved (hp : Compat o.src o.dst π) (e : G.edgeSet) : π e ≠ e := by
  have h : G.Adj (o.src e) (o.src (π e)) := G.mem_edgeSet.mp (step_eq hp e ▸ e.property)
  exact fun he => h.ne (congrArg o.src he.symm)

/-- The incoming and outgoing edges cannot have the same other endpoint:
otherwise they would be the very same *unordered* edge. -/
private theorem otherEnds_ne (hp : Compat o.src o.dst π) (e : G.edgeSet) :
    o.src (π e) ≠ o.src (π.symm e) := by
  intro h
  have he : e = π.symm e := Subtype.ext <| calc
    e.val = s(o.src e, o.src (π e)) := (step_eq hp e).symm
    _ = s(o.src (π.symm e), o.src (π (π.symm e))) := by rw [h, π.apply_symm_apply, Sym2.eq_swap]
    _ = (π.symm e).val := step_eq hp _
  exact moved hp _ ((π.apply_symm_apply e).trans he)

variable [Fintype V]

private theorem same_of_label (hp : Compat o.src o.dst π) {e f : G.edgeSet}
    (h : π.cycleOf e = π.cycleOf f) : π.SameCycle e f :=
  (Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Perm.mem_support.mpr (moved hp e))
    (Perm.mem_support.mpr (moved hp f))).mpr h

private def piece (o : Orientation G) (π : Perm G.edgeSet) (hp : Compat o.src o.dst π)
    (c : Perm G.edgeSet) : G.Subgraph where
  verts := o.src '' {e | π.cycleOf e = c}
  Adj u v := ∃ e : G.edgeSet, π.cycleOf e = c ∧ e.val = s(u,v)
  adj_sub := by
    rintro u v ⟨e, _, he⟩
    exact G.mem_edgeSet.mp (he ▸ e.property)
  edge_vert := by
    rintro u v ⟨e, hc, he⟩
    rcases Sym2.eq_iff.mp ((step_eq hp e).trans he) with h | h
    · exact ⟨e, hc, h.1⟩
    · exact ⟨π e, (π.cycleOf_self_apply e).trans hc, h.2⟩
  symm := ⟨fun _ _ ⟨e, hc, he⟩ => ⟨e, hc, he.trans Sym2.eq_swap⟩⟩

private theorem mem_piece (hp : Compat o.src o.dst π) (c : Perm G.edgeSet) (e : G.edgeSet) :
    e.val ∈ (piece o π hp c).edgeSet ↔ π.cycleOf e = c := by
  have h (x : Sym2 V) : x ∈ (piece o π hp c).edgeSet ↔
      ∃ f : G.edgeSet, π.cycleOf f = c ∧ f.val = x := by
    induction x using Sym2.ind with | h u v => rfl
  rw [h]
  exact ⟨fun ⟨f, hf, he⟩ => (Subtype.ext he : f = e) ▸ hf, fun he => ⟨e, he, rfl⟩⟩

private theorem piece_connected (hp : Compat o.src o.dst π) {c : Perm G.edgeSet}
    (hc : c ∈ π.cycleFactorsFinset) : (piece o π hp c).coe.Connected := by
  obtain ⟨e, he⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  have h₀ := (Perm.cycle_is_cycleOf he hc).symm
  have label (n : ℕ) : π.cycleOf ((π ^ n) e) = c := (π.cycleOf_self_apply_pow n e).trans h₀
  let v (n : ℕ) : (piece o π hp c).verts := ⟨_, (π ^ n) e, label n, rfl⟩
  have reach (n : ℕ) : (piece o π hp c).coe.Reachable (v 0) (v n) := by
    induction n with
    | zero => exact Reachable.rfl
    | succ n ih =>
      apply ih.trans (Adj.reachable ?_)
      refine ⟨(π ^ n) e, label n, ?_⟩
      simpa only [v, pow_succ', Perm.mul_apply] using (step_eq hp ((π ^ n) e)).symm
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨v 0, fun w => ?_⟩
  obtain ⟨f, hf, hfw⟩ := w.property
  obtain ⟨n, hn⟩ := (same_of_label hp (h₀.trans hf.symm)).exists_nat_pow_eq
  have eq : v n = w := Subtype.ext ((congrArg o.src hn).trans hfw)
  exact eq ▸ reach n

private theorem piece_neighbors (hp : Compat o.src o.dst π) (hs : SimpleOrbits o.src π)
    {c : Perm G.edgeSet} (e : G.edgeSet) (he : π.cycleOf e = c) :
    (piece o π hp c).neighborSet (o.src e) = {o.src (π e), o.src (π.symm e)} := by
  ext w
  change (∃ f : G.edgeSet, π.cycleOf f = c ∧ f.val = s(o.src e, w)) ↔
    w = o.src (π e) ∨ w = o.src (π.symm e)
  constructor
  · rintro ⟨f, hf, hval⟩
    have hfe := same_of_label hp (hf.trans he.symm)
    rcases Sym2.eq_iff.mp ((step_eq hp f).trans hval) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have eq := hs f e hfe hx
      exact Or.inl (eq ▸ hy.symm)
    · have eq := hs (π f) e hfe.apply_left hy
      exact Or.inr (hx.symm.trans (congrArg o.src (π.eq_symm_apply.mpr eq)))
  · rintro (rfl | rfl)
    · exact ⟨e, he, (step_eq hp e).symm⟩
    · refine ⟨π.symm e, ?_, ?_⟩
      · exact (by simpa only [π.apply_symm_apply] using
            (π.cycleOf_self_apply (π.symm e)).symm : π.cycleOf (π.symm e) = π.cycleOf e).trans he
      · simpa only [π.apply_symm_apply] using (step_eq hp (π.symm e)).symm.trans Sym2.eq_swap

private theorem piece_regular (hp : Compat o.src o.dst π) (hs : SimpleOrbits o.src π)
    (c : Perm G.edgeSet) : (piece o π hp c).coe.IsRegularOfDegree 2 := by
  intro w
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  obtain ⟨e, he, h⟩ := w.property
  rw [← h, piece_neighbors hp hs e he, Set.ncard_pair (otherEnds_ne hp e)]

end Bridge

open Bridge in
/-- The simple transition orbits of a compatible permutation partition the edges
into connected two-regular subgraphs, using at most one piece per cycle factor. -/
theorem partition_of_simpleOrbits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (o : Orientation G) (π : Perm G.edgeSet) (hπ : Compat o.src o.dst π)
    (hs : SimpleOrbits o.src π) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ parts π := by
  let P := piece o π hπ
  refine ⟨π.cycleFactorsFinset.image P, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨piece_connected hπ hc, piece_regular hπ hs c⟩
  · intro H hH K hK hne
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hK
    apply Set.disjoint_left.mpr
    intro x hx hy
    let e : G.edgeSet := ⟨x, (P c).edgeSet_subset hx⟩
    have hc := (mem_piece hπ c e).mp hx
    have hd := (mem_piece hπ d e).mp hy
    exact hne (congrArg P (hc.symm.trans hd))
  · ext x
    rw [Set.mem_iUnion₂]
    refine ⟨fun ⟨H, _, hx⟩ => H.edgeSet_subset hx, fun hx => ?_⟩
    let e : G.edgeSet := ⟨x, hx⟩
    have hc := Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr (moved hπ e))
    exact ⟨P (π.cycleOf e), Finset.mem_image_of_mem P hc, (mem_piece hπ _ e).mpr rfl⟩
  · apply Finset.card_image_le.trans_eq
    unfold parts
    congr 2
    exact Subsingleton.elim _ _

end Research184
