import Submission.Common

/-! Cutting a tree at an edge and gluing rooted copies on the two sides. -/
namespace ES548

open SimpleGraph

/-- Deleting a tree edge splits the vertex set into two induced trees, with only
that edge crossing between them. -/
theorem treeCut {W : Type*} (T : SimpleGraph W) (hT : T.IsTree) {u v : W} (h : T.Adj u v) :
    ∃ S : Set W, u ∈ S ∧ v ∈ Sᶜ ∧ (T.induce S).IsTree ∧ (T.induce Sᶜ).IsTree ∧
      ∀ x ∈ S, ∀ y ∈ Sᶜ, T.Adj x y → x = u ∧ y = v := by
  classical
  let D := T.deleteEdges {s(u, v)}
  have sep : D.connectedComponentMk u ≠ D.connectedComponentMk v :=
    fun he => isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic h)
      (ConnectedComponent.exact he)
  -- A step in the original graph stays in its component unless it is the deleted edge.
  have step {x y : W} (hxy : T.Adj x y) :
      D.connectedComponentMk x = D.connectedComponentMk y ∨
        (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    by_cases he : s(x, y) = s(u, v)
    · exact Or.inr (Sym2.eq_iff.mp he)
    · have hd : D.Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
      exact Or.inl (ConnectedComponent.sound hd.reachable)
  have covers (x : W) : D.connectedComponentMk x = D.connectedComponentMk u ∨
      D.connectedComponentMk x = D.connectedComponentMk v := by
    have path := (reachable_iff_reflTransGen u x).mp (hT.connected u x)
    induction path with
    | refl => exact Or.inl rfl
    | tail _ hxy ih =>
      rcases step hxy with hs | ⟨-, hy⟩ | ⟨-, hy⟩
      · rwa [← hs]
      · exact Or.inr (congrArg D.connectedComponentMk hy)
      · exact Or.inl (congrArg D.connectedComponentMk hy)
  let S := (D.connectedComponentMk u).supp
  have compl : Sᶜ = (D.connectedComponentMk v).supp := by
    ext x
    change (D.connectedComponentMk x ≠ D.connectedComponentMk u) ↔
      D.connectedComponentMk x = D.connectedComponentMk v
    exact ⟨(covers x).resolve_left, fun hv hu => sep (hu.symm.trans hv)⟩
  have side (c : D.ConnectedComponent) : (T.induce c.supp).IsTree :=
    ⟨c.connected_toSimpleGraph.mono (comap_monotone _ (deleteEdges_le _)), hT.isAcyclic.induce _⟩
  refine ⟨S, rfl, sep.symm, side _, by rw [compl]; exact side _, ?_⟩
  intro x hx y hy hxy
  rcases step hxy with hs | h | ⟨-, hyu⟩
  · exact (hy (hs.symm.trans hx)).elim
  · exact h
  · exact (hy (congrArg D.connectedComponentMk hyu)).elim

/-- The two branches use disjoint lists of labels, even after adjoining their roots. -/
private lemma state_disjoint {V : Type*} [Fintype V] {a b : V} (hne : a ≠ b)
    {p s o : List V} (hst : (p ++ s, o) ∈ states a b) : (a :: p).Disjoint (b :: s) := by
  classical
  have perm : ((p ++ s) ++ o).Perm (rest a b) := ES548IntervalReflection.mem_wordStates.mp hst
  have nd : ((p ++ s) ++ o).Nodup := perm.nodup_iff.mpr (Finset.nodup_toList _)
  have ha : a ∉ (p ++ s) ++ o := perm.mem_iff.not.mpr (by simp [rest])
  have hb : b ∉ (p ++ s) ++ o := perm.mem_iff.not.mpr (by simp [rest])
  simp only [List.mem_append, not_or] at ha hb
  rw [List.disjoint_cons_left, List.disjoint_cons_right, List.mem_cons, not_or]
  exact ⟨⟨hne, ha.1.2⟩, hb.1.1, nd.of_append_left.disjoint⟩

/-- Glue complementary rooted copies along the prescribed host edge. -/
theorem glue {V W : Type*} [Fintype V] (G : SimpleGraph V) (T : SimpleGraph W) {u v : W}
    {S : Set W} (hu : u ∈ S) (hv : v ∈ Sᶜ)
    (cross : ∀ x ∈ S, ∀ y ∈ Sᶜ, T.Adj x y → x = u ∧ y = v)
    {a b : V} (hab : G.Adj a b) {p s o : List V} (hst : (p ++ s, o) ∈ states a b)
    (hl : RootOK G (T.induce S) ⟨u, hu⟩ a p) (hr : RootOK G (T.induce Sᶜ) ⟨v, hv⟩ b s) :
    EdgeOK G T u v a b (p ++ s) := by
  classical
  obtain ⟨L, hLu, hL⟩ := hl
  obtain ⟨R, hRv, hR⟩ := hr
  have distinct (x : S) (y : (Sᶜ : Set W)) : L x ≠ R y :=
    List.disjoint_iff_ne.mp (state_disjoint hab.ne hst) _ (List.mem_cons.mpr (hL x)) _
      (List.mem_cons.mpr (hR y))
  let f : W → V := Sum.elim L R ∘ (Equiv.Set.sumCompl S).symm
  have finj : Function.Injective f :=
    (L.injective.sumElim R.injective distinct).comp (Equiv.Set.sumCompl S).symm.injective
  have fL {x : W} (hx : x ∈ S) : f x = L ⟨x, hx⟩ := by
    simp [f, Equiv.Set.sumCompl_symm_apply_of_mem hx]
  have fR {x : W} (hx : x ∈ Sᶜ) : f x = R ⟨x, hx⟩ := by
    simp [f, Equiv.Set.sumCompl_symm_apply_of_notMem hx]
  have fu := (fL hu).trans hLu
  have fv := (fR hv).trans hRv
  have between {x y : W} (hx : x ∈ S) (hy : y ∈ Sᶜ) (hxy : T.Adj x y) : G.Adj (f x) (f y) := by
    obtain ⟨rfl, rfl⟩ := cross x hx y hy hxy
    rwa [fu, fv]
  refine ⟨⟨⟨f, ?_⟩, finj⟩, fu, fv, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [fL hx, fL hy]; exact L.toHom.map_adj hxy
    · exact between hx hy hxy
    · exact (between hy hx hxy.symm).symm
    · rw [fR hx, fR hy]; exact R.toHom.map_adj hxy
  · intro x
    change f x = a ∨ f x = b ∨ f x ∈ p ++ s
    by_cases hx : x ∈ S
    · rw [fL hx]
      exact (hL ⟨x, hx⟩).imp_right fun hi => Or.inr (List.mem_append_left _ hi)
    · rw [fR hx]
      exact Or.inr <| (hR ⟨x, hx⟩).imp_right (List.mem_append_right _)

end ES548
