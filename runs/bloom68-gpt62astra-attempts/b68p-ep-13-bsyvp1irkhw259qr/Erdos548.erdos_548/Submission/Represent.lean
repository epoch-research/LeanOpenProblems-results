import Submission.Basic

/-! Representation of a finite rooted tree by a shape. -/

namespace ES548

open SimpleGraph

/-- Cutting the root edge `r-t` gives complementary induced trees. The only
edge from the first vertex set to the second is the oriented edge `(r,t)`. -/
private theorem splitRootEdge {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {r t : W} (hrt : T.Adj r t) :
    ∃ L : Set W, r ∈ L ∧ t ∉ L ∧ (T.induce L).IsTree ∧ (T.induce Lᶜ).IsTree ∧
      ∀ ⦃x y : W⦄, x ∈ L → y ∉ L → T.Adj x y → x = r ∧ y = t := by
  classical
  let H := T.deleteEdges {s(r, t)}
  let C := H.connectedComponentMk r
  let D := H.connectedComponentMk t
  have hr : r ∈ C.supp := rfl
  have ht : t ∈ D.supp := rfl
  have hn : ¬H.Reachable r t :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hrt)
  have hCD : C ≠ D := fun h ↦ hn (ConnectedComponent.exact h)
  have cover (x : W) : x ∈ C.supp ∨ x ∈ D.supp := by
    have h := (reachable_iff_reflTransGen (G := T) r x).mp (hT.connected r x)
    induction h with
    | refl => exact Or.inl hr
    | @tail i j _ hij ih =>
      by_cases he : s(i, j) = s(r, t)
      · rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inr (h.symm ▸ ht)
        · exact Or.inl (h.symm ▸ hr)
      · have ha : H.Adj i j := deleteEdges_adj.mpr ⟨hij, he⟩
        exact ih.imp (fun hi ↦ C.mem_supp_of_adj_mem_supp hi ha)
          (fun hi ↦ D.mem_supp_of_adj_mem_supp hi ha)
  have hcompl : C.suppᶜ = D.supp := by
    ext x
    exact ⟨fun hx ↦ (cover x).resolve_left hx,
      fun hx hx' ↦ hCD (ConnectedComponent.eq_of_common_vertex hx' hx)⟩
  have tree (c : H.ConnectedComponent) : (T.induce c.supp).IsTree := by
    refine ⟨c.connected_toSimpleGraph.mono ?_, hT.isAcyclic.induce _⟩
    intro i j h
    exact (deleteEdges_adj.mp (show H.Adj i.val j.val from h)).1
  refine ⟨C.supp, hr, fun h ↦ hCD (ConnectedComponent.eq_of_common_vertex h ht), tree C,
    hcompl.symm ▸ tree D, ?_⟩
  intro x y hx hy hxy
  have he : s(x, y) = s(r, t) := by
    by_contra h
    exact hy (C.mem_supp_of_adj_mem_supp hx (deleteEdges_adj.mpr ⟨hxy, h⟩))
  rcases Sym2.eq_iff.mp he with h | ⟨_, h⟩
  · exact h
  · exact (hy (h.symm ▸ hr)).elim

/-- The rooted copy promised by a successful fit. -/
private def Realizes {W V : Type*} (T : SimpleGraph W) (r : W) (G : SimpleGraph V)
    (s : Shape) : Prop :=
  ∀ (u : V) (X : Finset V), u ∉ X → fits G s u X →
    ∃ f : Copy T G, f r = u ∧ ∀ i : W, i ≠ r → f i ∈ X

/-- Glue the copies on the two sides. The left nonroot images lie in `I`,
the entire right image lies in `J`, and the left root is outside both. -/
private theorem realizesJoin {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {L : Set W} (r : L) (t : ↥Lᶜ)
    (cross : ∀ ⦃x y : W⦄, x ∈ L → y ∉ L → T.Adj x y → x = r.val ∧ y = t.val)
    {a b : Shape} (ha : Realizes (T.induce L) r G a) (hb : Realizes (T.induce Lᶜ) t G b) :
    Realizes T r.val G (.join a b) := by
  classical
  rintro u X hu ⟨I, hI, J, hJ, hIJ, hIa, w, hw, huw, hJb⟩
  obtain ⟨f, hfr, hfI⟩ := ha u I (fun hi ↦ hu (hI hi)) hIa
  obtain ⟨g, hgt, hgJ⟩ := hb w ((J.erase w).erase u) (by simp) hJb
  have gmem (y : ↥Lᶜ) : g y ∈ J := by
    rcases eq_or_ne y t with h | h
    · simpa only [h, hgt] using hw
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hgJ y h))
  have hfg (x : L) (y : ↥Lᶜ) : f x ≠ g y := by
    intro h
    have hj : f x ∈ J := h.symm ▸ gmem y
    by_cases hx : x = r
    · exact hu (hJ (by simpa only [hx, hfr] using hj))
    · exact Finset.disjoint_left.mp hIJ (hfI x hx) hj
  let F : W → V := Sum.elim f g ∘ (Equiv.Set.sumCompl L).symm
  have inj : Function.Injective F :=
    (f.injective.sumElim g.injective hfg).comp (Equiv.Set.sumCompl L).symm.injective
  have hleft {i : W} (hi : i ∈ L) : F i = f ⟨i, hi⟩ := by
    simp [F, Equiv.Set.sumCompl_symm_apply_of_mem hi]
  have hright {i : W} (hi : i ∉ L) : F i = g ⟨i, hi⟩ := by
    simp [F, Equiv.Set.sumCompl_symm_apply_of_notMem hi]
  have hr : F r = u := (hleft r.property).trans hfr
  have ht : F t = w := (hright t.property).trans hgt
  have bridge {i j : W} (hi : i ∈ L) (hj : j ∉ L) (hij : T.Adj i j) : G.Adj (F i) (F j) := by
    obtain ⟨ei, ej⟩ := cross hi hj hij
    simpa only [ei, ej, hr, ht] using huw
  refine ⟨⟨⟨F, ?_⟩, inj⟩, hr, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ L <;> by_cases hj : j ∈ L
    · rw [hleft hi, hleft hj]
      exact f.toHom.map_adj hij
    · exact bridge hi hj hij
    · exact (bridge hj hi hij.symm).symm
    · rw [hright hi, hright hj]
      exact g.toHom.map_adj hij
  · intro i hir
    change F i ∈ X
    by_cases hi : i ∈ L
    · rw [hleft hi]
      exact hI (hfI _ (fun h ↦ hir (congrArg Subtype.val h)))
    · rw [hright hi]
      exact hJ (gmem _)

/-- Every finite rooted tree is represented by a shape with one edge per
nonroot vertex. A fit realizes a copy with the prescribed root and support. -/
theorem represent {W V : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) (r : W)
    (G : SimpleGraph V) : ∃ s : Shape, s.edges + 1 = Fintype.card W ∧
      ∀ (u : V) (X : Finset V), u ∉ X → fits G s u X →
        ∃ f : SimpleGraph.Copy T G, f r = u ∧ ∀ i : W, i ≠ r → f i ∈ X := by
  classical
  change ∃ s : Shape, s.edges + 1 = Fintype.card W ∧ Realizes T r G s
  generalize hn : Fintype.card W = n
  induction n using Nat.strong_induction_on generalizing W with
  | h n ih =>
    by_cases hs : ∀ i : W, i = r
    · have eqv (i j : W) := (hs i).trans (hs j).symm
      refine ⟨.tip, ?_, ?_⟩
      · simpa [Shape.edges, Fintype.card_eq_one_of_forall_eq hs] using hn
      · intro u X _ _
        exact ⟨⟨⟨fun _ ↦ u, fun {i j} hij ↦ (hij.ne (eqv i j)).elim⟩, fun {i j} _ ↦ eqv i j⟩,
          rfl, fun i hi ↦ (hi (hs i)).elim⟩
    · obtain ⟨z, hzr⟩ := Classical.not_forall.mp hs
      obtain ⟨t, hrt⟩ := (hT.connected r z).nonempty_neighborSet_left (Ne.symm hzr)
      obtain ⟨L, hr, ht, hTL, hTR, cross⟩ := splitRootEdge hT hrt
      have hL : Fintype.card L < n := lt_of_lt_of_eq (Fintype.card_subtype_lt ht) hn
      have hR : Fintype.card ↥Lᶜ < n := lt_of_lt_of_eq
        (Fintype.card_subtype_lt (x := r) (p := (· ∈ Lᶜ)) (fun h ↦ h hr)) hn
      obtain ⟨a, hsizeA, ha⟩ := ih _ hL (T.induce L) hTL ⟨r, hr⟩ rfl
      obtain ⟨b, hsizeB, hb⟩ := ih _ hR (T.induce Lᶜ) hTR ⟨t, ht⟩ rfl
      refine ⟨.join a b, ?_, realizesJoin (L := L) ⟨r, hr⟩ ⟨t, ht⟩ cross ha hb⟩
      have hsum : Fintype.card L + Fintype.card ↥Lᶜ = Fintype.card W := by
        simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.Set.sumCompl L)
      simp only [Shape.edges]
      omega

end ES548
