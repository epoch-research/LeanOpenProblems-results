import Submission.D713RouteGrid

/-! Weak edges: the loss factor is independent of the order and no label on the
sampled edge is silently excluded from its guard. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Route
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V Z : Type*} {G : SimpleGraph V} {l : Labels V Z}

def Rim (G : SimpleGraph V) (l : Labels V Z) (L : ℕ) : Prop :=
  ∃ x y, G.Adj x y ∧ ∃ p : G.Walk x y, p.length = L ∧ Valid l p ∧ Disjoint (marks l p) (l s(x,y))

def edgeNames (l : Labels V Z) (e : Sym2 V) := e.toFinset.disjSum (l e)

theorem walk_names_sub {u : Finset (V ⊕ Z)} (allow : ∀ x y, G.Adj x y → edgeNames l s(x,y) ⊆ u)
    {x y} (p : G.Walk x y) (hx : Sum.inl x ∈ u) : names l p ⊆ u := by
  induction p with
  | nil => intro a ha; cases a <;> simp_all [names,marks]
  | @cons x y z h p ih =>
    have e := allow x y h
    have h' := ih (e (show Sum.inl y ∈ edgeNames l s(x,y) by simp [edgeNames]))
    intro a ha; cases a with
    | inl v => simp only [names,inl_mem_disjSum,List.mem_toFinset,Walk.support_cons,List.mem_cons] at ha; rcases ha with rfl|h; exact hx; exact h' (by simpa [names] using h)
    | inr a => simp [names,marks] at ha; rcases ha with h|h
               · exact e (by simpa [edgeNames] using h)
               · exact h' (by simpa [names,marks] using h)

/-- `W` is any family of guarded weak edges; the guard is chosen *per edge*.
`ex` can be any upper bound for the rainbow rim-free subgraphs of this host. -/
theorem weak_bound [Fintype V] (W : Finset (Sym2 V)) (sub : W ⊆ G.edgeFinset)
    (guard : Sym2 V → Finset (V ⊕ Z)) {q K L ex : ℕ}
    (cost : ∀ e ∈ W, (l e).card ≤ q ∧ (guard e).card ≤ K)
    (off : ∀ x y, s(x,y) ∈ W → Sum.inl x ∉ guard s(x,y))
    (weak : ∀ x y, s(x,y) ∈ W → ∀ p : G.Walk x y, p.length = L → Valid l p → ¬Disjoint (names l p) (guard s(x,y)))
    (force : ∀ J : SimpleGraph V, J ≤ G → ex < J.edgeFinset.card → Rim J l L) :
    W.card ≤ 2^(2+q+K)*ex := by
  classical
  let yes : Sym2 V → Finset (V ⊕ Z) := edgeNames l
  let no (e : Sym2 V) := guard e \ yes e
  have cost' (e) (he : e ∈ W) : (yes e ∪ no e).card ≤ 2+q+K := by
    apply le_trans (card_union_le (yes e) (no e)); rw [show (yes e).card = e.toFinset.card + (l e).card by simp [yes,edgeNames]]
    have := (cost e he); have ec := G.card_toFinset_mem_edgeFinset ⟨e,sub he⟩
    change e.toFinset.card = 2 at ec
    have hn : (no e).card ≤ (guard e).card  := card_le_card sdiff_subset; omega
  obtain ⟨u,hu⟩ := half_set W yes no (fun _ _ ↦ disjoint_sdiff_self_right) cost'
  let keep := W.filter (fun e ↦ yes e ⊆ u ∧ Disjoint (no e) u)
  obtain ⟨J,hJ⟩ : ∃ J : SimpleGraph V, J = fromEdgeSet (keep : Set (Sym2 V)) := ⟨_,rfl⟩
  have adj {x y} (h : J.Adj x y) : s(x,y) ∈ W ∧ yes s(x,y) ⊆ u ∧ Disjoint (no s(x,y)) u := by rw [hJ] at h; exact mem_filter.mp h.1
  have le : J ≤ G := fun x y h ↦ G.mem_edgeFinset.mp (sub (adj h).1)
  have size : keep.card ≤ J.edgeFinset.card := card_le_card (by
    intro e he; induction e using Sym2.ind with | _ x y =>
      apply J.mem_edgeFinset.mpr; rw [hJ]; exact (fromEdgeSet_adj _).mpr ⟨he,(show G.Adj x y from G.mem_edgeFinset.mp (sub (mem_filter.mp he).1)).ne⟩)
  refine hu.trans (Nat.mul_le_mul_left _ (size.trans (le_of_not_gt ?_)))
  intro h; obtain ⟨x,y,xy,p,hl,hv,hm⟩ := force J le h; obtain ⟨hw,hi,ho⟩ := adj xy
  have hx : Sum.inl x ∈ u := hi (by simp [yes,edgeNames]); have use := walk_names_sub (l := l) (fun _ _ h ↦ (adj h).2.1) p hx
  let w := p.mapLe le
  have same : names l w = names l p := by simp [w,names,marks]
  have nd := weak x y hw w (by simpa [w,Walk.length_mapLe] using hl) (by simpa [w,Valid,Walk.isPath_def,Walk.support_mapLe_eq_support,Walk.edges_mapLe_eq_edges] using hv)
  rw [same] at nd; obtain ⟨a,hp,hg⟩ := not_disjoint_iff.mp nd
  by_cases hy : a ∈ yes s(x,y)
  · cases a with
    | inl v => simp [yes,edgeNames] at hy; rcases hy with rfl|rfl
               · exact off _ _ hw hg
               · rw [Sym2.eq_swap] at hg hw; exact off _ _ hw hg
    | inr v => exact Finset.disjoint_left.mp hm (by simpa [names] using hp) (by simpa [yes,edgeNames] using hy)
  · exact Finset.disjoint_left.mp ho (mem_sdiff.mpr ⟨hg,hy⟩) (use hp)
end
end D713.Route
