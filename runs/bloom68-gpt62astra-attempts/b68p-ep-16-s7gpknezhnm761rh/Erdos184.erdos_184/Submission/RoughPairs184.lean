import Submission.Ribbon184

/-! Alternating an undirected path between an anchor side and a center side.
The sides may also coincide: this is used for paths internal to the active set. -/
namespace EG184.RoughBuild
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u}

def Cross (L R : Finset V) (x y : V) : Prop :=
  (x ∈ L ∧ y ∈ R) ∨ (y ∈ L ∧ x ∈ R)

theorem Cross.nextRight {L R : Finset V} (hs : L = R ∨ Disjoint L R) {x y : V}
    (h : Cross L R x y) (hx : x ∈ L) : y ∈ R := by
  rcases h with h | h
  · exact h.2
  rcases hs with rfl | hd
  · exact h.1
  · exact False.elim (Finset.disjoint_left.mp hd hx h.2)

private theorem stepRL {L R : Finset V} (hs : L = R ∨ Disjoint L R) {x y : V}
    (h : Cross L R x y) (hx : x ∈ R) : y ∈ L := by
  rcases h with h | h
  · rcases hs with rfl | hd
    · exact h.2
    · exact False.elim (Finset.disjoint_left.mp hd h.1 hx)
  · exact h.1

private theorem edge_cons (x y : V) (l : List V) :
    edgeListSet (x :: y :: l) = insert s(x,y) (edgeListSet (y :: l)) := by
  simp [edgeListSet, lineEdges]

private abbrev spread (run : List (V × V)) := run.flatMap fun a => [a.1,a.2]

/-- Starting at an anchor, take pairs greedily; only the last edge can
remain. The sublist witness transfers simplicity without assumptions on colors. -/
private theorem pair_tail {L R : Finset V} {E : Finset (Sym2 V)}
    (hs : L = R ∨ Disjoint L R) (hcross : ∀ x y, s(x,y) ∈ E → Cross L R x y)
    (x : V) (tail : List V) (hx : x ∈ L) (he : edgeListSet (x :: tail) ⊆ E) :
    ∃ (run : List (V × V)) (D : Finset (Sym2 V)), (spread run).Sublist tail ∧
      (∀ a ∈ run, a.1 ∈ R ∧ a.2 ∈ L) ∧
      edgeListSet (x :: tail) = edgeListSet (x :: spread run) ∪ D ∧ D.card ≤ 1 := by
  classical
  induction tail using List.twoStepInduction generalizing x with
  | nil => exact ⟨[],∅,by simp,by simp,by simp,by simp⟩
  | singleton y => exact ⟨[],{s(x,y)},by simp,by simp,by simp [spread,edgeListSet,lineEdges],by simp⟩
  | cons_cons y z tail ih _ =>
    rw [edge_cons, edge_cons, Finset.insert_subset_iff, Finset.insert_subset_iff] at he
    have hy := Cross.nextRight hs (hcross x y he.1) hx
    have hz := stepRL hs (hcross y z he.2.1) hy
    obtain ⟨run,D,hsub,hm,hed,hcard⟩ := ih z hz he.2.2
    refine ⟨(y,z)::run,D,?_,?_,?_,hcard⟩
    · exact (hsub.cons_cons z).cons_cons y
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨hy,hz⟩
      · exact hm a ha
    · change edgeListSet (x::y::z::tail) = edgeListSet (x::y::z::spread run) ∪ D
      simp only [edge_cons, hed, Finset.insert_union]

/-- If the first vertex is on the wrong side, omit its edge before pairing.
This gives at most one extra edge at each end of a bipartite path. -/
theorem pair_path {L R : Finset V} {E : Finset (Sym2 V)} (flag : Option Bool)
    (hs : L = R ∨ Disjoint L R) (hcross : ∀ x y, s(x,y) ∈ E → Cross L R x y)
    (p : List V) (hlen : 2 ≤ p.length) (he : edgeListSet p ⊆ E) :
    ∃ (q : Ribbon V) (D : Finset (Sym2 V)), q.flag = flag ∧ q.word.Sublist p ∧ q.start ∈ L ∧
      (∀ a ∈ q.run, a.1 ∈ R ∧ a.2 ∈ L) ∧ edgeListSet p = q.edges ∪ D ∧ D.card ≤ 2 := by
  classical
  match p with
  | [] => simp at hlen
  | [x] => simp at hlen
  | x :: y :: tail =>
    by_cases hx : x ∈ L
    · obtain ⟨run,D,hsub,hm,hed,hcard⟩ := pair_tail hs hcross x (y::tail) hx he
      exact ⟨⟨flag,x,run⟩,D,rfl,hsub.cons_cons x,hx,hm,hed,hcard.trans (by decide)⟩
    · rw [edge_cons, Finset.insert_subset_iff] at he
      have hy : y ∈ L := ((hcross x y he.1).resolve_left fun h => hx h.1).1
      obtain ⟨run,D,hsub,hm,hed,hcard⟩ := pair_tail hs hcross y tail hy he.2
      refine ⟨⟨flag,y,run⟩,insert s(x,y) D,rfl,(hsub.cons_cons y).cons x,hy,hm,?_,?_⟩
      · rw [edge_cons, hed, Finset.union_insert]; rfl
      · exact (Finset.card_insert_le ..).trans (by omega)

end EG184.RoughBuild
