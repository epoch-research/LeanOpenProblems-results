import Submission.EG.DenseDefs

/-! Edge-disjoint pairs through the vertices of `Z`. We maximize the number of
pairs, not the number of covered vertices: different pairs are allowed to meet.
A vertex incidence can then be charged to a *distinct edge* at that vertex. -/
namespace EG.Wedge

/-- The endpoints of a wedge are distinct members of `X`; its centre is in `Z`. -/
def Shape (X Z : Finset ℕ) (p : List ℕ) : Prop :=
  ∃ a ∈ X, ∃ z ∈ Z, ∃ b ∈ X, a ≠ b ∧ p = [a,z,b]

structure Packing (A : Edges ℕ) (X Z : Finset ℕ) (P : Finset (List ℕ)) : Prop where
  shape : ∀ p ∈ P, Shape X Z p
  edges : ∀ p ∈ P, pathEdges p ⊆ A
  dj : (P : Set (List ℕ)).PairwiseDisjoint pathEdges

private lemma two_edges (a z b : ℕ) : pathEdges [a,z,b] = {s(a,z), s(z,b)} := by
  simp [pathEdges]

variable {A : Edges ℕ} {X Z : Finset ℕ} {P : Finset (List ℕ)}

/-- If two neighbours of `z` survived, their two unused edges could be
inserted as another wedge. Thus the unused edges have at most one such
neighbour at every `z`. -/
theorem exists_packing (A : Edges ℕ) (X Z : Finset ℕ) :
    ∃ P M, Packing A X Z P ∧ P.biUnion pathEdges ∪ M = A ∧
      Disjoint (P.biUnion pathEdges) M ∧ ∀ z ∈ Z, (adjIn M z X).card ≤ 1 := by
  classical
  let C := X.biUnion fun a => Z.biUnion fun z => X.image fun b => [a,z,b]
  let F := C.powerset.filter (Packing A X Z)
  have hem : ∅ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    ⟨by simp, by simp, by simp⟩⟩
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅,hem⟩
  obtain ⟨hPC,h⟩ := Finset.mem_filter.mp hP
  let E := P.biUnion pathEdges
  let M := A \ E
  have hEM : Disjoint E M := Finset.disjoint_sdiff
  refine ⟨P,M,h,Finset.union_sdiff_of_subset (Finset.biUnion_subset.mpr h.edges),hEM,?_⟩
  intro z hz
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨haX,hea⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbX,heb⟩ := Finset.mem_filter.mp hb
  by_contra hab
  let p := [a,z,b]
  have hae : s(a,z) ∈ M := by rw [Sym2.eq_swap]; exact hea
  have hpM : pathEdges p ⊆ M := by
    rw [show p = [a,z,b] from rfl, two_edges]
    exact Finset.insert_subset hae (Finset.singleton_subset_iff.mpr heb)
  have he : s(a,z) ∈ pathEdges p := by simp [p,two_edges]
  have hdis (q) (hq : q ∈ P) : Disjoint (pathEdges p) (pathEdges q) :=
    hEM.symm.mono hpM (Finset.subset_biUnion_of_mem _ hq)
  have hnot : p ∉ P := fun hp => Finset.disjoint_left.mp (hdis p hp) he he
  have hin : Packing A X Z (insert p P) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨a,haX,z,hz,b,hbX,hab,rfl⟩
      · exact h.shape q hq
    · intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hpM.trans Finset.sdiff_subset
      · exact h.edges q hq
    · rw [Finset.coe_insert]; exact h.dj.insert (fun q hq _ => hdis q hq)
  have hpC : p ∈ C := Finset.mem_biUnion.mpr ⟨a,haX,Finset.mem_biUnion.mpr
    ⟨z,hz,Finset.mem_image_of_mem _ hbX⟩⟩
  have hi := hmax _ (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset hpC (Finset.mem_powerset.mp hPC)), hin⟩)
  exact (Finset.card_lt_card (Finset.ssubset_insert hnot)).not_ge hi

private theorem Packing.eq_of_common (h : Packing A X Z P) {p q : List ℕ} {e : Sym2 ℕ}
    (hp : p ∈ P) (hq : q ∈ P) (hep : e ∈ pathEdges p) (heq : e ∈ pathEdges q) : p = q := by
  by_contra hn; exact Finset.disjoint_left.mp (h.dj hp hq hn) hep heq

/-- Charge each path to one of its edges. -/
theorem Packing.card_le (h : Packing A X Z P) : P.card ≤ A.card := by
  apply Finset.card_le_card_of_forall_subsingleton (fun p e => e ∈ pathEdges p)
  · intro p hp
    obtain ⟨a,_,z,_,b,_,_,rfl⟩ := h.shape p hp
    have he : s(a,z) ∈ pathEdges [a,z,b] := by simp [two_edges]
    exact ⟨_,h.edges _ hp he,he⟩
  · intro e _ p hp q hq; exact h.eq_of_common hp.1 hq.1 hp.2 hq.2

/-- If every path in `T` uses an edge from `x` into `S`, no two paths can
charge the same neighbour. This works for centre as well as endpoint hits. -/
private theorem Packing.charge (h : Packing A X Z P) {T : Finset (List ℕ)}
    (hT : T ⊆ P) (x : ℕ) (S : Finset ℕ)
    (hits : ∀ p ∈ T, ∃ y ∈ S, s(x,y) ∈ pathEdges p) : T.card ≤ (adjIn A x S).card := by
  apply Finset.card_le_card_of_forall_subsingleton (fun p y => s(x,y) ∈ pathEdges p)
  · intro p hp; obtain ⟨y,hy,he⟩ := hits p hp
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,h.edges p (hT hp) he⟩,he⟩
  · intro y _ p hp q hq; exact h.eq_of_common (hT hp.1) (hT hq.1) hp.2 hq.2

theorem Packing.visits_le (h : Packing A X Z P) (x : ℕ) :
    (P.filter fun p => x ∈ p).card ≤ (adjIn A x (X ∪ Z)).card := by
  apply h.charge (Finset.filter_subset _ _) x (X ∪ Z)
  intro p hp; obtain ⟨hp,hxp⟩ := Finset.mem_filter.mp hp
  obtain ⟨a,ha,z,hz,b,_,_,rfl⟩ := h.shape p hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hxp
  rcases hxp with rfl | rfl | rfl
  · exact ⟨z,Finset.mem_union_right _ hz,by simp [two_edges]⟩
  · exact ⟨a,Finset.mem_union_left _ ha,by rw [Sym2.eq_swap]; simp [two_edges]⟩
  · exact ⟨z,Finset.mem_union_right _ hz,by rw [Sym2.eq_swap]; simp [two_edges]⟩

theorem Packing.ends_le (h : Packing A X Z P) (x : ℕ) :
    (P.filter fun p => first p = x ∨ last p = x).card ≤ (adjIn A x Z).card := by
  apply h.charge (Finset.filter_subset _ _) x Z
  intro p hp; obtain ⟨hp,hxp⟩ := Finset.mem_filter.mp hp
  obtain ⟨a,_,z,hz,b,_,_,rfl⟩ := h.shape p hp
  change a = x ∨ b = x at hxp
  rcases hxp with rfl | rfl
  · exact ⟨z,hz,by simp [two_edges]⟩
  · exact ⟨z,hz,by rw [Sym2.eq_swap]; simp [two_edges]⟩

end EG.Wedge
