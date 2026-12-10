import FormalConjecturesUtil

/-! # Stitch paths from a portal route into a simple cycle -/

namespace EG184
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {x y : V}

private lemma no_start_in_tail {a b : V} (p : G.Walk a b) (hp : p.IsPath) : a ∉ p.support.tail :=
  (List.nodup_cons.mp <| p.cons_tail_support ▸ hp.support_nodup).1

private lemma mem_sole_edge {a b : V} (p : G.Walk a b) (h : p.length = 1) :
    s(a,b) ∈ p.edgeSet := by
  apply p.mk_mem_edges_iff_exists.mpr
  exact ⟨0, by omega, by simp [← h]⟩

private theorem closeStitched {P Q : G.Walk x y} (hp : P.IsPath) (hq : Q.IsPath) (hxy : x ≠ y)
    (hs : ∀ z ∈ Q.support, z ∈ P.support → z = x ∨ z = y) (hd : Disjoint P.edgeSet Q.edgeSet) :
    (P.append Q.reverse).IsCycle := by
  have hr : Q.reverse.IsPath := hq.reverse
  apply hp.isCycle_append hr
  · apply List.disjoint_left.mpr
    intro v hP hQ
    have hv₁ := List.tail_subset _ hP
    have hv₂ : v ∈ Q.support := by simpa using List.tail_subset _ hQ
    rcases hs v hv₂ hv₁ with rfl | rfl
    · exact no_start_in_tail _ hp hP
    · exact no_start_in_tail _ hr hQ
  · have pp := (Walk.not_nil_iff_lt_length (p := P)).mp (Walk.not_nil_of_ne hxy)
    have qq := (Walk.not_nil_iff_lt_length (p := Q)).mp (Walk.not_nil_of_ne hxy)
    by_contra! hn
    have h₁ : P.length = 1 := by omega
    have h₂ : Q.length = 1 := by simp only [Walk.length_reverse] at hn; omega
    exact Set.disjoint_left.mp hd (mem_sole_edge P h₁) (mem_sole_edge Q h₂)

/-- Stitch local pieces with intervening portal edges. Only the inputs' supports relative to
`P` matter: repeats between different routing pieces themselves are erased. -/
theorem stitchCycle (P : G.Walk x y) (hp : P.IsPath) (hxy : x ≠ y) {n : ℕ}
    (left right : Fin n → V) (portal : ∀ i, G.Adj (left i) (right i))
    (Y : (j : Fin (n+1)) → G.Walk (Fin.cases x right j) (Fin.lastCases y left j))
    (vertices : ∀ j z, z ∈ (Y j).support → z ∈ P.support → z = x ∨ z = y)
    (local_disj : ∀ j, Disjoint (Y j).edgeSet P.edgeSet)
    (portal_disj : ∀ i, s(left i, right i) ∉ P.edgeSet) :
    ∃ p : G.Walk x x, p.IsCycle ∧ P.edgeSet ⊆ p.edgeSet ∧
      ∀ e ∈ p.edgeSet, e ∈ P.edgeSet ∨ (∃ i, e = s(left i, right i)) ∨ ∃ j, e ∈ (Y j).edgeSet := by
  classical
  let S (e : Sym2 V) := (∃ i, e = s(left i, right i)) ∨ ∃ j, e ∈ (Y j).edgeSet
  let Good {a b : V} (w : G.Walk a b) :=
    (∀ e ∈ w.edgeSet, S e) ∧ ∀ z ∈ w.support, z ∈ P.support → z = x ∨ z = y
  have hvisit (j) : Good (Y j) := ⟨fun e h => .inr ⟨j,h⟩, vertices j⟩
  have hport (i) : Good (portal i).toWalk := by
    constructor
    · intro e he
      have heq : e = s(left i,right i) := by simpa using he
      exact .inl ⟨i, heq⟩
    · intro z hz hP
      have hz' : z = left i ∨ z = right i := by simpa using hz
      rcases hz' with rfl | rfl
      · apply vertices i.castSucc _ _ hP
        simpa only [Fin.lastCases_castSucc] using (Y i.castSucc).end_mem_support
      · apply vertices i.succ _ _ hP
        simpa only [Fin.cases_succ] using (Y i.succ).start_mem_support
  have hcat {a b d : V} {w : G.Walk a b} {z : G.Walk b d} (hw : Good w) (hz : Good z) :
      Good (w.append z) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Walk.edgeSet_append] at he
      exact he.elim (hw.1 e) (hz.1 e)
    · intro v hv
      exact (Walk.mem_support_append_iff _ _ |>.mp hv).elim (hw.2 v) (hz.2 v)
  have build : ∀ j : Fin (n+1), ∃ w : G.Walk x (Fin.lastCases y left j), Good w := by
    apply Fin.induction
    · exact ⟨Y 0, hvisit _⟩
    · intro i ⟨w,hw⟩
      revert w
      rw [Fin.lastCases_castSucc]
      intro w hw
      have hz : ∃ z : G.Walk (right i) (Fin.lastCases y left i.succ), Good z :=
        ⟨Y i.succ, hvisit _⟩
      obtain ⟨z, hz⟩ := hz
      exact ⟨_, hcat (hcat hw (hport i)) hz⟩
  have hxy' : ∃ w : G.Walk x y, Good w := by
    have h := build (Fin.last n)
    rw [Fin.lastCases_last] at h
    exact h
  obtain ⟨w, hW⟩ := hxy'
  let Q := w.toPath.val
  have hse : ∀ e ∈ Q.edgeSet, S e := fun e he => hW.1 _ (w.edges_toPath_subset_edges he)
  have hq := closeStitched hp w.toPath.property hxy (fun v hv => hW.2 v (w.support_toPath_subset_support hv)) (by
    apply Set.disjoint_left.mpr
    intro e ep eq
    rcases hse e eq with ⟨i, rfl⟩ | ⟨j, hj⟩
    · exact portal_disj i ep
    · exact Set.disjoint_left.mp (local_disj j) hj ep)
  refine ⟨_, hq, ?_, ?_⟩
  · rw [Walk.edgeSet_append]; exact Set.subset_union_left
  · intro e he
    rw [Walk.edgeSet_append, Walk.edgeSet_reverse] at he
    exact he.imp_right (hse e)

end EG184
