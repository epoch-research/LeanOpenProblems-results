import Submission.ReadyWord184

/-! Remove excursions at full end anchors until both ends are free. There
is at most one unpaid boundary incidence on each side, which is taken singly.
The remaining uncovered edges are asserted only to *touch* the full set. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u}

def Hit (X : Finset V) (e : Sym2 V) := ∃ x ∈ X, x ∈ e

private noncomputable def fee (X : Finset V) (x : V) : ℕ := if x ∈ X then 1 else 0

private theorem clip_one (X : Finset V) (p : Ribbon V) :
    ∃ (qs : List (Ribbon V)) (K : Finset (Sym2 V)),
      (qs = [] ∨ ∃ q, qs = [q] ∧ Slice q p ∧ q.run ≠ [] ∧ q.start ∉ X ∧ q.stop ∉ X) ∧
      (∀ e ∈ p.edges, e ∈ K ∪ ink qs ∨ Hit X e) ∧ K ⊆ p.edges ∧ K.card ≤ fee X p.start + fee X p.stop := by
  classical
  induction n : p.run.length using Nat.strong_induction_on generalizing p with
  | h n ih =>
    obtain ⟨f,x,r⟩ := p
    rcases List.eq_nil_or_concat' r with rfl | ⟨b,⟨l,z⟩,rfl⟩
    · exact ⟨[],∅,Or.inl rfl,by simp,by simp,by simp⟩
    have hr : b ++ [(l,z)] ≠ [] := by simp
    by_cases hx : x ∈ X
    · generalize hrun : b ++ [(l,z)] = r at *
      cases r with
      | nil => exact (hr rfl).elim
      | cons v r =>
        obtain ⟨m,y⟩ := v
        let q : Ribbon V := ⟨f,y,r⟩
        have hs : Slice q ⟨f,x,(m,y)::r⟩ := cut_right (Ribbon.mk f x [(m,y)]) r
        obtain ⟨qs,K,hq,hcov,hsub,hnum⟩ := ih _ (by simp [q] at *; omega) q rfl
        let E : Finset (Sym2 V) := if y ∈ X then K else insert s(m,y) K
        refine ⟨qs,E,?_,?_,?_,?_⟩
        · rcases hq with h | ⟨v,h,h₁,h₂,h₃,h₄⟩
          · exact Or.inl h
          · exact Or.inr ⟨v,h,h₁.trans hs,h₂,h₃,h₄⟩
        · intro e he; rw [edges_cons] at he
          rcases Finset.mem_insert.mp he with rfl | he
          · exact Or.inr ⟨x,hx,Sym2.mem_mk_left ..⟩
          rcases Finset.mem_insert.mp he with rfl | he
          · by_cases hy : y ∈ X
            · exact Or.inr ⟨y,hy,Sym2.mem_mk_right ..⟩
            · exact Or.inl (Finset.mem_union_left _ (by simp [E,hy]))
          have hh : K ⊆ E := by dsimp [E]; split <;> simp
          exact (hcov e he).imp (fun h => Finset.union_subset_union_left hh h) id
        · rw [edges_cons]; intro e he; by_cases hy : y ∈ X <;> simp only [E,hy,if_true,if_false] at he
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hsub he))
          · exact Finset.mem_insert_of_mem ((Finset.insert_subset_insert _ hsub) he)
        · rw [stop_cons]; change E.card ≤ fee X x + fee X q.stop
          by_cases hy : y ∈ X
          · simpa only [E,fee,hy,hx,if_true,q] using hnum
          · have := Finset.card_insert_le s(m,y) K
            simp only [E,fee,hy,hx,if_false,if_true,q] at *; omega
    · by_cases hz : z ∈ X
      · let q : Ribbon V := ⟨f,x,b⟩
        have hs := cut_left q [(l,z)]
        obtain ⟨qs,K,hq,hcov,hsub,hnum⟩ := ih _ (by simp [q] at *; omega) q rfl
        let E := if q.stop ∈ X then K else insert s(q.stop,l) K
        refine ⟨qs,E,?_,?_,?_,?_⟩
        · rcases hq with h | ⟨v,h,h₁,h₂,h₃,h₄⟩
          · exact Or.inl h
          · exact Or.inr ⟨v,h,h₁.trans hs,h₂,h₃,h₄⟩
        · intro e he; change e ∈ (extRun q [(l,z)]).edges at he; rw [edges_ext] at he
          rcases Finset.mem_union.mp he with he | he
          · have hh : K ⊆ E := by dsimp [E]; split <;> simp
            exact (hcov e he).imp (fun h => Finset.union_subset_union_left hh h) id
          change e ∈ (Ribbon.mk f q.stop [(l,z)]).edges at he
          simp only [edges_cons,edges_nil,Finset.mem_insert,Finset.notMem_empty,or_false] at he
          rcases he with rfl | rfl
          · by_cases hy : q.stop ∈ X
            · exact Or.inr ⟨_,hy,Sym2.mem_mk_left ..⟩
            · exact Or.inl (Finset.mem_union_left _ (by simp [E,hy]))
          · exact Or.inr ⟨z,hz,Sym2.mem_mk_right ..⟩
        · change E ⊆ (extRun q [(l,z)]).edges; rw [edges_ext]
          intro e he; by_cases hy : q.stop ∈ X <;> simp only [E,hy,if_true,if_false] at he
          · exact Finset.mem_union_left _ (hsub he)
          · rcases Finset.mem_insert.mp he with rfl | he
            · exact Finset.mem_union_right _ (by simp [nextRun])
            · exact Finset.mem_union_left _ (hsub he)
        · change E.card ≤ _ + fee X (extRun q [(l,z)]).stop
          rw [stop_ext]; change E.card ≤ fee X x + fee X z
          by_cases hy : q.stop ∈ X
          · simpa only [E,fee,hz,hy,if_true] using hnum
          · have := Finset.card_insert_le s(q.stop,l) K
            change K.card ≤ fee X x + fee X q.stop at hnum
            simp only [E,fee,hy,hz,if_false,if_true] at *; omega
      · let p : Ribbon V := ⟨f,x,b ++ [(l,z)]⟩
        have he : p.stop = z := by change (extRun ⟨f,x,b⟩ [(l,z)]).stop = _; rw [stop_ext]; rfl
        exact ⟨[p],∅,Or.inr ⟨p,rfl,.refl _,hr,hx,he ▸ hz⟩,fun e he => Or.inl (by simpa using he),by simp,by simp⟩

theorem clip (X : Finset V) (p : Ribbon V) :
    ∃ (qs : List (Ribbon V)) (K : Finset (Sym2 V)),
      (qs = [] ∨ ∃ q, qs = [q] ∧ Slice q p ∧ q.run ≠ [] ∧ q.start ∉ X ∧ q.stop ∉ X) ∧
      (∀ e ∈ p.edges, e ∈ K ∪ ink qs ∨ Hit X e) ∧ K ⊆ p.edges ∧ K.card ≤ 2 := by
  obtain ⟨qs,K,h,c,s,n⟩ := clip_one X p
  exact ⟨qs,K,h,c,s,n.trans (by unfold fee; split_ifs <;> decide)⟩

end EG184.Readying
