import Submission.PrepScheme

/-! The maximal directed segments of a nested routing. Forward induction builds
a simple walk; backward induction gives each edge a unique starting edge. -/

namespace EG.Prep.Routing
open Relation SimpleGraph Finset Function
variable {I V : Type*} [Fintype V] [Fintype I] {G : SimpleGraph V} {U : Finset V}
variable (R : Routing G U I)

private theorem shrink {i j : I} (h : R.step i j) : (R.box j).card < (R.box i).card :=
  card_lt_card ((ssubset_iff_of_subset (R.nest h).1).mpr ⟨_, R.fst_mem i, (R.nest h).2⟩)

/-- Every edge traces back to a unique start. -/
theorem rooted (i : I) : ∃! a, Start R.step a ∧ ReflTransGen R.step a i := by
  classical
  induction i using (measure fun i => U.card - (R.box i).card).wf.induction with
  | _ i ih =>
    by_cases hp : ∃ j, R.step j i
    · obtain ⟨j, hj⟩ := hp
      have dec : U.card - (R.box j).card < U.card - (R.box i).card := by
        have := R.shrink hj; have := card_le_card (R.inU j); omega
      obtain ⟨a, ⟨ha, hr⟩, hu⟩ := ih j dec
      refine ⟨a, ⟨ha, hr.tail hj⟩, ?_⟩
      rintro b ⟨hb, hbi⟩
      rcases hbi.cases_tail with he | ⟨k, hk, hki⟩
      · exact False.elim (hb j (he ▸ hj))
      · exact hu b ⟨hb, R.prev_unique hki hj ▸ hk⟩
    · have hs : Start R.step i := fun j h => hp ⟨j, h⟩
      refine ⟨i, ⟨hs, .refl⟩, ?_⟩
      rintro b ⟨_, hbi⟩
      exact (hbi.cases_tail.resolve_right (fun ⟨k, _, hki⟩ => hs k hki)).symm

private theorem future_turn {i j k : I} (h : R.step i j) :
    ReflTransGen R.step i k ↔ k = i ∨ ReflTransGen R.step j k := by
  constructor
  · intro hr; rcases hr.cases_head with e | ⟨j', h', hr'⟩
    · exact Or.inl e.symm
    · exact Or.inr (R.next_unique h' h ▸ hr')
  · rintro (rfl | hr)
    · exact .refl
    · exact hr.head h

/-- Starting at any edge, follow all available turns. Its edge set is described
by forward reachability, including the initial and terminal edges. -/
theorem walk_to_stop (i : I) :
    ∃ (z : I) (w : G.Walk (R.d i).fst (R.d z).snd),
      ReflTransGen R.step i z ∧ Stop R.step z ∧ w.IsPath ∧ (R.d i).fst ≠ (R.d z).snd ∧
      (∀ v ∈ w.support, v ∈ R.box i) ∧
      (∀ e, e ∈ w.edges ↔ ∃ k, ReflTransGen R.step i k ∧ (R.d k).edge = e) := by
  classical
  induction i using (measure fun i => (R.box i).card).wf.induction with
  | _ i ih =>
    by_cases hp : ∃ j, R.step i j
    · obtain ⟨j, hj⟩ := hp
      obtain ⟨z, w, hr, hz, hpath, _, hs, he⟩ := ih j (R.shrink hj)
      obtain ⟨hsub, hdrop⟩ := R.nest hj
      have hadj : G.Adj (R.d i).fst (R.d j).fst := R.link hj ▸ (R.d i).adj
      have hedge : s((R.d i).fst, (R.d j).fst) = (R.d i).edge := by rw [← R.link hj]; rfl
      refine ⟨z, .cons hadj w, hr.head hj, hz, ?_, ?_, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨fun h => hdrop (hs _ h), w.isPath_def.mp hpath⟩
      · exact fun h => hdrop (h ▸ hs _ w.end_mem_support)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | h
        · exact R.fst_mem i
        · exact hsub (hs _ h)
      · intro e
        rw [Walk.edges_cons, List.mem_cons, hedge, he]
        constructor
        · rintro (rfl | ⟨k, hr', rfl⟩)
          · exact ⟨i, .refl, rfl⟩
          · exact ⟨k, hr'.head hj, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          rcases (R.future_turn hj).mp hk with rfl | hk'
          · exact Or.inl rfl
          · exact Or.inr ⟨k, hk', rfl⟩
    · have hs : Stop R.step i := fun j h => hp ⟨j, h⟩
      have only_self (k : I) : ReflTransGen R.step i k ↔ i = k :=
        ⟨fun h => h.cases_head.resolve_right (fun ⟨j, hj, _⟩ => hs j hj), fun h => h ▸ .refl⟩
      refine ⟨i, .cons (R.d i).adj .nil, .refl, hs, ?_, (R.d i).fst_ne_snd, ?_, ?_⟩
      · simp [Walk.isPath_def]
      · intro v hv
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact R.fst_mem i
        · exact R.snd_mem i
      · intro e; simp [only_self, Dart.edge, eq_comm]

end EG.Prep.Routing
