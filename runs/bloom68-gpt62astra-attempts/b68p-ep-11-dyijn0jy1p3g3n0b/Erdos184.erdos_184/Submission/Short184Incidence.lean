import Submission.Short184Strands

/-! # Charges to distinct incident edges

A visit anywhere on a nontrivial strand can be charged to at least one
incident edge in its word. Exact submultiset inclusion in the loopless
input graph then bounds all visits at a vertex by its number of neighbors.
-/

namespace EG184.Routing.ShortPaths

variable {I V : Type*}

open scoped Classical in
noncomputable def visits (A : Multiset (Strand I V)) (v : V) := A.countP (v ∈ ·.word)

open scoped Classical in
theorem visits_cons (p : Strand I V) (A : Multiset (Strand I V)) (v : V) :
    visits (p ::ₘ A) v = visits A v + if v ∈ p.word then 1 else 0 := Multiset.countP_cons ..

/-- There is no isolated vertex of a nontrivial edge word. -/
private theorem incident_witness {p : List V} (hp : 2 ≤ p.length) {v : V} (hv : v ∈ p) :
    ∃ e ∈ wordEdges p, v ∈ e := by
  induction p with
  | nil => simp at hp
  | cons a l ih =>
    cases l with
    | nil => simp at hp
    | cons b l =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨s(v,b), List.mem_cons_self, Sym2.mem_mk_left ..⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨s(a,v), List.mem_cons_self, Sym2.mem_mk_right ..⟩
      cases l with
      | nil => simp at hv
      | cons c t =>
        obtain ⟨e, he, hm⟩ := ih (by simp) (List.mem_cons_of_mem _ hv)
        exact ⟨e, List.mem_cons_of_mem _ he, hm⟩

open scoped Classical in
private theorem visits_le_inc (A : Multiset (Strand I V)) (v : V) :
    visits A v ≤ (raws A).countP (v ∈ ·) := by
  induction A using Multiset.induction with
  | empty => exact le_rfl
  | cons p A ih =>
    rw [visits_cons, raws, Multiset.cons_bind, Multiset.countP_add]
    by_cases h : v ∈ p.word
    · have hh := incident_witness (p := p.word) (by simp [Strand.word]) h
      have : 0 < p.raw.countP (v ∈ ·) := Multiset.countP_pos.mpr hh
      rw [if_pos h]; change visits A v + 1 ≤ p.raw.countP (v ∈ ·) + (raws A).countP (v ∈ ·)
      omega
    · rw [if_neg h, add_zero]; exact ih.trans (Nat.le_add_left ..)

/-- Pass from incidence in the edge multiset to the degree in the simple graph. -/
theorem visits_le_degree {A : Multiset (Strand I V)} {J : Finset (Sym2 V)} (hJ : proper J)
    (hsub : raws A ≤ J.val) (v : V) : visits A v ≤ (adj J v).card := by
  classical
  apply (visits_le_inc A v).trans <| (Multiset.countP_le_of_le (v ∈ ·) hsub).trans ?_
  rw [Multiset.countP_eq_card_filter]
  change (J.filter (v ∈ ·)).card ≤ _
  apply le_trans _ (Finset.card_image_le (s := adj J v) (f := fun y ↦ s(v,y)))
  apply Finset.card_le_card
  intro e he
  obtain ⟨heJ,hv⟩ := Finset.mem_filter.mp he
  have hm := Sym2.other_mem hv
  exact Finset.mem_image.mpr ⟨_, Finset.mem_biUnion.mpr ⟨e, he,
    Finset.mem_erase.mpr ⟨Sym2.other_ne (hJ _ heJ) hv, Sym2.mem_toFinset.mpr hm⟩⟩,
    Sym2.other_spec hv⟩

open scoped Classical in
/-- Simplicity keeps the two ends of *each* strand distinct, so endpoint
multiplicity is bounded by visits, including after chopping and trimming. -/
theorem ports_le_visits (A : Multiset (Strand I V)) {C : I → Finset V} {lab : V → Label}
    (ha : ∀ p ∈ A, p.Valid C lab) (v : V) : (ports A).count v ≤ visits A v := by
  induction A using Multiset.induction with
  | empty => exact le_rfl
  | cons p A ih =>
    obtain ⟨hp, ht⟩ := Multiset.forall_mem_cons.mp ha
    have h : p.tips.count v ≤ if v ∈ p.word then 1 else 0 := by
      by_cases h₁ : v = p.a
      · simp [h₁, Strand.tips, hp.ne]
      by_cases h₂ : v = p.b
      · simp [h₂, Strand.tips, hp.ne.symm]
      simp [Strand.tips, h₁, h₂]
    simpa only [ports, Multiset.cons_bind, Multiset.count_add, visits_cons, Nat.add_comm (visits A v)]
      using Nat.add_le_add h (ih ht)

end EG184.Routing.ShortPaths
