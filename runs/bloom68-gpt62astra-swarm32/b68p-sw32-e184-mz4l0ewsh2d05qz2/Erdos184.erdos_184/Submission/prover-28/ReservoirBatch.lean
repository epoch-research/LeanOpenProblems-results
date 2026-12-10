import Submission.DenseSetup

/-!
# Simultaneous edge-disjoint reservoir routes

For each new request we forbid used edges in the reservoir, and the reservoir
neighbors of its two terminals along previously chosen paths. Simplicity and the
terminal load bound control the size of this neighbor mask.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos184Aux

private theorem rb_mem {V : Type*} {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
    {e : Sym2 V} {v : V} (he : e ∈ p.edges) (hv : v ∈ e) : v ∈ p.support :=
  Walk.mem_support_iff_exists_mem_edges.mpr <| .inr ⟨e, he, hv⟩

/-- Any bounded batch of same-block requests between ports can be linked through
`U` by pairwise edge-disjoint short simple paths. No path uses a port internally,
and every edge used by any request touches `U`. -/
theorem route_reservoir_batch {V K : Type*} (G : SimpleGraph V) (c : V → K)
    (ports U : Finset V) {w e ℓ D : ℕ} (hres : HasReservoir G c ports U w e ℓ)
    (hsep : Disjoint ports U) {I : Type*} [Fintype I] (s t : I → V)
    (hs : ∀ i, s i ∈ ports) (ht : ∀ i, t i ∈ ports) (hc : ∀ i, c (s i) = c (t i))
    (hload : ∀ v, (univ.filter (fun i : I ↦ s i = v ∨ t i = v)).card ≤ D)
    (hw : 4*D ≤ w) (he : Fintype.card I * ℓ ≤ e) :
    ∃ P : (i : I) → G.Walk (s i) (t i),
      (∀ i, (P i).IsPath ∧ (P i).length ≤ ℓ ∧
        (∀ v ∈ (P i).support, v ≠ s i → v ≠ t i → v ∈ U) ∧
        (∀ a ∈ (P i).edges, ∃ z ∈ a, z ∈ U)) ∧
      Pairwise (fun i j ↦ Disjoint (P i).edges.toFinset (P j).edges.toFinset) := by
  classical
  choose P₀ hP₀ using fun i ↦ hres (hs i) (ht i) (hc i) ∅ ∅ (by simp) (by simp) (by simp)
  let good (i : I) (p : G.Walk (s i) (t i)) : Prop := p.IsPath ∧ p.length ≤ ℓ ∧
        (∀ v ∈ p.support, v ≠ s i → v ≠ t i → v ∈ U) ∧ (∀ a ∈ p.edges, ∃ z ∈ a, z ∈ U)
  let incident (v : V) := univ.filter (fun j : I ↦ s j = v ∨ t j = v)
  have aux (A : Finset I) : ∃ P : (i : I) → G.Walk (s i) (t i),
      (∀ i ∈ A, good i (P i)) ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (P i).edges.toFinset (P j).edges.toFinset := by
    induction A using Finset.induction_on with
    | empty => exact ⟨P₀, by simp⟩
    | @insert i A hi ih =>
      obtain ⟨P,hP,hdis⟩ := ih
      let F := (A.biUnion (fun j ↦ (P j).edges.toFinset)).filter (fun a ↦ ∀ z ∈ a, z ∈ U)
      have hF : F.card ≤ e := calc
        F.card ≤ (A.biUnion (fun j ↦ (P j).edges.toFinset)).card := card_filter_le ..
        _ ≤ ∑ j ∈ A, (P j).edges.toFinset.card := card_biUnion_le
        _ ≤ ∑ _j ∈ A, ℓ := sum_le_sum (fun j hj ↦ (List.toFinset_card_le _).trans
          (by simpa using (hP j hj).2.1))
        _ ≤ Fintype.card I * ℓ := by simpa using Nat.mul_le_mul_right ℓ A.card_le_univ
        _ ≤ _ := he
      let J := incident (s i) ∪ incident (t i)
      let W := J.biUnion (fun j ↦ {(P j).snd, (P j).penultimate})
      have hW : W.card ≤ w := calc
        W.card ≤ ∑ j ∈ J, ({(P j).snd, (P j).penultimate} : Finset V).card := card_biUnion_le
        _ ≤ ∑ _j ∈ J, 2 := sum_le_sum (fun j _ ↦ Finset.card_le_two)
        _ ≤ 4 * D := by
          have hj := (card_union_le (incident (s i)) (incident (t i))).trans
            (Nat.add_le_add (hload (s i)) (hload (t i)))
          change J.card ≤ D + D at hj
          simpa only [sum_const, Nat.nsmul_eq_mul] using (by omega : J.card * 2 ≤ 4 * D)
        _ ≤ _ := hw
      obtain ⟨p,hp,hl,hin,hmeet,havoid⟩ := hres (hs i) (ht i) (hc i) W F hW hF
        (fun a ha ↦ (mem_filter.mp ha).2)
      have hclear (j) (hj : j ∈ A) : Disjoint p.edges.toFinset (P j).edges.toFinset := by
        apply Finset.disjoint_left.mpr
        intro a hap haq
        have hpe := List.mem_toFinset.mp hap
        have hqe := List.mem_toFinset.mp haq
        obtain ⟨z,hza,hz⟩ := hmeet a hpe
        have hex : ¬∀ v ∈ a, v ∈ U := by
          intro hcU
          have haf : a ∈ F := mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,haq⟩,hcU⟩
          exact Finset.disjoint_left.mp havoid hap haf
        push Not at hex
        obtain ⟨v,hva,hv⟩ := hex
        have hsv : v = s i ∨ v = t i := by
          by_contra! h; exact hv (hin v (rb_mem hpe hva) h.1 h.2).1
        have htv : v = s j ∨ v = t j := by
          by_contra! h; exact hv ((hP j hj).2.2.1 v (rb_mem hqe hva) h.1 h.2)
        have hjv : j ∈ incident v := mem_filter.mpr ⟨mem_univ _, htv.imp Eq.symm Eq.symm⟩
        have hjJ : j ∈ J := hsv.elim (fun eq ↦ mem_union_left _ (eq ▸ hjv))
          (fun eq ↦ mem_union_right _ (eq ▸ hjv))
        have hva' := (Sym2.mem_and_mem_iff (show v ≠ z from fun h ↦ hv (h.symm ▸ hz))).mp ⟨hva,hza⟩
        have hzW : z ∈ W := by
          apply mem_biUnion.mpr
          refine ⟨j,hjJ,?_⟩
          rw [hva'] at hqe
          rcases htv with rfl|rfl
          · simp [(hP j hj).1.eq_snd_of_mem_edges hqe]
          · simp [(hP j hj).1.eq_penultimate_of_mem_edges hqe]
        have hzu (u) (hu : u ∈ ports) : z ≠ u := fun eq ↦ Finset.disjoint_left.mp hsep hu (eq ▸ hz)
        exact (hin z (rb_mem hpe hza) (hzu _ (hs i)) (hzu _ (ht i))).2 hzW
      let Q := Function.update P i p
      have hQi : Q i = p := Function.update_self ..
      have hQA (j) (hj : j ∈ A) : Q j = P j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
      refine ⟨Q, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · rw [hQi]; exact ⟨hp,hl,fun v hv hn hm ↦ (hin v hv hn hm).1,hmeet⟩
        · rw [hQA j hj]; exact hP j hj
      · intro j hj k hk hne
        by_cases ej : j = i
        · subst j
          have hka := (mem_insert.mp hk).resolve_left hne.symm
          rw [hQi,hQA k hka]; exact hclear k hka
        have hja := (mem_insert.mp hj).resolve_left ej
        by_cases ek : k = i
        · subst k; rw [hQi,hQA j hja]; exact (hclear j hja).symm
        have hka := (mem_insert.mp hk).resolve_left ek
        rw [hQA j hja,hQA k hka]; exact hdis j hja k hka hne
  obtain ⟨P,hP,hdis⟩ := aux univ
  exact ⟨P,fun i ↦ hP i (mem_univ _),fun i j h ↦ hdis i (mem_univ _) j (mem_univ _) h⟩

end Erdos184Aux
