import Submission.TripleFramesClasses

/-! # A cyclic frame for one small batch of exterior triples -/

namespace EG184.TripleData

variable {g : Region} (P : TripleData g)

/-- One end charge per triple using `w`, not one full load allowance per frame. -/
def endCharge (w : ℕ) (t : Trip) : ℕ := if w = t.x ∨ w = t.y then 1 else 0

private def mark (w z : ℕ) : ℕ := if z = w then 1 else 0

private theorem lastD (p : List ℕ) (hp : p ≠ []) : p.getLast hp = p.getLastD 0 := by
  cases p with
  | nil => contradiction
  | cons => rw [List.getLast_eq_getLastD, List.getLastD_cons]

private theorem headD (p : List ℕ) (hp : p ≠ []) : p.head hp = p.headD 0 := by
  cases p with
  | nil => contradiction
  | cons => rfl

/-- Read the endpoint sum in the original list order. The defaults are never used:
`ofFragments_end_sum` has already reindexed the heads by cyclic successor. -/
private theorem fragment_load (Q : Frame.Fragments) (w : ℕ) :
    (Frame.ofFragments Q).load w = (Q.paths.map (fun p => mark w (p.getLastD 0))).sum +
      (Q.paths.map (fun p => mark w (p.headD 0))).sum := by
  change (∑ i : (Frame.ofFragments Q).Gap, (mark w ((Frame.ofFragments Q).src i) +
    mark w ((Frame.ofFragments Q).dst i))) = _
  rw [Frame.ofFragments_end_sum Q]
  simp only [lastD, headD, List.get_eq_getElem]
  rw [Fin.sum_univ_fun_getElem Q.paths (fun p => mark w (p.getLastD 0)),
    Fin.sum_univ_fun_getElem Q.paths (fun p => mark w (p.headD 0))]

/-- Close a nonempty batch cyclically, including a batch with just one triple.
The real edges are the exact multiset sum; all requests run between ports in `U`. -/
theorem frame_of_batch {U : Finset ℕ} (hu : U ∈ g.us) (S : Finset Trip)
    (hS : S ⊆ P.classTr U) (hne : S.Nonempty) (hcap : S.card ≤ g.D)
    (hdis : (S : Set Trip).Pairwise fun a b => a.verts.Disjoint b.verts) :
    ∃ f : Frame, LocalFrame g f ∧ f.fixedEdges = ∑ t ∈ S, t.edges ∧
      ∀ w, f.load w = ∑ t ∈ S, endCharge w t := by
  let paths := S.toList.map Trip.verts
  have hlen : paths.flatten.length = 3*S.card := by
    simp [paths, List.length_flatten, List.map_map, Function.comp_def, Trip.verts, List.map_const', Nat.mul_comm]
  have hmem {p : List ℕ} (hp : p ∈ paths) : ∃ t ∈ S, t.verts = p := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
    exact ⟨t, Finset.mem_toList.mp ht, rfl⟩
  let Q := Frame.Fragments.ofDisjoint paths (by
      intro p hp; obtain ⟨t,_,rfl⟩ := hmem hp; simp) (by
      intro p hp; obtain ⟨t,ht,rfl⟩ := hmem hp; exact P.verts_nodup (P.classTr_spec (hS ht)).1)
    (List.pairwise_map.mpr (S.nodup_toList.imp_of_mem (fun ha hb hn =>
      hdis (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hn))) (by have := hne.card_pos; omega)
  have hpaths : Q.paths = paths := rfl
  have ports (p : List ℕ) (hp : p ∈ Q.paths) :
      p.getLast (Q.nonempty p hp) ∈ U ∧ p.head (Q.nonempty p hp) ∈ U := by
    obtain ⟨t,ht,rfl⟩ := hmem (hpaths ▸ hp)
    exact ⟨(P.classTr_spec (hS ht)).2.2, (P.classTr_spec (hS ht)).2.1⟩
  have forbidden (A : Finset ℕ) : (A ∩ (Frame.ofFragments Q).verts.toFinset).card ≤ 3*g.D := by
    calc _ ≤ (Frame.ofFragments Q).verts.toFinset.card := Finset.card_le_card Finset.inter_subset_right
         _ ≤ (Frame.ofFragments Q).verts.length := List.toFinset_card_le _
         _ = 3*S.card := by rw [Frame.ofFragments_verts, hpaths, hlen]
         _ ≤ _ := Nat.mul_le_mul_left _ hcap
  refine ⟨Frame.ofFragments Q, ?_, ?_, ?_⟩
  · refine ⟨Or.inr (Frame.ofFragments_gaps_nonempty Q), ?_, ?_, ?_, ?_⟩
    · intro a
      obtain ⟨i,rfl⟩ := Q.gapEquiv.surjective a
      refine ⟨U, hu, ?_⟩
      simp only [Frame.Fragments.gapEquiv_apply, Frame.Fragments.gap_src, Frame.Fragments.gap_dst]
      exact ⟨(ports _ (Q.paths.get_mem i)).1, (ports _ (Q.paths.get_mem (Frame.next i))).2⟩
    · rw [Frame.ofFragments_card_gaps, hpaths, List.length_map, Finset.length_toList]
      unfold Region.K; omega
    · intro V _; exact (forbidden (g.R ∩ V)).trans (by unfold Region.K; omega)
    · exact (forbidden g.R).trans (by unfold Region.K; omega)
  · rw [Frame.ofFragments_fixedEdges, hpaths, List.map_map]; exact Finset.sum_map_toList ..
  · intro w
    calc (Frame.ofFragments Q).load w = (∑ t ∈ S, mark w t.y) + (∑ t ∈ S, mark w t.x) := by
           rw [fragment_load, hpaths]
           simp only [paths, List.map_map, Finset.sum_map_toList]; rfl
         _ = _ := by
           rw [← Finset.sum_add_distrib]
           apply Finset.sum_congr rfl; intro t ht
           have hn := (P.ports t (P.classTr_spec (hS ht)).1).1
           unfold mark endCharge
           split_ifs <;> omega

end EG184.TripleData
