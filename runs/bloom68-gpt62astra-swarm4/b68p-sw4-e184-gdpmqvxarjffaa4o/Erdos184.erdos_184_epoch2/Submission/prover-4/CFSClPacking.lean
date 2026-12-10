import Submission.CFSClRoute
import Submission.CFSClTrim

/-! # Packing the closures online

`W` is the kept portion of the guest edge set; `F` contains only connector
edges. The two pools remain disjoint because only the latter meet the reservoir.
The degree sum on `X \ B` counts endpoint requests, not connector lengths.
-/

namespace EG.CFS.ClosureProof

variable {V : Type*} [DecidableEq V]

/-- Invariants after processing the family `Q` of guest paths. -/
structure Packing (E : Finset (Sym2 V)) (X B : Finset V) (r : ℕ) (Q : Finset (List V))
    (W F : Finset (Sym2 V)) : Prop where
  guest : W ⊆ Q.biUnion pathEdges
  reservoir : F ⊆ E
  hits : cover F B
  size : F.card ≤ Q.card * (r^6 + 1)
  degrees : Capped B F (r^60)
  requests : (∑ z ∈ X \ B, deg F z) ≤ 2 * Q.card
  cheap : cost (W ∪ F) ≤ Q.card
  accounts : Accounts (Q.biUnion pathEdges) W (heavy (X \ B) F (r^60))

omit [DecidableEq V] in
private theorem accounts_mono {U D D' : Finset (Sym2 V)} {S S' : Finset V}
    (h : Accounts U D S) (hd : D ⊆ D') (hs : S ⊆ S') : Accounts U D' S' := by
  intro e he
  rcases h e he with hk | ⟨z,hz,hze⟩
  · exact Or.inl (hd hk)
  · exact Or.inr ⟨z,hs hz,hze⟩

/-- Route any family satisfying the global size budget. Degree and size room for
one call of the router are stated as numerical hypotheses here. -/
theorem pack_paths {E : Finset (Sym2 V)} {X B : Finset V} {r : ℕ} (hr : 0 < r)
    (hroom : r^60 + 2 ≤ r^70) (router : Router E X B r) (Q : Finset (List V)) :
    Q.card * (r^6 + 1) * 2 ≤ r^70 * r^60 →
    (∀ l ∈ Q, l.Nodup ∧ 2 ≤ l.length) → ((Q : Set (List V)).PairwiseDisjoint pathEdges) →
    Q.biUnion pathEdges ⊆ ind E (X \ B) →
    ∃ W F : Finset (Sym2 V), Packing E X B r Q W F := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    refine ⟨∅,∅,⟨by simp, by simp, by simp [cover], by simp, by simp [Capped, deg],
      by simp [deg], ?_, by simp [Accounts]⟩⟩
    simpa using cost_le_card (∅ : Finset (Sym2 V))
  | @insert l Q hl ih =>
    intro hsize hlines hdis hguest
    have hsl := Finset.subset_insert l Q
    have hsc := Finset.card_le_card hsl
    have hsu := Finset.biUnion_subset_biUnion_of_subset_left pathEdges hsl
    have hl' : l ∈ insert l Q := Finset.mem_insert_self _ _
    have hlu := Finset.subset_biUnion_of_mem pathEdges hl'
    have hbudget : Q.card * (r^6 + 1) * 2 ≤ r^70 * r^60 :=
      (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ hsc)).trans hsize
    obtain ⟨W,F,p⟩ := ih hbudget (fun m hm ↦ hlines m (hsl hm))
      (fun _ hm _ hn hne ↦ hdis (hsl hm) (hsl hn) hne) (hsu.trans hguest)
    obtain ⟨hn, _hlen⟩ := hlines l hl'
    let H := heavy (X \ B) F (r^60)
    rcases trim_path H l hn with hdrop | ⟨x,y,j,hx,hy,hn',hj,ha⟩
    · -- No request is made for a fully trimmed path.
      refine ⟨W,F,⟨p.guest.trans hsu, p.reservoir, p.hits,
        p.size.trans (Nat.mul_le_mul_right _ hsc), p.degrees,
        p.requests.trans (Nat.mul_le_mul_left _ hsc), p.cheap.trans hsc, ?_⟩⟩
      intro e he
      rw [Finset.biUnion_insert] at he
      exact (Finset.mem_union.mp he).elim (fun h ↦ Or.inr (hdrop e h)) (p.accounts e)
    · let D := pathEdges (line x y j)
      have hD : D ⊆ ind E (X \ B) := hj.trans (hlu.trans hguest)
      have hout (z : V) (hz : z ∈ line x y j) : z ∈ X \ B := by
        obtain ⟨e,he,hze⟩ := exists_pathEdge_of_mem (l := line x y j) (by simp [line]) hz
        exact (Finset.mem_filter.mp (hD he)).2 (Sym2.mem_toFinset.mpr hze)
      have hload {z : V} (hz : z ∈ line x y j) (hh : z ∉ H) : deg F z < r^60 :=
        lt_of_not_ge (fun h ↦ hh (Finset.mem_filter.mpr ⟨hout z hz,h⟩))
      obtain ⟨C,ext⟩ := route_guest hr hroom ((Nat.mul_le_mul_right 2 p.size).trans hbudget) router
        p.degrees hn' hout (hload (by simp [line]) hx) (hload (by simp [line]) hy)
      have hWD : Disjoint W D := by
        apply Disjoint.mono p.guest hj
        apply (Finset.disjoint_biUnion_left _ _ _).mpr
        intro m hm
        exact hdis (hsl hm) hl' (fun h ↦ hl (h ▸ hm))
      have hcycles : Disjoint (W ∪ F) (D ∪ C) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hWD,
          disjoint_ind_cover (p.guest.trans (hsu.trans hguest)) ext.hits⟩,
          Finset.disjoint_union_right.mpr ⟨(disjoint_ind_cover hD p.hits).symm, ext.fresh⟩⟩
      refine ⟨W ∪ D, F ∪ C, ⟨Finset.union_subset (p.guest.trans hsu) (hj.trans hlu),
        Finset.union_subset p.reservoir ext.sub, ?_, ?_, ext.degrees, ?_, ?_, ?_⟩⟩
      · exact fun e he ↦ (Finset.mem_union.mp he).elim (p.hits e) (ext.hits e)
      · rw [Finset.card_insert_of_notMem hl, Nat.succ_mul]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add p.size ext.size)
      · rw [Finset.card_insert_of_notMem hl, Nat.mul_succ]
        exact ext.requests.trans (Nat.add_le_add_right p.requests 2)
      · calc
          cost (W ∪ D ∪ (F ∪ C)) = cost ((W ∪ F) ∪ (D ∪ C)) := by congr 1; ac_rfl
          _ ≤ cost (W ∪ F) + cost (D ∪ C) := cost_union_le hcycles
          _ ≤ Q.card + 1 := Nat.add_le_add p.cheap (cost_le_one_of_good ext.cycle)
          _ = _ := (Finset.card_insert_of_notMem hl).symm
      · have hH := heavy_mono (X \ B) (Finset.subset_union_left (s₁ := F) (s₂ := C)) (r^60)
        have hold := accounts_mono p.accounts (Finset.subset_union_left (s₁ := W) (s₂ := D)) hH
        have hnew := accounts_mono ha (Finset.subset_union_right (s₁ := W) (s₂ := D)) hH
        intro e he
        rw [Finset.biUnion_insert] at he
        exact (Finset.mem_union.mp he).elim (hnew e) (hold e)

end EG.CFS.ClosureProof
