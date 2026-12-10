import Submission.BackboneLedger

/-! # One frame for a path and all its return links

Fragment 0 is the entire original path, fragment `j+1` is the oriented link
leaving class `j`. Gap `i` lies in class `i`, including the final gap back
to fragment 0. When the route has length zero this is just the last-to-first
gap on the original path. The original path can be arbitrarily long: none of
its vertices contribute to the prescribed-vertex count inside the reserve.
-/

namespace EG184.Backbone

private theorem lastD {l : List ℕ} (hn : l ≠ []) : l.getLast hn = l.getLastD 0 := by
  simp [List.getLast?_eq_some_getLast hn]

private theorem headD {l : List ℕ} (hn : l ≠ []) : l.head hn = l.headD 0 := by
  simp [List.head?_eq_some_head hn]

/-- An edge- and load-exact closure label for a single routed class path. -/
theorem frame_for_route {g : Region} {p : List ℕ} (simple : p.Nodup) (two : 2 ≤ p.length)
    (clean : ∀ x ∈ p, x ∈ g.clean) (r : Route g p) (a b : Fin r.len → ℕ)
    (hab : ∀ j, a j ∈ g.R ∩ (r.cls j.val).val ∧ b j ∈ g.R ∩ (r.cls (j.val+1)).val ∧
      ed (a j) (b j) ∈ g.F)
    (hd : ∀ j k, j ≠ k → Disjoint ({a j,b j} : Finset ℕ) {a k,b k}) :
    ∃ f : Frame, LocalFrame g f ∧ f.fixedEdges = (↑(pathEdges p) : Multiset Edge) +
      (∑ j, {ed (a j) (b j)}) ∧
      ∀ v, f.load v = pathEnds v p + ∑ j, if a j = v ∨ b j = v then 1 else 0 := by
  let one (j : Fin r.len) := [a j, b j]
  let more := List.ofFn one
  let block : Fin (r.len+1) → List ℕ := Fin.cases p one
  have layout : List.ofFn block = p :: more := by rw [List.ofFn_succ]; rfl
  have distinct (j) : a j ≠ b j := Sym2.mk_isDiag_iff.not.mp (g.valid _ (hab j).2.2).1
  have inR (j) {x : ℕ} (hx : x ∈ one j) : x ∈ g.R := by
    rcases (by simpa [one] using hx : x = a j ∨ x = b j) with rfl | rfl
    · exact (Finset.mem_inter.mp (hab j).1).1
    · exact (Finset.mem_inter.mp (hab j).2.1).1
  have length_more : more.flatten.length = 2*r.len := by
    simp [more, List.length_flatten, List.map_ofFn, Function.comp_def, one, Nat.mul_comm]
  let Q := Frame.Fragments.ofDisjoint (List.ofFn block) (by
      rw [layout, List.forall_mem_cons]; refine ⟨List.ne_nil_of_length_pos (by omega), ?_⟩
      intro l hl; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl; simp [one]) (by
      rw [layout, List.forall_mem_cons]; refine ⟨simple, ?_⟩
      intro l hl; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl; simp [one, distinct]) (by
      rw [layout, List.pairwise_cons]; constructor
      · intro l hl; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
        exact fun x hp hx => clean_not_reserve (clean x hp) (inR j hx)
      · apply List.pairwise_ofFn.mpr; intro j k hjk
        apply List.disjoint_toFinset_iff_disjoint.mp
        simpa [one] using hd j k hjk.ne) (by
      rw [layout, List.flatten_cons, List.length_append]; omega)
  have hpaths : Q.paths = p :: more := layout
  have qn : Q.paths.length = r.len+1 := List.length_ofFn
  let ix := finCongr qn
  have get (i : Fin Q.paths.length) : Q.paths.get i = block (ix i) := List.get_ofFn block i
  have shift (i : Fin Q.paths.length) : ix (Frame.next i) = Frame.next (ix i) :=
    Fin.ext (congrArg ((i.val + 1) % ·) qn)
  have last (i : Fin (r.len+1)) : (block i).getLastD 0 ∈ (r.cls i.val).val := by
    induction i using Fin.cases with
    | zero => exact r.start_mem
    | succ j => exact (Finset.mem_inter.mp (hab j).2.1).2
  have nextHead (i : Fin (r.len+1)) : (block (Frame.next i)).headD 0 ∈ (r.cls i.val).val := by
    by_cases hi : i.val < r.len
    · let j : Fin r.len := ⟨i.val,hi⟩
      have hn : Frame.next i = j.succ := Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ hi))
      rw [hn]; exact (Finset.mem_inter.mp (hab j).1).2
    · have hi' : i.val = r.len := by omega
      have hn : Frame.next i = 0 := Fin.ext (by change (i.val+1) % (r.len+1) = 0; rw [hi', Nat.mod_self])
      rw [hn, hi']; exact r.finish_mem
  have small (A : Finset ℕ) (hA : A ⊆ g.R) :
      (A ∩ (Frame.ofFragments Q).verts.toFinset).card ≤ 2*r.len := by
    calc _ ≤ more.flatten.toFinset.card := Finset.card_le_card (by
           intro x hx
           obtain ⟨ha,hx⟩ := Finset.mem_inter.mp hx
           rw [Frame.ofFragments_verts, hpaths, List.flatten_cons, List.toFinset_append, Finset.mem_union] at hx
           exact hx.resolve_left (fun hp => clean_not_reserve (clean x (List.mem_toFinset.mp hp)) (hA ha)))
         _ ≤ _ := (List.toFinset_card_le _).trans_eq length_more
  refine ⟨Frame.ofFragments Q, ?_, ?_, ?_⟩
  · have len_le := r.len_le
    refine ⟨Or.inr (Frame.ofFragments_gaps_nonempty Q), ?_, ?_, ?_, ?_⟩
    · intro gap; obtain ⟨i,rfl⟩ := Q.gapEquiv.surjective gap
      refine ⟨(r.cls (ix i).val).val, (r.cls _).prop, ?_⟩
      simpa only [Q.gapEquiv_apply, Q.gap_src, Q.gap_dst, lastD, headD, get, shift]
        using And.intro (last (ix i)) (nextHead (ix i))
    · rw [Frame.ofFragments_card_gaps, qn]; unfold Region.K; omega
    · intro U _; exact (small _ Finset.inter_subset_left).trans (by unfold Region.K; omega)
    · exact (small _ (Finset.Subset.refl _)).trans (by unfold Region.K; omega)
  · simp only [Frame.ofFragments_fixedEdges, hpaths, List.map_cons, List.sum_cons, more,
      List.map_ofFn, List.sum_ofFn, Function.comp_apply]; rfl
  · intro v
    simp only [fragments_load, hpaths, List.map_cons, List.sum_cons, more, List.map_ofFn,
      List.sum_ofFn, Function.comp_apply, one, pathEnds_pair (distinct _) v]

end EG184.Backbone
