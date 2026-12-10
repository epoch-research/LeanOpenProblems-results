import Submission.WingExcursions

/-! Closing a batch of vertex-disjoint excursion words with one cyclic gap per word. -/
namespace E184.Wing

private def first : List Exc → ℕ → ℕ
  | [], a => a
  | p :: _, _ => p.x

private def gaps (c : Nodes) (a : ℕ) : List Exc → List Hole
  | [] => []
  | p :: ps => ⟨p.z, first ps a, c, c⟩ :: gaps c a ps

def frame (c : Nodes) (ps : List Exc) : Frame :=
  ⟨ps.flatMap Exc.word, gaps c (first ps 0) ps⟩

private theorem length_gaps (c : Nodes) (a : ℕ) (ps : List Exc) :
    (gaps c a ps).length = ps.length := by induction ps <;> simp [gaps, *]

@[simp] theorem frame_holes_length (c : Nodes) (ps : List Exc) :
    (frame c ps).holes.length = ps.length := length_gaps ..

@[simp] theorem frame_body_length (c : Nodes) (ps : List Exc) :
    (frame c ps).body.length = 3 * ps.length := by
  change (ps.flatMap Exc.word).length = _
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Exc.word, ih, Nat.mul_succ]

private theorem gaps_dom (c : Nodes) (a : ℕ) (ps : List Exc) {j : Hole} (hj : j ∈ gaps c a ps) :
    j.dom = c ∧ j.allow = c := by
  induction ps with
  | nil => cases hj
  | cons p ps ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨rfl, rfl⟩
    · exact ih hj

theorem frame_good {c : Nodes} {ps : List Exc} {j : Hole} (hj : j ∈ (frame c ps).holes) :
    j.dom = c ∧ j.allow = c := gaps_dom c _ ps hj

/-- The endpoint list simply shifts its first entry to its last position when
going from excursions to the gaps between them. -/
private theorem ends_gaps (c : Nodes) (a : ℕ) (ps : List Exc) :
    first ps a :: (gaps c a ps).flatMap Hole.tips = ps.flatMap Exc.tips ++ [a] := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (fun l => p.x :: p.z :: l) ih

theorem frame_tips (c : Nodes) (ps : List Exc) :
    ((frame c ps).holes.flatMap Hole.tips).Perm (ps.flatMap Exc.tips) := by
  let a := first ps 0
  have ha : first ps a = a := by cases ps <;> rfl
  have hh := ends_gaps c a ps
  rw [ha] at hh
  exact List.Perm.cons_inv (hh ▸ List.perm_append_singleton a (ps.flatMap Exc.tips))

private def inside (p : Exc) : List Edge := [s(p.x,p.mid), s(p.mid,p.z)]

private theorem mem_inside {p : Exc} {e : Edge} : e ∈ inside p ↔ e ∈ p.edges := by
  simp [inside, Exc.edges, Sym2.eq_swap (a := p.mid) (b := p.z)]

/-- Move the third edge of each triple to the back of the edge list. All three
positions still exist when there is only a single triple. -/
private theorem edges_gaps (c : Nodes) (a : ℕ) (ps : List Exc) :
    (wordEdges (ps.flatMap Exc.word ++ [a])).Perm
      (ps.flatMap inside ++ (gaps c a ps).map Hole.edge) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h : wordEdges ((p::ps).flatMap Exc.word ++ [a]) =
        s(p.x,p.mid) :: s(p.mid,p.z) :: s(p.z,first ps a) :: wordEdges (ps.flatMap Exc.word ++ [a]) :=
      by cases ps <;> rfl
    rw [h]
    exact (((ih.cons _).trans List.perm_middle.symm).cons _).cons _

private theorem edges_frame (c : Nodes) (ps : List Exc) :
    let f := frame c ps
    (wordEdges (f.body ++ f.body.head?.toList)).Perm (ps.flatMap inside ++ f.holes.map Hole.edge) := by
  cases ps with
  | nil => rfl
  | cons p ps => exact edges_gaps c p.x (p :: ps)

private theorem mem_word {p : Exc} {a : ℕ} : a ∈ p.word ↔ a ∈ p.verts := by
  simp [Exc.word, Exc.verts]; tauto

private theorem tips_sub {ps : List Exc} : (ps.flatMap Exc.tips).Sublist (ps.flatMap Exc.word) := by
  apply List.Sublist.flatMap_right
  intro p _
  exact (List.Sublist.refl [p.z] |>.cons p.mid |>.cons_cons p.x)

theorem Legal.nodup {l d : Nodes} {E : Edges} {p : Exc} (h : Legal l d E p)
    (hd : Disjoint l d) : p.word.Nodup := by
  have hx : p.x ≠ p.mid := fun he => Finset.disjoint_left.mp hd h.left (he ▸ h.outside)
  have hz : p.mid ≠ p.z := fun he => Finset.disjoint_left.mp hd h.right (he ▸ h.outside)
  simp [Exc.word, hx, h.ne, hz]

/-- A nonempty independent batch produces one valid frame. Its fixed part is
exactly the union of its excursion edges; the closing gaps contribute no fixed edge. -/
theorem batch_frame {c : Nodes} {ps : List Exc} (hne : ps ≠ [])
    (hn : ∀ p ∈ ps, p.word.Nodup) (hc : ∀ p ∈ ps, p.ends ⊆ c)
    (hd : ps.Pairwise (fun p q => Disjoint p.verts q.verts)) :
    (frame c ps).Valid ∧ (frame c ps).fixed = Union (ps.map Exc.edges) := by
  let f := frame c ps
  have body : f.body.Nodup := List.nodup_flatMap.mpr ⟨hn, hd.imp (fun h _ ha hb =>
    Finset.disjoint_left.mp h (mem_word.mp ha) (mem_word.mp hb))⟩
  have len : 3 ≤ f.body.length := by
    have hl := List.length_pos_iff.mpr hne
    dsimp only [f]; rw [frame_body_length]; omega
  have ep := edges_frame c ps
  have both := List.nodup_append'.mp (ep.nodup_iff.mp (nodup_wordEdges_close body len))
  have decomp : cedges f.body = (ps.flatMap inside).toFinset ∪ (f.holes.map Hole.edge).toFinset := by
    ext e
    simpa only [cedges, pedges, List.mem_toFinset, List.mem_append, Finset.mem_union] using
      (ep.mem_iff (a := e))
  have perm := frame_tips c ps
  have tips : (f.holes.flatMap Hole.tips).Nodup := perm.nodup_iff.mpr (body.sublist tips_sub)
  have tip_mem {j : Hole} (hj : j ∈ f.holes) {a : ℕ} (ha : a ∈ j.tips) : a ∈ c := by
    obtain ⟨p, hp, ha'⟩ := List.mem_flatMap.mp (perm.subset (List.mem_flatMap.mpr ⟨j,hj,ha⟩))
    exact hc p hp (by simpa [Exc.tips] using ha')
  refine ⟨⟨body, Or.inl len, both.2.1, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨dom, allow⟩ := frame_good hj
    have hn' := (List.nodup_flatMap.mp tips).1 j hj
    refine ⟨?_, by simpa [Hole.tips] using hn', dom ▸ tip_mem hj (by simp [Hole.tips]),
      dom ▸ tip_mem hj (by simp [Hole.tips]), by rw [dom,allow]⟩
    change j.edge ∈ cedges f.body
    rw [decomp]
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hj))
  · change cedges f.body \ (f.holes.map Hole.edge).toFinset = _
    rw [decomp, Finset.union_sdiff_cancel_right]
    · ext e
      simp [mem_inside]
    · exact Finset.disjoint_left.mpr fun _ h k => both.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp k)

end E184.Wing
