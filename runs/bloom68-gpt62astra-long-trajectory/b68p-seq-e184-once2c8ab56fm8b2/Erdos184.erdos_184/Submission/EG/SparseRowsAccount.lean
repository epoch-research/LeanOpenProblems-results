import Submission.EG.SparseRowsPacking

/-! Translate a packing into the row interface. Distinct two-vertex segments
at a fixed vertex inject into the keys of its actual neighbor edges. -/

namespace EG.SparseRows

private theorem render_flatten (rs : List (List Edge)) : (render rs).flatten = rs.flatten.map word :=
  List.map_flatten.symm

private theorem edges_word (b : Edge) : edgesOf (word b) = {key b} := by simp [edgesOf, word, key]

private theorem fold_words (l : List Edge) :
    ((l.map word).map edgesOf).foldr (· ∪ ·) ∅ = (l.map key).toFinset := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, List.foldr_cons, edges_word, ih, List.toFinset_cons,
      Finset.singleton_union]

theorem unit_render (rs : List (List Edge)) : unitEdges (render rs) = (keys rs).toFinset := by
  rw [unitEdges, render_flatten, fold_words]; rfl

private theorem word_ends (b : Edge) : endsList (word b) = word b := rfl

private def touches (v : ℕ) (b : Edge) : Bool := decide (b.1 = v ∨ b.2 = v)

private theorem count_touches {l : List Edge} (hne : ∀ b ∈ l, b.1 ≠ b.2) (v : ℕ) :
    (l.flatMap word).count v = (l.filter (touches v)).length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have ht := ih fun c hc => hne c (List.mem_cons_of_mem b hc)
    have hn := hne b List.mem_cons_self
    change (b.1 :: b.2 :: l.flatMap word).count v = _
    by_cases hx : b.1 = v
    · have hy : b.2 ≠ v := fun he => hn (hx.trans he.symm)
      simp [touches, hx, hy, ht]
    · by_cases hy : b.2 = v <;> simp [touches, hx, hy, ht]

private theorem load_le_degree {D : Finset ℕ} {J : Edges} {rs : List (List Edge)} (hJ : On D J)
    (hn : (keys rs).Nodup) (hm : ∀ b ∈ rs.flatten, key b ∈ J) (v : ℕ) :
    rowLoad (render rs) v ≤ (nbr D J v).card := by
  let l := rs.flatten.filter (touches v)
  have hnd : (l.map key).Nodup := (List.filter_sublist.map key).nodup hn
  have hsub : (l.map key).toFinset ⊆ (nbr D J v).image (edge v) := by
    intro k hk
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    obtain ⟨hr, ht⟩ := List.mem_filter.mp hb
    apply Finset.mem_image.mpr
    apply incident hJ (hm b hr)
    rw [verts_key]
    rcases (of_decide_eq_true ht : b.1 = v ∨ b.2 = v) with h | h <;> simp [verts, h]
  calc
    rowLoad (render rs) v = (rs.flatten.flatMap word).count v := by
      simp only [rowLoad, render_flatten, List.flatMap_map, word_ends]
    _ = l.length := count_touches (fun b hb => (segment_on hJ (hm b hb)).2.2) v
    _ = (l.map key).toFinset.card := by rw [List.toFinset_card_of_nodup hnd, List.length_map]
    _ ≤ ((nbr D J v).image (edge v)).card := Finset.card_le_card hsub
    _ ≤ (nbr D J v).card := Finset.card_image_le

theorem Packing.rowsOK {D f d J rs F} (p : Packing f d J rs F) (hJ : On D J)
    (hd : ∀ x ∈ D, (nbr D J x).card ≤ d) : RowsOK (render rs) D f J (2*d+2) d := by
  have hm (b : Edge) (hb : b ∈ rs.flatten) : key b ∈ J := p.sub (List.mem_toFinset.mpr (List.mem_map_of_mem hb))
  constructor
  · intro w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hne, hnodes, hj, hlen⟩ := p.good r hr
    refine ⟨by simpa using hne, List.flatMap_def ▸ hnodes, hj, by rw [List.length_map]; omega, ?_⟩
    intro t ht
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
    have h := segment_on hJ (hm b (List.mem_flatten.mpr ⟨r, hr, hb⟩))
    exact ⟨by rfl, by simpa [word, Finset.insert_subset_iff] using And.intro h.1 h.2.1⟩
  · have h := List.Pairwise.map (fun k => ({k} : Edges)) (fun _ _ hne => Finset.disjoint_singleton.mpr hne) p.distinct
    simpa only [render_flatten, List.map_map, Function.comp_def, edges_word, keys] using h
  · rw [unit_render]; exact p.sub
  · intro v
    refine (load_le_degree hJ p.distinct hm v).trans ?_
    by_cases hv : v ∈ D
    · exact hd _ hv
    · have hzero : nbr D J v = ∅ := Finset.filter_eq_empty_iff.mpr fun u _ he =>
        hv (segment_on hJ (b := (v, u)) he).1
      simp [hzero]

end EG.SparseRows
