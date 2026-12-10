import Submission.ScanBase

/-! # Rerooting parent-first scans and constructing a scan of a finite tree -/

namespace Erdos548.Scan

open List

variable {V : Type*}

private theorem valid_snoc {seen : List V} {es : List (V × V)} {e : V × V} :
    Valid seen (es ++ [e]) ↔ Valid seen es ∧
      (e.1 ∈ seen ∨ e.1 ∈ es.map Prod.snd) ∧ ¬(e.2 ∈ seen ∨ e.2 ∈ es.map Prod.snd) := by
  induction es generalizing seen with
  | nil => simp [Valid]
  | cons d ds ih =>
    simp only [cons_append, Valid, ih, map_cons, mem_cons]
    tauto

private theorem valid_snoc_root {r : V} {es : List (V × V)} {e : V × V} :
    Valid [r] (es ++ [e]) ↔ Valid [r] es ∧ e.1 ∈ labels r es ∧ e.2 ∉ labels r es := by
  simpa [labels] using (valid_snoc (seen := [r]) (es := es) (e := e))

private theorem labels_snoc (r : V) (es : List (V × V)) (e : V × V) :
    labels r (es ++ [e]) = labels r es ++ [e.2] := by simp [labels]

private theorem valid_add_unused {seen : List V} {es : List (V × V)} {x : V}
    (h : Valid seen es) (hx : x ∉ es.map Prod.snd) : Valid (seen ++ [x]) es := by
  induction es generalizing seen with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hp, hn, ht⟩ := h
    simp only [map_cons, mem_cons, not_or] at hx
    exact ⟨mem_append_left _ hp, by simp [hn, Ne.symm hx.1], ih ht hx.2⟩

/-- Reorient the same undirected tree at `p`. The root contributes one extra
source on the opposite side of the source-list permutation. -/
private theorem reroot_at {r p : V} {es : List (V × V)} (h : Valid [r] es)
    (hp : p ∈ labels r es) : ∃ bs : List (V × V), Valid [p] bs ∧
      (p :: es.map Prod.fst).Perm (r :: bs.map Prod.fst) ∧
      (labels r es).Perm (labels p bs) ∧ ∀ z ∈ bs, z ∈ es ∨ z.swap ∈ es := by
  induction es using List.reverseRecOn generalizing p with
  | nil =>
    have he : p = r := by simpa [labels] using hp
    subst p
    exact ⟨[], trivial, .refl _, .refl _, by simp⟩
  | append_singleton es d ih =>
    obtain ⟨hv, hu, hw⟩ := valid_snoc_root.mp h
    by_cases he : p = d.2
    · subst p
      obtain ⟨bs, hb, hs, hl, hz⟩ := ih hv hu
      have hf : d.2 ∉ labels d.1 bs := fun hm => hw (hl.mem_iff.mpr hm)
      have hne : d.1 ≠ d.2 := fun he => hw (he ▸ hu)
      have hf' : d.2 ∉ bs.map Prod.snd := fun hm => hf (mem_cons_of_mem _ hm)
      refine ⟨(d.2, d.1) :: bs, ⟨by simp, by simpa using hne, valid_add_unused hb hf'⟩, ?_, ?_, ?_⟩
      · simp only [map_append, map_cons, map_nil]
        calc
          d.2 :: (es.map Prod.fst ++ [d.1]) ~ d.2 :: d.1 :: es.map Prod.fst :=
            (perm_append_comm (l₂ := [d.1])).cons _
          _ ~ d.2 :: r :: bs.map Prod.fst := hs.cons _
          _ ~ r :: d.2 :: bs.map Prod.fst := .swap _ _ _
      · rw [labels_snoc]
        exact (perm_append_comm (l₂ := [d.2])).trans (hl.cons _)
      · intro z hz'
        rcases mem_cons.mp hz' with rfl | hz'
        · right
          simp
        · exact (hz z hz').imp (mem_append_left _) (mem_append_left _)
    · have hprev : p ∈ labels r es := by simpa [labels_snoc, he] using hp
      obtain ⟨bs, hb, hs, hl, hz⟩ := ih hv hprev
      refine ⟨bs ++ [d], valid_snoc_root.mpr ⟨hb, hl.mem_iff.mp hu, fun hm => hw (hl.mem_iff.mpr hm)⟩,
        ?_, ?_, ?_⟩
      · simpa only [map_append, map_cons, map_nil, cons_append] using hs.append_right [d.1]
      · simpa only [labels_snoc] using hl.append_right [d.2]
      · intro z hz'
        rcases mem_append.mp hz' with hm | hm
        · exact (hz z hm).imp (mem_append_left _) (mem_append_left _)
        · exact Or.inl (mem_append_right _ hm)

/-- Reroot the prefix at the parent of its next edge. Attach the fresh child
at the old root, exactly compensating for the change of source multiplicities. -/
theorem reroot_step {V : Type*} {r : V} {es : List (V × V)} {e : V × V}
    (h : Valid [r] (es ++ [e])) : ∃ bs : List (V × V), Valid [e.1] bs ∧
      ((es ++ [e]).map Prod.fst).Perm (bs.map Prod.fst) ∧
      (labels r (es ++ [e])).Perm (labels e.1 bs) ∧
      ∀ z ∈ bs, z ∈ es ∨ z.swap ∈ es ∨ z = (r, e.2) := by
  obtain ⟨hv, hp, hf⟩ := valid_snoc_root.mp h
  obtain ⟨bs, hb, hs, hl, hz⟩ := reroot_at hv hp
  have hr : r ∈ labels r es := mem_cons_self ..
  refine ⟨bs ++ [(r, e.2)], valid_snoc_root.mpr ⟨hb, hl.mem_iff.mp hr, fun hm => hf (hl.mem_iff.mpr hm)⟩,
    ?_, ?_, ?_⟩
  · simp only [map_append, map_cons, map_nil]
    exact (perm_append_comm (l₂ := [e.1])).trans (hs.trans (perm_append_comm (l₁ := [r])))
  · simpa only [labels_snoc] using hl.append_right [e.2]
  · intro z hm
    rcases mem_append.mp hm with hm | hm
    · exact (hz z hm).imp_right Or.inl
    · exact Or.inr (Or.inr (mem_singleton.mp hm))

private structure CompleteScan (T : SimpleGraph V) (r : V) (es : List (V × V)) : Prop where
  valid : Valid [r] es
  all_labels : ∀ v, v ∈ labels r es
  all_edges : ∀ a b, T.Adj a b → (a,b) ∈ es ∨ (b,a) ∈ es

private theorem valid_map {W : Type*} {f : V → W} (hf : Function.Injective f)
    {seen : List V} {es : List (V × V)} (h : Valid seen es) :
    Valid (seen.map f) (es.map (Prod.map f f)) := by
  induction es generalizing seen with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨hp, hn, ht⟩ := h
    exact ⟨mem_map_of_mem hp, fun hm => hn ((mem_map_of_injective hf).mp hm), ih ht⟩

private theorem labels_map {W : Type*} (f : V → W) (r : V) (es : List (V × V)) :
    labels (f r) (es.map (Prod.map f f)) = (labels r es).map f := by
  simp [labels, map_map, Function.comp_def]

private abbrev Without (l : V) := ↥({l}ᶜ : Set V)

/-- Restore a leaf of `T` after scanning the induced tree without it. -/
private theorem restore_leaf {T : SimpleGraph V} {l p : V} (hlp : T.Adj l p)
    (hpar : ∀ b, T.Adj l b → b = p) {r : Without l} {es : List (Without l × Without l)}
    (s : CompleteScan (T.induce ({l}ᶜ : Set V)) r es) :
    CompleteScan T (r : V) (es.map (Prod.map Subtype.val Subtype.val) ++ [(p,l)]) := by
  let bs := es.map (Prod.map Subtype.val Subtype.val)
  change CompleteScan T (r : V) (bs ++ [(p,l)])
  have hlabels : labels (r : V) bs = (labels r es).map Subtype.val := labels_map ..
  have hcover (x : V) (hx : x ≠ l) : x ∈ labels (r : V) bs := by
    rw [hlabels]
    exact mem_map_of_mem (f := Subtype.val) (s.all_labels ⟨x, hx⟩)
  have hf : l ∉ labels (r : V) bs := by
    rw [hlabels]
    intro h
    obtain ⟨y, _, he⟩ := mem_map.mp h
    exact y.property he
  refine ⟨valid_snoc_root.mpr ⟨valid_map Subtype.val_injective s.valid, hcover p hlp.ne.symm, hf⟩,
    ?_, ?_⟩
  · intro x
    rw [labels_snoc]
    by_cases hx : x = l
    · exact mem_append_right _ (mem_singleton.mpr hx)
    · exact mem_append_left _ (hcover x hx)
  · intro a b hab
    by_cases ha : a = l
    · subst a
      exact Or.inr (mem_append_right _ (by simp [hpar b hab]))
    by_cases hb : b = l
    · subst b
      exact Or.inl (mem_append_right _ (by simp [hpar a hab.symm]))
    rcases s.all_edges ⟨a, ha⟩ ⟨b, hb⟩ hab with hm | hm
    · exact Or.inl (mem_append_left _ (mem_map_of_mem (f := Prod.map Subtype.val Subtype.val) hm))
    · exact Or.inr (mem_append_left _ (mem_map_of_mem (f := Prod.map Subtype.val Subtype.val) hm))

/-- Scan a tree starting at a prescribed root: in a nontrivial tree one of
its two distinct leaves is different from the root and can be saved for last. -/
private theorem scan_from_root {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : ∃ es, CompleteScan T r es := by
  classical
  rcases subsingleton_or_nontrivial V with hs | hnt
  · exact ⟨[], trivial, fun v => by simp [labels, hs.elim v r],
      fun a b h => (h.ne (hs.elim a b)).elim⟩
  · obtain ⟨l, hlr, hl⟩ : ∃ l : V, l ≠ r ∧ T.degree l = 1 := by
      obtain ⟨a, b, hab, ha, hb⟩ := hT.exists_ne_and_degree_eq_one
      by_cases he : a = r
      · exact ⟨b, he ▸ hab.symm, hb⟩
      · exact ⟨a, he, ha⟩
    have hsmall : Fintype.card (Without l) < Fintype.card V :=
      Fintype.card_subtype_lt (show l ∉ ({l}ᶜ : Set V) from by simp)
    have hS : (T.induce ({l}ᶜ : Set V)).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩
    obtain ⟨es, hscan⟩ := scan_from_root _ hS (⟨r, hlr.symm⟩ : Without l)
    obtain ⟨p, hlp, hp⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
    exact ⟨_, restore_leaf hlp hp hscan⟩
termination_by Fintype.card V
decreasing_by exact hsmall

private theorem nodup_labels {r : V} {es : List (V × V)} (h : Valid [r] es) :
    (labels r es).Nodup := by
  induction es using List.reverseRecOn with
  | nil => simp [labels]
  | append_singleton es e ih =>
    obtain ⟨hv, _, hf⟩ := valid_snoc_root.mp h
    simpa only [labels_snoc, concat_eq_append] using Nodup.concat hf (ih hv)

/-- Choose a leaf, scan the tree without it starting at its parent, and then
append their edge. Every label occurs exactly once and every tree edge is scanned. -/
theorem plan_of_tree {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (hcard : 2 ≤ Fintype.card V) : ∃ (r l : V) (es : List (V × V)),
      Valid [r] (es ++ [(r,l)]) ∧ (∀ v, v ∈ labels r (es ++ [(r,l)])) ∧
      (∀ a b, T.Adj a b → (a,b) ∈ es ++ [(r,l)] ∨ (b,a) ∈ es ++ [(r,l)]) ∧
      es.length + 2 = Fintype.card V := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨r, hlr, hr⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
  have hS : (T.induce ({l}ᶜ : Set V)).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩
  obtain ⟨es, hscan⟩ := scan_from_root _ hS (⟨r, hlr.ne.symm⟩ : Without l)
  let bs := es.map (Prod.map Subtype.val Subtype.val)
  have s : CompleteScan T r (bs ++ [(r,l)]) := restore_leaf hlr hr hscan
  refine ⟨r, l, bs, s.valid, s.all_labels, s.all_edges, ?_⟩
  have hall : (labels r (bs ++ [(r,l)])).toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun x => mem_toFinset.mpr (s.all_labels x)
  have hc := toFinset_card_of_nodup (nodup_labels s.valid)
  rw [hall, Finset.card_univ] at hc
  simpa [labels] using hc.symm

end Erdos548.Scan
