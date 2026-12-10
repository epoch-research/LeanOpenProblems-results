import Submission.EGBase

/-! # Extracting and lifting a circuit on a bank of roots

The projected edges are *labelled*: loops and parallel pairs are allowed. Keep one
label for each edge of a spanning forest of the underlying simple graph. A spare
label closes the unique forest path between its roots. -/

namespace EG.RootCycle

open SimpleGraph

/-- A spare label, together with a simple path of other labels between its roots.
The path can have length zero (a loop) or one (parallel edges). -/
private theorem forest_path {W ι : Type*} [Fintype W] [Nonempty W] [Fintype ι]
    (L U : ι → W) (hc : Fintype.card W ≤ Fintype.card ι) :
    ∃ (F : SimpleGraph W) (pick : F.Dart → ι) (p : ι) (w : F.Walk (U p) (L p)),
      w.IsPath ∧ (∀ d, s(L (pick d), U (pick d)) = d.edge) ∧
      (w.darts.map pick ++ [p]).Nodup := by
  classical
  let ep (i : ι) := s(L i, U i)
  let G := SimpleGraph.fromEdgeSet (Set.range ep)
  obtain ⟨F, hFG, hF, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  obtain ⟨T, hFT, _, hT⟩ := (SimpleGraph.connected_top : (⊤ : SimpleGraph W).Connected)
    |>.exists_isTree_le_of_le_of_isAcyclic (le_top : F ≤ ⊤) hF
  have hcount : Fintype.card F.edgeSet < Fintype.card ι := by
    have := Finset.card_le_card (SimpleGraph.edgeFinset_mono hFT)
    have := hT.card_edgeFinset
    rw [← F.edgeFinset_card]
    omega
  have labels (e : F.edgeSet) : ∃ i, ep i = e.val :=
    (SimpleGraph.le_fromEdgeSet_iff _ _).mp hFG e.property
  choose sel hsel using labels
  have ⟨p, hfresh⟩ : ∃ p : ι, ∀ e, sel e ≠ p := by
    by_contra! h
    exact hcount.not_ge (Fintype.card_le_of_surjective sel h)
  have hr : F.Reachable (U p) (L p) := by
    rw [hreach]
    by_cases heq : L p = U p
    · rw [heq]
    · have hadj : G.Adj (L p) (U p) := ⟨⟨p, rfl⟩, heq⟩
      exact hadj.symm.reachable
  obtain ⟨w, hw⟩ := hr.exists_isPath
  let pick (d : F.Dart) := sel ⟨d.edge, d.edge_mem⟩
  have he (d : F.Dart) : ep (pick d) = d.edge := hsel _
  refine ⟨F, pick, p, w, hw, he, List.nodup_append'.2 ⟨?_, by simp, ?_⟩⟩
  · apply List.Nodup.of_map ep
    simpa only [List.map_map, Function.comp_def, he, Walk.edges_eq_map_darts] using
      hw.isTrail.edges_nodup
  · intro i hi hip
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hi
    exact hfresh _ (List.mem_singleton.mp hip)

variable {V : Type*} [DecidableEq V]

/-- Split at a pivot, retaining exactly the edges of both pieces. -/
private theorem pivot (a b : List V) (x : V) :
    pathEdges (a ++ x :: b) = pathEdges (a ++ [x]) ∪ pathEdges (x :: b) := by
  induction a with
  | nil => simp [pathEdges]
  | cons u a ih => cases a with
    | nil => simp [pathEdges]
    | cons v a =>
      simpa only [List.cons_append, pathEdges, Finset.insert_union] using congrArg (insert s(u,v)) ih

private theorem reverse_edges (a : List V) : pathEdges a.reverse = pathEdges a := by
  match a with
  | [] | [_] => rfl
  | x :: y :: a =>
    have ih := reverse_edges (y :: a)
    simp only [List.reverse_cons] at ih ⊢
    rw [List.append_assoc, List.singleton_append, pivot, ih]
    simp [pathEdges, Sym2.eq_swap (a := y) (b := x)]

/-- A block of a lifted cycle begins with its root and contains the interior
vertices of a label in either their original or their reverse order. -/
private structure Part (V : Type*) where
  root : V
  label : List V
  back : Bool

private def Part.inner (b : Part V) : List V :=
  if b.back then b.label.reverse else b.label

private def Part.row (b : Part V) : List V := b.root :: b.inner

omit [DecidableEq V] in
private theorem Part.mem_inner (b : Part V) {x : V} : x ∈ b.inner ↔ x ∈ b.label := by
  unfold inner; split <;> simp

omit [DecidableEq V] in
private theorem Part.nodup_inner (b : Part V) (h : b.label.Nodup) : b.inner.Nodup := by
  unfold inner; split <;> simpa using h

/-- No vertex is repeated when the root sequence and the label sequence have no
repetitions and the label interiors are disjoint from one another and the roots. -/
private theorem nodup_rows (P : Finset (List V)) (R : Finset V)
    (hp : ∀ p ∈ P, p.Nodup) (havoid : ∀ p ∈ P, ∀ x ∈ p, x ∉ R)
    (hdis : (P : Set (List V)).PairwiseDisjoint List.toFinset)
    (B : List (Part V)) (hB : ∀ b ∈ B, b.root ∈ R ∧ b.label ∈ P)
    (hr : (B.map Part.root).Nodup) (hl : (B.map Part.label).Nodup) :
    (B.flatMap Part.row).Nodup := by
  induction B with
  | nil => simp
  | cons b B ih =>
    obtain ⟨hr', hr⟩ := List.nodup_cons.mp hr
    obtain ⟨hl', hl⟩ := List.nodup_cons.mp hl
    obtain ⟨hbR, hbP⟩ := hB b (.head _)
    have hB' := fun c (hc : c ∈ B) ↦ hB c (.tail _ hc)
    refine List.nodup_append'.mpr ⟨List.nodup_cons.mpr ⟨?_, b.nodup_inner (hp b.label hbP)⟩,
      ih hB' hr hl, ?_⟩
    · exact fun h ↦ havoid _ hbP _ (b.mem_inner.mp h) hbR
    · intro x hxb hxB
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hxB
      obtain ⟨hcR, hcP⟩ := hB' c hc
      rcases List.mem_cons.mp hxb with hxb | hxb <;> rcases List.mem_cons.mp hxc with hxc | hxc
      · exact hr' (List.mem_map.mpr ⟨c, hc, hxc.symm.trans hxb⟩)
      · exact havoid _ hcP _ (c.mem_inner.mp hxc) (hxb ▸ hbR)
      · exact havoid _ hbP _ (b.mem_inner.mp hxb) (hxc ▸ hcR)
      · have hbc : b.label ≠ c.label := fun e ↦ hl' (List.mem_map.mpr ⟨c, hc, e.symm⟩)
        exact Finset.disjoint_left.mp (hdis hbP hcP hbc)
          (List.mem_toFinset.mpr (b.mem_inner.mp hxb)) (List.mem_toFinset.mpr (c.mem_inner.mp hxc))

section Expansion

variable {W : Type*} {F : SimpleGraph W} (j : W → V) (part : F.Dart → Part V)

/-- The half-open expansion of a root walk: excludes just its final root. -/
private def pre {a b : W} (w : F.Walk a b) := w.darts.flatMap (fun d ↦ (part d).row)

omit [DecidableEq V] in
private theorem pre_start (hroot : ∀ d, (part d).root = j d.fst)
    {a b : W} (w : F.Walk a b) (t : List V) :
    ∃ u, pre part w ++ j b :: t = j a :: u := by
  cases w with
  | nil => exact ⟨t, rfl⟩
  | @cons a c b h w =>
    simp [pre, Part.row, hroot]

private theorem pre_edges (g : List V → Finset (Sym2 V))
    (hroot : ∀ d, (part d).root = j d.fst)
    (he : ∀ d, pathEdges ((part d).row ++ [j d.snd]) = g (part d).label)
    {a b : W} (w : F.Walk a b) (t : List V) :
    pathEdges (pre part w ++ j b :: t) =
      (w.darts.map (fun d ↦ (part d).label)).toFinset.biUnion g ∪ pathEdges (j b :: t) := by
  induction w with
  | nil => simp [pre]
  | @cons a c b h w ih =>
    let d : F.Dart := ⟨(a,c), h⟩
    obtain ⟨u, hu⟩ := pre_start j part hroot w t
    change pathEdges (((part d).row ++ pre part w) ++ j b :: t) =
      ((part d).label :: w.darts.map (fun d ↦ (part d).label)).toFinset.biUnion g ∪ _
    rw [List.append_assoc, hu, pivot]
    have he' : pathEdges ((part d).row ++ [j c]) = g (part d).label := he d
    rw [he', ← hu, ih]
    simp [Finset.biUnion_insert, Finset.union_assoc]

end Expansion

/-- With a nonempty family, even `|R| ≤ |P|` suffices. Every selected group is
retained in full, including its two reserved spokes. -/
theorem _root_.EG.exists_root_cycle_of_le (P : Finset (List V)) (R : Finset V)
    (rL rR : List V → V)
    (hp : ∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length)
    (hr : ∀ p ∈ P, rL p ∈ R ∧ rR p ∈ R)
    (havoid : ∀ p ∈ P, ∀ x ∈ p, x ∉ R)
    (hdis : (P : Set (List V)).PairwiseDisjoint List.toFinset)
    (hne : P.Nonempty) (hcard : R.card ≤ P.card) :
    ∃ Q ⊆ P, Q.Nonempty ∧ ∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧
      Q.biUnion (fun p ↦ pathEdges (rL p :: (p ++ [rR p]))) = cycEdges l := by
  classical
  let L (p : P) : R := ⟨rL p.val, (hr p.val p.property).1⟩
  let U (p : P) : R := ⟨rR p.val, (hr p.val p.property).2⟩
  have : Nonempty R := ⟨L ⟨hne.choose, hne.choose_spec⟩⟩
  obtain ⟨F, pick, p, w, hw, hep, hlabels⟩ := forest_path L U (by simpa using hcard)
  let g (q : List V) := pathEdges (rL q :: (q ++ [rR q]))
  let j : R → V := Subtype.val
  let part (d : F.Dart) : Part V := ⟨j d.fst, (pick d).val, decide (L (pick d) ≠ d.fst)⟩
  let last : Part V := ⟨j (L p), p.val, false⟩
  let B := w.darts.map part ++ [last]
  let l := B.flatMap Part.row
  let Q := insert p.val (w.darts.map (fun d ↦ (pick d).val)).toFinset
  have hB : ∀ b ∈ B, b.root ∈ R ∧ b.label ∈ P := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨d.fst.property, (pick d).property⟩
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨(L p).property, p.property⟩
  have hroots : (B.map Part.root).Nodup := by
    have h := hw.support_nodup.map (Subtype.val_injective : Function.Injective j)
    rw [← w.map_fst_darts_append] at h
    simpa [B, part, last, List.map_map, Function.comp_def] using h
  have hpaths : (B.map Part.label).Nodup := by
    have h := hlabels.map (Subtype.val_injective : Function.Injective (Subtype.val : P → List V))
    simpa [B, part, last, List.map_map, Function.comp_def] using h
  have hl : l = pre part w ++ j (L p) :: p.val := by
    simp [l, B, pre, List.flatMap_map, last, Part.row, Part.inner]
  have hroot (d : F.Dart) : (part d).root = j d.fst := rfl
  have htake : l.take 1 = [j (U p)] := by
    obtain ⟨s, hs⟩ := pre_start j part hroot w p.val
    rw [hl, hs]; rfl
  have hedge (d : F.Dart) : pathEdges ((part d).row ++ [j d.snd]) = g (part d).label := by
    rcases Sym2.eq_iff.mp (hep d) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hL : rL (pick d).val = j d.fst := congrArg j h₁
      have hU : rR (pick d).val = j d.snd := congrArg j h₂
      simp [part, Part.row, Part.inner, g, h₁, hL, hU]
    · have hL : rL (pick d).val = j d.snd := congrArg j h₁
      have hU : rR (pick d).val = j d.fst := congrArg j h₂
      simpa [part, Part.row, Part.inner, g, h₁, hL, hU] using
        reverse_edges (rL (pick d).val :: ((pick d).val ++ [rR (pick d).val]))
  refine ⟨Q, ?_, Finset.insert_nonempty _ _, l,
    nodup_rows P R (fun q hq ↦ (hp q hq).1) havoid hdis B hB hroots hpaths, ?_, ?_⟩
  · apply Finset.insert_subset p.property
    intro q hq
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact (pick d).property
  · rw [hl, List.length_append, List.length_cons]
    have := (hp p.val p.property).2
    omega
  · change Q.biUnion g = pathEdges (l ++ l.take 1)
    rw [htake, hl, List.append_assoc, List.cons_append, pre_edges j part g hroot hedge]
    simp [Q, Finset.biUnion_insert, part, g, L, U, j, Finset.union_comm]

/-- If the number of disjoint groups exceeds the number of roots, some
nonempty subfamily is *exactly* the edge set of a simple cycle. -/
theorem _root_.EG.exists_root_cycle (P : Finset (List V)) (R : Finset V)
    (rL rR : List V → V)
    (hp : ∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length)
    (hr : ∀ p ∈ P, rL p ∈ R ∧ rR p ∈ R)
    (havoid : ∀ p ∈ P, ∀ x ∈ p, x ∉ R)
    (hdis : (P : Set (List V)).PairwiseDisjoint List.toFinset)
    (hcard : R.card < P.card) :
    ∃ Q ⊆ P, Q.Nonempty ∧ ∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧
      Q.biUnion (fun p ↦ pathEdges (rL p :: (p ++ [rR p]))) = cycEdges l :=
  exists_root_cycle_of_le P R rL rR hp hr havoid hdis
    (Finset.card_pos.mp ((Nat.zero_le _).trans_lt hcard)) hcard.le

/-- The `EG.Good` form of `EG.exists_root_cycle`. -/
theorem _root_.EG.exists_root_good (P : Finset (List V)) (R : Finset V)
    (rL rR : List V → V)
    (hp : ∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length)
    (hr : ∀ p ∈ P, rL p ∈ R ∧ rR p ∈ R)
    (havoid : ∀ p ∈ P, ∀ x ∈ p, x ∉ R)
    (hdis : (P : Set (List V)).PairwiseDisjoint List.toFinset)
    (hcard : R.card < P.card) :
    ∃ Q ⊆ P, Q.Nonempty ∧ Good (Q.biUnion (fun p ↦ pathEdges (rL p :: (p ++ [rR p])))) := by
  obtain ⟨Q, hsub, hne, l, hl, hlen, he⟩ := exists_root_cycle P R rL rR hp hr havoid hdis hcard
  exact ⟨Q, hsub, hne, Or.inr ⟨l, hl, hlen, he⟩⟩

end EG.RootCycle
