import Submission.Frames

/-! # Realizing a filled frame

Traverse the body in its given order. At every directed edge, emit its initial vertex
and the interior of the matching route (in traversal order), but not its terminal
vertex. Thus adjacent routes share a joint without duplicating it in the cycle word.
-/

namespace E184.Frame

private abbrev Arc := ℕ × ℕ
private def edgeOf (a : Arc) : Edge := s(a.1, a.2)

/-- The oriented edges of `b ++ [z]`, one per vertex of `b`. -/
private def arcsTo (z : ℕ) : List ℕ → List Arc
  | [] => []
  | x :: t => (x, t.headD z) :: arcsTo z t

private def arcs (b : List ℕ) := arcsTo (b.headD 0) b

private theorem arcsTo_fst (z : ℕ) (b : List ℕ) : (arcsTo z b).map Prod.fst = b := by
  induction b <;> simp [arcsTo, *]

private theorem arcsTo_edges (z : ℕ) (b : List ℕ) :
    (arcsTo z b).map edgeOf = wordEdges (b ++ [z]) := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    cases b with
    | nil => rfl
    | cons v t => exact congrArg (s(x,v) :: ·) ih

private theorem arcs_edges (b : List ℕ) :
    (arcs b).map edgeOf = wordEdges (b ++ b.head?.toList) := by
  cases b with
  | nil => rfl
  | cons x t => exact arcsTo_edges x (x :: t)

private def chunk (m : Arc → List ℕ) (a : Arc) := a.1 :: m a
private def segEdges (m : Arc → List ℕ) (a : Arc) := pedges (chunk m a ++ [a.2])

private theorem expandTo_edges (m : Arc → List ℕ) (z : ℕ) (b : List ℕ) :
    pedges ((arcsTo z b).flatMap (chunk m) ++ [z]) = Union ((arcsTo z b).map (segEdges m)) := by
  induction b with
  | nil => rfl
  | cons x b ih =>
    have hj : ∃ t, (arcsTo z b).flatMap (chunk m) ++ [z] = b.headD z :: t := by
      cases b <;> exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := hj
    simp only [arcsTo, List.flatMap_cons, List.map_cons, union_cons, List.append_assoc, ← ih, ht]
    unfold segEdges pedges
    rw [wordEdges_append_joint (chunk m (x, b.headD z)) (b.headD z) t, List.toFinset_append]

private theorem expand_edges (m : Arc → List ℕ) (b : List ℕ) :
    cedges ((arcs b).flatMap (chunk m)) = Union ((arcs b).map (segEdges m)) := by
  cases b with
  | nil => rfl
  | cons x t => exact expandTo_edges m x (x :: t)

private theorem length_le_expand (m : Arc → List ℕ) (as : List Arc) :
    as.length ≤ (as.flatMap (chunk m)).length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, chunk, List.length_cons]
    omega

/-- Expanding simple, mutually disjoint interiors outside the original vertices
preserves simplicity and cannot decrease the length. -/
private theorem cycle_of_expansion {b : List ℕ} (hn : b.Nodup) (hl : 3 ≤ b.length)
    (m : Arc → List ℕ) (hm : ∀ a, (m a).Nodup ∧ (m a).Disjoint b)
    (hd : ∀ a c, edgeOf a ≠ edgeOf c → (m a).Disjoint (m c)) :
    CyclePiece (Union ((arcs b).map (segEdges m))) := by
  have hf : (arcs b).map Prod.fst = b := arcsTo_fst ..
  have hmem {a : Arc} (ha : a ∈ arcs b) : a.1 ∈ b := hf ▸ List.mem_map_of_mem ha
  have hfst : (arcs b).Pairwise (fun a c => a.1 ≠ c.1) :=
    List.pairwise_map.mp (show ((arcs b).map Prod.fst).Nodup by rwa [hf])
  have hedge : (arcs b).Pairwise (fun a c => edgeOf a ≠ edgeOf c) :=
    List.pairwise_map.mp (show ((arcs b).map edgeOf).Nodup by rw [arcs_edges]; exact nodup_wordEdges_close hn hl)
  refine ⟨(arcs b).flatMap (chunk m), List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_, (expand_edges m b).symm⟩
  · exact fun a ha => List.nodup_cons.mpr ⟨fun h => (hm a).2 h (hmem ha), (hm a).1⟩
  · apply (hfst.and hedge).imp_of_mem
    intro a c ha hc h
    change (a.1 :: m a).Disjoint (c.1 :: m c)
    rw [List.disjoint_cons_left, List.mem_cons, not_or, List.disjoint_cons_right]
    exact ⟨⟨h.1, fun h' => (hm c).2 h' (hmem ha)⟩, fun h' => (hm a).2 h' (hmem hc), hd a c h.2⟩
  · have he : (arcs b).length = b.length := by simpa using congrArg List.length hf
    exact hl.trans (he ▸ length_le_expand m (arcs b))

private abbrev Request := Hole × List ℕ
private def key (r : Request) := r.1.edge
private def middle (r : Request) := r.2.tail.dropLast
private def oriented (a : Arc) (r : Request) :=
  if a.1 = r.1.x then middle r else (middle r).reverse

private theorem mem_oriented {a : Arc} {r : Request} {z : ℕ} :
    z ∈ oriented a r ↔ z ∈ middle r := by unfold oriented; split <;> simp

private theorem nodup_oriented {a : Arc} {r : Request} :
    (oriented a r).Nodup ↔ (middle r).Nodup := by unfold oriented; split <;> simp

private theorem path_shape {p : List ℕ} {x y : ℕ} (hn : x ≠ y)
    (hh : p.head? = some x) (ht : p.getLast? = some y) :
    (x :: p.tail.dropLast) ++ [y] = p := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
  cases t with
  | nil => exact (hn (by simpa using ht)).elim
  | cons v t => exact congrArg (x :: ·) (List.dropLast_append_getLast? (l := v :: t) y ht)

private structure Described (b : List ℕ) (r : Request) : Prop where
  shape : (r.1.x :: middle r) ++ [r.1.y] = r.2
  nodup : (middle r).Nodup
  outside : (middle r).Disjoint b

private theorem describe {f : Frame} {ps : List (List ℕ)} (hv : f.Valid) (hp : f.Filled ps)
    {r : Request} (hr : r ∈ f.holes.zip ps) : Described f.body r := by
  obtain ⟨hn, hh, ht, ho⟩ := List.forall₂_zip hp.1 hr
  have hxy := (hv.2.2.2 r.1 (List.of_mem_zip hr).1).2.1
  have hs : (r.1.x :: middle r) ++ [r.1.y] = r.2 := path_shape hxy hh ht
  have hn' : (r.1.x :: (middle r ++ [r.1.y])).Nodup := by
    change ((r.1.x :: middle r) ++ [r.1.y]).Nodup
    rwa [hs]
  have hmid := List.nodup_append'.mp hn'.of_cons
  refine ⟨hs, hmid.1, ?_⟩
  intro z hz
  exact ho z (hs ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hz))
    (fun h => hn'.notMem (h ▸ List.mem_append_left _ hz))
    (fun h => hmid.2.2 hz (by simp [h]))

private theorem edges_oriented {a : Arc} {r : Request} {b : List ℕ}
    (hr : Described b r) (he : key r = edgeOf a) :
    pedges ((a.1 :: oriented a r) ++ [a.2]) = pedges r.2 := by
  have h : (r.1.x = a.1 ∧ r.1.y = a.2) ∨ (r.1.x = a.2 ∧ r.1.y = a.1) := Sym2.eq_iff.mp he
  unfold oriented
  split
  · next hx =>
    have hy : a.2 = r.1.y := by rcases h with h | h <;> grind
    rw [hx, hy, hr.shape]
  · next hx =>
    obtain ⟨hy, hx'⟩ := h.resolve_left (fun h => hx h.1.symm)
    calc pedges _ = pedges (((r.1.x :: middle r) ++ [r.1.y]).reverse) := by simp [hx', hy]
         _ = pedges r.2 := by rw [hr.shape, pedges_reverse]

/-- Look up a route by its unordered edge, then traverse its interior in the
orientation prescribed by the body. An unmatched edge has empty interior. -/
private noncomputable def inserts (rs : List Request) (a : Arc) : List ℕ :=
  open scoped Classical in
  if h : ∃ r ∈ rs, key r = edgeOf a then oriented a h.choose else []

private theorem inserts_miss {rs : List Request} {a : Arc} (h : edgeOf a ∉ rs.map key) :
    inserts rs a = [] := dif_neg (fun w => h (List.mem_map.mpr w))

private theorem inserts_hit {rs : List Request} (hu : (rs.map key).Nodup)
    {r : Request} {a : Arc} (hr : r ∈ rs) (he : key r = edgeOf a) :
    inserts rs a = oriented a r := by
  have h : ∃ r ∈ rs, key r = edgeOf a := ⟨r, hr, he⟩
  rw [inserts, dif_pos h]
  exact congrArg (oriented a) (List.inj_on_of_nodup_map hu h.choose_spec.1 hr (h.choose_spec.2.trans he.symm))

private theorem mem_inserts {rs : List Request} {a : Arc} {z : ℕ} (hz : z ∈ inserts rs a) :
    ∃ r ∈ rs, key r = edgeOf a ∧ z ∈ middle r := by
  unfold inserts at hz
  split at hz
  · next h => exact ⟨_, h.choose_spec.1, h.choose_spec.2, mem_oriented.mp hz⟩
  · contradiction

private theorem inserts_good {rs : List Request} {b : List ℕ} (hs : ∀ r ∈ rs, Described b r)
    (a : Arc) : (inserts rs a).Nodup ∧ (inserts rs a).Disjoint b := by
  constructor
  · unfold inserts
    split
    · next h => exact nodup_oriented.mpr (hs _ h.choose_spec.1).nodup
    · exact List.nodup_nil
  · intro z hz
    obtain ⟨r, hr, _, hm⟩ := mem_inserts hz
    exact (hs r hr).outside hm

private theorem inserts_disjoint {rs : List Request} (hd : (rs.map middle).Pairwise List.Disjoint)
    (a c : Arc) (hac : edgeOf a ≠ edgeOf c) : (inserts rs a).Disjoint (inserts rs c) := by
  have : Std.Symm (fun r s : Request => (middle r).Disjoint (middle s)) := ⟨fun _ _ h => h.symm⟩
  intro z hz hz'
  obtain ⟨r, hr, he, hm⟩ := mem_inserts hz
  obtain ⟨s, hs, he', hm'⟩ := mem_inserts hz'
  have hrs : r ≠ s := fun h => hac (he.symm.trans ((congrArg key h).trans he'))
  exact (List.pairwise_map.mp hd).forall hr hs hrs hm hm'

private theorem mem_union_map {α : Type*} {l : List α} {g : α → Edges} {q : Edge} :
    q ∈ Union (l.map g) ↔ ∃ i ∈ l, q ∈ g i := by simp

/-- By uniqueness of request keys, each matched edge contributes exactly the edge
set of its route. Conversely, every request is matched somewhere on the body. -/
private theorem union_inserts {as : List Arc} {rs : List Request} {b : List ℕ}
    (hu : (rs.map key).Nodup) (hs : ∀ r ∈ rs, Described b r)
    (hsub : ∀ r ∈ rs, key r ∈ as.map edgeOf) :
    Union (as.map (segEdges (inserts rs))) =
      ((as.map edgeOf).toFinset \ (rs.map key).toFinset) ∪ Union (rs.map (fun r => pedges r.2)) := by
  classical
  have hit {a r} (hr : r ∈ rs) (he : key r = edgeOf a) : segEdges (inserts rs) a = pedges r.2 := by
    rw [segEdges, chunk, inserts_hit hu hr he]
    exact edges_oriented (hs r hr) he
  have miss {a} (hn : edgeOf a ∉ rs.map key) : segEdges (inserts rs) a = {edgeOf a} := by
    simp [segEdges, chunk, inserts_miss hn, edgeOf]
  ext q
  simp only [mem_union_map, Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨a, ha, hq⟩
    by_cases hk : edgeOf a ∈ rs.map key
    · obtain ⟨r, hr, he⟩ := List.mem_map.mp hk
      exact Or.inr ⟨r, hr, hit hr he ▸ hq⟩
    · have eq : q = edgeOf a := Finset.mem_singleton.mp (miss hk ▸ hq)
      subst q
      exact Or.inl ⟨List.mem_map_of_mem ha, hk⟩
  · rintro (⟨hq, hk⟩ | ⟨r, hr, hq⟩)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact ⟨a, ha, by rw [miss hk]; simp⟩
    · obtain ⟨a, ha, he⟩ := List.mem_map.mp (hsub r hr)
      exact ⟨a, ha, by rwa [hit hr he.symm]⟩

private theorem cycle_of_filled {f : Frame} {ps : List (List ℕ)} (hv : f.Valid) (hp : f.Filled ps)
    (hl : 3 ≤ f.body.length) : CyclePiece (f.fixed ∪ Union (ps.map pedges)) := by
  let rs := f.holes.zip ps
  have hf : rs.map Prod.fst = f.holes := List.map_fst_zip hp.1.length_eq.le
  have hp' : rs.map Prod.snd = ps := List.map_snd_zip hp.1.length_eq.ge
  have hk : rs.map key = f.holes.map Hole.edge :=
    List.map_map.symm.trans (congrArg (List.map Hole.edge) hf)
  have he : rs.map (fun r => pedges r.2) = ps.map pedges :=
    (List.map_map (f := Prod.snd) (g := pedges)).symm.trans (congrArg (List.map pedges) hp')
  have hm : rs.map middle = ps.map (fun p => p.tail.dropLast) :=
    (List.map_map (f := Prod.snd) (g := fun p : List ℕ => p.tail.dropLast)).symm.trans
      (congrArg (List.map (fun p : List ℕ => p.tail.dropLast)) hp')
  have hbody : ((arcs f.body).map edgeOf).toFinset = cedges f.body :=
    congrArg List.toFinset (arcs_edges f.body)
  have hsub (r : Request) (hr : r ∈ rs) : key r ∈ (arcs f.body).map edgeOf := by
    rw [← List.mem_toFinset, hbody]
    exact (hv.2.2.2 r.1 (List.of_mem_zip hr).1).1
  have hs (r : Request) (hr : r ∈ rs) : Described f.body r := describe hv hp hr
  have hu := union_inserts (rs := rs) (hk ▸ hv.2.2.1) hs hsub
  rw [hbody, hk, he] at hu
  exact hu ▸ cycle_of_expansion hv.1 hl (inserts rs) (inserts_good hs) (inserts_disjoint (hm ▸ hp.2))

/-- Replacing every hole of a valid frame with its filled path yields a single
piece: a simple cycle, or the original single edge of a two-vertex frame. -/
theorem piece_of_filled {f : Frame} {ps : List (List ℕ)} (hv : f.Valid) (hp : f.Filled ps) :
    Piece (f.fixed ∪ Union (ps.map pedges)) := by
  rcases hv.2.1 with hl | ⟨hl, h0⟩
  · exact Or.inl (cycle_of_filled hv hp hl)
  · obtain ⟨x, y, hb⟩ := List.length_eq_two.mp hl
    have hn : [x, y].Nodup := hb ▸ hv.1
    have hh := hp.1
    rw [h0] at hh
    have hnil := List.forall₂_nil_left_iff.mp hh
    refine Or.inr ⟨x, y, by simpa using hn, ?_⟩
    simp [fixed, h0, hnil, hb, cedges, Sym2.eq_swap (a := y) (b := x)]

end E184.Frame
