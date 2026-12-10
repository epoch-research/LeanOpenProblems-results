import Submission.Frames

/-! # Simultaneous routing of the holes of a list of frames

The forbidden vertices consist of a global set of saturated vertices and a local set
for the current frame. Already used edges, in contrast, are forbidden globally even
at the endpoints of the new path. No disjointness of routing domains is required.
-/

namespace E184

/-- Double-count incidences between saturated vertices and used edges. This bound
also works when the edge finset is not assumed to be a graph on `V`. -/
theorem saturated_card_mul_le (V : Nodes) (used : Edges) (cap : ℕ) :
    (V.filter (fun z => cap ≤ (nbrs V used z).card)).card * cap ≤ used.card * 2 := by
  apply Finset.card_mul_le_card_mul (fun (z : ℕ) (q : Edge) => z ∈ q)
  · intro z hz
    refine (Finset.mem_filter.mp hz).2.trans ?_
    apply Finset.card_le_card_of_injOn (fun y => s(z,y))
    · intro y hy
      exact (Finset.mem_bipartiteAbove _).mpr ⟨(mem_nbrs.mp hy).2, Sym2.mem_mk_left z y⟩
    · intro a _ b _ hab
      exact Sym2.congr_right.mp hab
  · intro q _
    calc
      _ ≤ q.toFinset.card := Finset.card_le_card (fun _ h =>
        Sym2.mem_toFinset.mpr ((Finset.mem_bipartiteBelow _).mp h).2)
      _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide

private theorem nbrs_join (V : Nodes) (a b : Edges) (z : ℕ) :
    nbrs V (a ∪ b) z = nbrs V a z ∪ nbrs V b z := by
  ext; simp [and_or_left]

private theorem no_nbrs_of_not_mem {p : List ℕ} {z : ℕ} (hz : z ∉ p) (V : Nodes) :
    nbrs V (pedges p) z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  exact hz (mem_of_mem_wordEdges (List.mem_toFinset.mp (mem_nbrs.mp hy).2) (Sym2.mem_mk_left z y))

private theorem card_nbrs_single_edge (V : Nodes) (q : Edge) (z : ℕ) :
    (nbrs V {q} z).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  exact Sym2.congr_right.mp ((Finset.mem_singleton.mp (mem_nbrs.mp ha).2).trans
    (Finset.mem_singleton.mp (mem_nbrs.mp hb).2).symm)

private theorem card_nbrs_path_head (V : Nodes) {p : List ℕ} {x : ℕ} (hn : p.Nodup)
    (hh : p.head? = some x) : (nbrs V (pedges p) x).card ≤ 1 := by
  obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hh
  cases p with
  | nil => simp [nbrs]
  | cons y p =>
    rw [pedges_cons_cons, ← Finset.singleton_union, nbrs_join, no_nbrs_of_not_mem hn.notMem,
      Finset.union_empty]
    apply card_nbrs_single_edge

private theorem card_nbrs_path_last (V : Nodes) {p : List ℕ} {y : ℕ} (hn : p.Nodup)
    (ht : p.getLast? = some y) : (nbrs V (pedges p) y).card ≤ 1 := by
  simpa using card_nbrs_path_head V (p := p.reverse) (by simpa using hn) (by simpa using ht)

/-- Each vertex of a simple path contributes at most two neighbors. -/
theorem card_nbrs_pedges_le_two (V : Nodes) {p : List ℕ} (hn : p.Nodup) (z : ℕ) :
    (nbrs V (pedges p) z).card ≤ 2 := by
  induction p with
  | nil => simp [nbrs]
  | cons a p ih =>
    cases p with
    | nil => simp [nbrs]
    | cons b p =>
      by_cases ha : z = a
      · subst z; exact (card_nbrs_path_head V hn rfl).trans (by decide)
      rw [pedges_cons_cons, ← Finset.singleton_union, nbrs_join]
      by_cases hb : z = b
      · subst z
        exact (Finset.card_union_le ..).trans (Nat.add_le_add (card_nbrs_single_edge ..)
          (card_nbrs_path_head V hn.of_cons rfl))
      · have h : nbrs V {s(a,b)} z = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro w hw
          exact (Sym2.eq_iff.mp (Finset.mem_singleton.mp (mem_nbrs.mp hw).2)).elim
            (fun e => ha e.1) (fun e => hb e.1)
        rw [h, Finset.empty_union]
        exact ih hn.of_cons

private abbrev middle (p : List ℕ) := p.tail.dropLast

private theorem mem_of_mem_middle {p : List ℕ} {z : ℕ} (hz : z ∈ middle p) : z ∈ p :=
  List.mem_of_mem_tail (List.mem_of_mem_dropLast hz)

private theorem middle_ne_tips {p : List ℕ} {x y z : ℕ} (hn : p.Nodup)
    (hh : p.head? = some x) (ht : p.getLast? = some y) (hz : z ∈ middle p) : z ≠ x ∧ z ≠ y := by
  constructor
  · obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp hh
    exact fun h => hn.notMem (h ▸ List.mem_of_mem_dropLast hz)
  · have hdrop : z ∈ p.dropLast := List.mem_of_mem_tail (List.tail_dropLast.symm ▸ hz)
    have hlast := List.dropLast_append_getLast? (l := p) y ht
    exact fun h => (List.nodup_append'.mp (hlast.symm ▸ hn)).2.2 hdrop (by simp [h])

/-- The resource invariant for the edge tiles of the completed requests `done`.
In particular a saturated vertex can continue to be charged *only* at tips. -/
private structure Routed (V : Nodes) (bank : Edges) (d cap : ℕ)
    (done : List Hole) (es : List Edges) : Prop where
  disjoint : es.Pairwise Disjoint
  subset : Union es ⊆ bank
  weight : (Union es).card ≤ done.length * d
  degree : ∀ z ∈ V, (nbrs V (Union es) z).card ≤ cap + 1 + (done.flatMap Hole.tips).count z

private theorem Routed.nil (V : Nodes) (bank : Edges) (d cap : ℕ) :
    Routed V bank d cap [] [] := ⟨.nil, Finset.empty_subset _, by simp, by simp [nbrs]⟩

private theorem Routed.cons {V : Nodes} {bank : Edges} {d cap : ℕ}
    {j : Hole} {done : List Hole} {es : List Edges} (h : Routed V bank d cap done es)
    {p : List ℕ} (hn : p.Nodup) (hh : p.head? = some j.x) (ht : p.getLast? = some j.y)
    (hl : p.length ≤ d + 1) (he : pedges p ⊆ bank \ Union es)
    (hfresh : ∀ z ∈ p, z ≠ j.x → z ≠ j.y → z ∉ V.filter (fun w => cap ≤ (nbrs V (Union es) w).card)) :
    Routed V bank d cap (j :: done) (pedges p :: es) := by
  have hd : Disjoint (pedges p) (Union es) := Finset.disjoint_left.mpr fun _ hq => (Finset.mem_sdiff.mp (he hq)).2
  refine ⟨List.pairwise_cons.mpr ⟨disjoint_union_iff.mp hd, h.disjoint⟩,
    Finset.union_subset (he.trans Finset.sdiff_subset) h.subset, ?_, ?_⟩
  · have hc : (pedges p).card ≤ d := by rw [pedges_card_of_nodup hn]; omega
    simpa only [union_cons, List.length_cons, Nat.succ_mul, Nat.add_comm d] using
      (Finset.card_union_le (pedges p) (Union es)).trans (Nat.add_le_add hc h.weight)
  · intro z hz
    rw [union_cons, nbrs_join, List.flatMap_cons, List.count_append]
    have hsum := Finset.card_union_le (nbrs V (pedges p) z) (nbrs V (Union es) z)
    have hold := h.degree z hz
    by_cases htip : z ∈ j.tips
    · have hpos := List.count_pos_iff.mpr htip
      have h1 : (nbrs V (pedges p) z).card ≤ 1 := by
        rcases (show z = j.x ∨ z = j.y by simpa [Hole.tips] using htip) with hx | hy
        · exact hx ▸ card_nbrs_path_head V hn hh
        · exact hy ▸ card_nbrs_path_last V hn ht
      omega
    · by_cases hs : cap ≤ (nbrs V (Union es) z).card
      · have hxy : z ≠ j.x ∧ z ≠ j.y := by simpa [Hole.tips, not_or] using htip
        have hzero := no_nbrs_of_not_mem (fun hzp => hfresh z hzp hxy.1 hxy.2 (Finset.mem_filter.mpr ⟨hz, hs⟩)) V
        rw [hzero, Finset.empty_union]
        omega
      · have htwo := card_nbrs_pedges_le_two V hn z
        omega

/-- Size and endpoint-load bounds are inherited by sublists of the request list. -/
private structure Within (M L : ℕ) (js : List Hole) : Prop where
  size : js.length ≤ M
  load : ∀ z, (js.flatMap Hole.tips).count z ≤ L

private theorem Within.mono {M L : ℕ} {js ks : List Hole} (h : Within M L ks) (s : js.Sublist ks) :
    Within M L js := ⟨s.length_le.trans h.size, fun z => ((s.flatMap Hole.tips).count_le z).trans (h.load z)⟩

private structure Budget (M d cap L t b : ℕ) : Prop where
  pos : 0 < cap
  local_le : b ≤ t
  incidence : M * d * 2 ≤ (t - b) * cap
  degree : cap + 1 + L ≤ t

private abbrev Fits (f : Frame) (j : Hole) (p : List ℕ) : Prop :=
  p.Nodup ∧ p.head? = some j.x ∧ p.getLast? = some j.y ∧
  ∀ z ∈ p, z ≠ j.x → z ≠ j.y → z ∉ f.body

/-- Bounds on the actual path chosen for this occurrence, not just on an
unspecified witness to `ShortLink`. -/
def Hole.PathBounds (j : Hole) (d : ℕ) (p : List ℕ) : Prop :=
  p.length ≤ d + 1 ∧ p.toFinset ⊆ insert j.x (insert j.y j.allow)

/-- A single step of the greedy routing. `extra` holds the vertices used earlier
within this frame, and is discarded when starting another frame. -/
private theorem route_step {V : Nodes} {bank : Edges} {M d cap L t b : ℕ}
    (budget : Budget M d cap L t b) {j : Hole} {f : Frame} {done : List Hole} {es : List Edges}
    (h : Routed V bank d cap done es) (within : Within M L done)
    (hx : j.x ∈ j.dom) (hy : j.y ∈ j.dom) (hdom : j.dom ⊆ V) (cert : Routes j.dom bank j.allow t d)
    (extra : Nodes) (localSize : (j.allow ∩ f.body.toFinset).card + extra.card ≤ b) :
    ∃ p, Fits f j p ∧ j.PathBounds d p ∧ (∀ z ∈ middle p, z ∉ extra) ∧
      Routed V bank d cap (j :: done) (pedges p :: es) := by
  let sat := V.filter (fun z => cap ≤ (nbrs V (Union es) z).card)
  let anchors := j.allow ∩ f.body.toFinset
  let ban := (anchors ∪ extra) ∪ sat
  have hsat : sat.card ≤ t - b := by
    apply Nat.le_of_mul_le_mul_right _ budget.pos
    calc sat.card * cap ≤ (Union es).card * 2 := saturated_card_mul_le ..
         _ ≤ M * d * 2 := Nat.mul_le_mul_right _ (h.weight.trans (Nat.mul_le_mul_right _ within.size))
         _ ≤ _ := budget.incidence
  have hban : ban.card ≤ t := by
    have h₁ := Finset.card_union_le anchors extra
    have h₂ := Finset.card_union_le (anchors ∪ extra) sat
    change anchors.card + extra.card ≤ b at localSize
    change ((anchors ∪ extra) ∪ sat).card ≤ t
    have := budget.local_le
    omega
  have hgone (z) (hz : z ∈ j.dom) : (nbrs j.dom (Union es) z).card ≤ t := by
    have hsub := Finset.card_le_card (nbrs_mono (x := z) (e := Union es) hdom (Finset.Subset.refl _))
    exact hsub.trans ((h.degree z (hdom hz)).trans ((Nat.add_le_add_left (within.load z) _).trans budget.degree))
  obtain ⟨p, hn, hh, ht, hl, hp, he⟩ := cert hx hy ban hban (Union es) hgone
  have clean (z) (hz : z ∈ p) (h₁ : z ≠ j.x) (h₂ : z ≠ j.y) : z ∈ j.allow ∧ z ∉ ban := by
    have hz' := hp (List.mem_toFinset.mpr hz)
    exact Finset.mem_sdiff.mp ((Finset.mem_insert.mp ((Finset.mem_insert.mp hz').resolve_left h₁)).resolve_left h₂)
  have hpath : j.PathBounds d p := ⟨hl, hp.trans (Finset.insert_subset_insert _
    (Finset.insert_subset_insert _ Finset.sdiff_subset))⟩
  refine ⟨p, ⟨hn, hh, ht, ?_⟩, hpath, ?_, h.cons hn hh ht hl he ?_⟩
  · intro z hz h₁ h₂ hzb
    obtain ⟨ha, hf⟩ := clean z hz h₁ h₂
    exact hf (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, List.mem_toFinset.mpr hzb⟩)))
  · intro z hz hze
    obtain ⟨h₁, h₂⟩ := middle_ne_tips hn hh ht hz
    exact (clean z (mem_of_mem_middle hz) h₁ h₂).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hze))
  · intro z hz h₁ h₂ hzs
    exact (clean z hz h₁ h₂).2 (Finset.mem_union_right _ hzs)

private def Available (V : Nodes) (bank : Edges) (d t b : ℕ) (f : Frame) : Prop :=
  ∀ j ∈ f.holes, j.x ∈ j.dom ∧ j.y ∈ j.dom ∧ j.dom ⊆ V ∧ Routes j.dom bank j.allow t d ∧
    (j.allow ∩ f.body.toFinset).card + f.holes.length * (d + 1) ≤ b

/-- Route a sublist of holes on top of the edge tiles for other frames. The total
length of the paths chosen *in this frame* bounds the next local exclusion set. -/
private theorem route_holes {V : Nodes} {bank : Edges} {M d cap L t b : ℕ}
    (budget : Budget M d cap L t b) {f : Frame} (ready : Available V bank d t b f)
    {done : List Hole} {es : List Edges} (old : Routed V bank d cap done es)
    (js : List Hole) (sub : js.Sublist f.holes) (lim : Within M L (js ++ done)) :
    ∃ ps : List (List ℕ), List.Forall₂ (Fits f) js ps ∧ (ps.map middle).Pairwise List.Disjoint ∧
      List.Forall₂ (fun j p => j.PathBounds d p) js ps ∧ ps.flatten.length ≤ js.length * (d + 1) ∧
      Routed V bank d cap (js ++ done) (ps.map pedges ++ es) := by
  induction js with
  | nil => exact ⟨[], .nil, .nil, .nil, by simp, old⟩
  | cons j js ih =>
    have st := List.sublist_cons_self j js
    have ss := st.trans sub
    have slim := lim.mono (st.append_right done)
    obtain ⟨ps, fits, sep, bounds, size, state⟩ := ih ss slim
    obtain ⟨hx, hy, hdom, cert, hlocal⟩ := ready j (sub.subset List.mem_cons_self)
    have hsize := ps.flatten.toFinset_card_le.trans (size.trans (Nat.mul_le_mul_right _ ss.length_le))
    obtain ⟨p, hp, hb, clean, state'⟩ := route_step budget state slim hx hy hdom cert
      ps.flatten.toFinset ((Nat.add_le_add_left hsize _).trans hlocal)
    refine ⟨p :: ps, .cons hp fits, List.pairwise_cons.mpr ⟨?_, sep⟩, .cons hb bounds, ?_, state'⟩
    · intro m hm z hz hzm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      exact clean z hz (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨q, hq, mem_of_mem_middle hzm⟩))
    · rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ (d + 1)]
      exact Nat.add_le_add hb.1 size

/-- Routing the tail first makes both lists in each `Forall₂` remain in the
original request order, including when the *same* frame occurs several times. -/
private theorem route_families {V : Nodes} {bank : Edges} {M d cap L t b : ℕ}
    (budget : Budget M d cap L t b) (fs : List Frame) (ready : ∀ f ∈ fs, Available V bank d t b f)
    (lim : Within M L (fs.flatMap Frame.holes)) :
    ∃ pss : List (List (List ℕ)), List.Forall₂ (fun f ps => f.Filled ps ∧
      List.Forall₂ (fun j p => j.PathBounds d p) f.holes ps) fs pss ∧
      Routed V bank d cap (fs.flatMap Frame.holes) (pss.flatMap (List.map pedges)) := by
  induction fs with
  | nil => exact ⟨[], .nil, Routed.nil ..⟩
  | cons f fs ih =>
    have slim := lim.mono (List.sublist_append_right f.holes (fs.flatMap Frame.holes))
    obtain ⟨pss, filled, state⟩ := ih (fun g hg => ready g (List.mem_cons_of_mem _ hg)) slim
    obtain ⟨ps, fits, sep, bounds, _, state'⟩ := route_holes budget (ready f List.mem_cons_self)
      state f.holes (.refl _) lim
    exact ⟨ps :: pss, .cons ⟨⟨fits, sep⟩, bounds⟩ filled, state'⟩

/-- Simultaneous routing, with the sharper incidence budget `2 * M * d`.
The output retains the pointwise endpoint charge, the total edge count, and
the length and allowed vertices of the path actually used for each request. -/
theorem routeFrames_sharp {V : Nodes} {bank : Edges} {fs : List Frame} {t d b cap L : ℕ}
    (valid : ∀ f ∈ fs, f.Valid)
    (dom : ∀ f ∈ fs, ∀ j ∈ f.holes, j.dom ⊆ V)
    (routes : ∀ f ∈ fs, ∀ j ∈ f.holes, Routes j.dom bank j.allow t d)
    (localSize : ∀ f ∈ fs, ∀ j ∈ f.holes,
      (j.allow ∩ f.body.toFinset).card + f.holes.length * (d + 1) ≤ b)
    (load : ∀ z, FramesLoad fs z ≤ L) (hcap : 1 ≤ cap) (hb : b ≤ t)
    (hinc : 2 * (fs.flatMap Frame.holes).length * d ≤ cap * (t - b)) (hdeg : cap + 1 + L ≤ t) :
    ∃ used ⊆ bank, used.card ≤ (fs.flatMap Frame.holes).length * d ∧
      (∀ z ∈ V, (nbrs V used z).card ≤ cap + 1 + FramesLoad fs z) ∧
      ∃ pss : List (List (List ℕ)), List.Forall₂ (fun f ps => f.Filled ps ∧
        List.Forall₂ (fun j p => j.PathBounds d p) f.holes ps) fs pss ∧
        Tiles (pss.flatMap (List.map pedges)) used := by
  have budget : Budget (fs.flatMap Frame.holes).length d cap L t b :=
    ⟨hcap, hb, by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hinc, hdeg⟩
  have ready (f) (hf : f ∈ fs) : Available V bank d t b f := by
    intro j hj
    obtain ⟨_, _, hx, hy, _⟩ := (valid f hf).2.2.2 j hj
    exact ⟨hx, hy, dom f hf j hj, routes f hf j hj, localSize f hf j hj⟩
  obtain ⟨pss, filled, state⟩ := route_families budget fs ready ⟨le_rfl, load⟩
  exact ⟨_, state.subset, state.weight, state.degree, pss, filled, state.disjoint, rfl⟩

/-- Route every requested hole from a common edge bank, with uniform ban and
degree budgets. `Frame.Valid` includes `j.allow ⊆ j.dom`. The edge tiles are
globally disjoint; the interior-vertex disjointness required by `Filled` is
local to each individual frame occurrence. -/
theorem routeFrames {V : Nodes} {bank : Edges} {fs : List Frame} {t d b cap L : ℕ}
    (valid : ∀ f ∈ fs, f.Valid)
    (dom : ∀ f ∈ fs, ∀ j ∈ f.holes, j.dom ⊆ V)
    (routes : ∀ f ∈ fs, ∀ j ∈ f.holes, Routes j.dom bank j.allow t d)
    (localSize : ∀ f ∈ fs, ∀ j ∈ f.holes,
      (j.allow ∩ f.body.toFinset).card + f.holes.length * (d + 1) ≤ b)
    (load : ∀ z, FramesLoad fs z ≤ L) (hcap : 1 ≤ cap) (hb : b ≤ t)
    (hinc : 4 * (fs.flatMap Frame.holes).length * (d + 1) ≤ cap * (t - b)) (hdeg : cap + 2 + L ≤ t) :
    ∃ used ⊆ bank, (∀ z ∈ V, (nbrs V used z).card ≤ cap + 2 + L) ∧
      ∃ pss : List (List (List ℕ)), List.Forall₂ Frame.Filled fs pss ∧
        Tiles (pss.flatMap (List.map pedges)) used := by
  have hi := (Nat.mul_le_mul (Nat.mul_le_mul_right (fs.flatMap Frame.holes).length (by decide : 2 ≤ 4))
    (Nat.le_succ d)).trans hinc
  obtain ⟨used, hsub, _, hdegree, pss, hps, tiles⟩ :=
    routeFrames_sharp valid dom routes localSize load hcap hb hi (by omega)
  refine ⟨used, hsub, ?_, pss, hps.imp (fun _ _ h => h.1), tiles⟩
  intro z hz
  have := hdegree z hz
  have := load z
  omega

end E184
