import Submission.RoutesDefs

/-! Closing the base paths with edge-disjoint routes through the bridges and reservoir. -/
namespace EG
namespace CloseRoutesAux

open Finset

private def bridgeSet (B : Bridges) (p : List ℕ) : ES := ((B p).map unor).toFinset

private def spokeSet (B : Bridges) (mid : Req → ℕ) (p : List ℕ) : ES :=
  (range (legs B p).length).biUnion fun i => spokes (leg B (p,i)) (mid (p,i))

private abbrev routeSet (B : Bridges) (mid : Req → ℕ) (p : List ℕ) : ES :=
  bridgeSet B p ∪ spokeSet B mid p

private theorem request_mem {P : Finset (List ℕ)} {B : Bridges} {p : List ℕ} {i : ℕ}
    (hp : p ∈ P) (hi : i < (legs B p).length) : (p,i) ∈ requests P B :=
  mem_biUnion.mpr ⟨p, hp, mem_image_of_mem (fun j => (p,j)) (mem_range.mpr hi)⟩

private theorem pe_cons_cons (x y : ℕ) (l : List ℕ) :
    pe (x :: y :: l) = insert (ed x y) (pe (y :: l)) := List.toFinset_cons

/-- Only the two terminals of the route may lie in the base vertex set. -/
private abbrev Allowed (A : VS) (s t z : ℕ) := z ∉ A ∨ z = s ∨ z = t

/-- Use just edges of `D`, and forbid any single step between base vertices. -/
private def routeGraph (D : ES) (A : VS) (s t : ℕ) : SimpleGraph ℕ where
  Adj x y := ed x y ∈ D ∧ x ≠ y ∧ Allowed A s t x ∧ Allowed A s t y ∧ (x ∉ A ∨ y ∉ A)
  symm := ⟨fun x y ⟨he, hn, hx, hy, ho⟩ =>
    ⟨ed_comm x y ▸ he, hn.symm, hy, hx, ho.symm⟩⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

/-- Stitch together the gap walks and the intervening single bridge edges. -/
private theorem stitch {G : SimpleGraph ℕ} {V : ℕ → Prop} {x y : ℕ} (bs : List Edge)
    (hx : V x) (hy : V y)
    (hb : ∀ b ∈ bs, V b.1 ∧ V b.2 ∧ G.Adj b.1 b.2)
    (hg : ∀ d ∈ gaps x y bs, V d.1 → V d.2 → G.Reachable d.1 d.2) : G.Reachable x y := by
  induction bs generalizing x with
  | nil => exact hg (x,y) (List.mem_singleton_self _) hx hy
  | cons b bs ih =>
    obtain ⟨h₁, h₂, ha⟩ := hb b (List.mem_cons_self ..)
    have hfirst := hg (x,b.1) (List.mem_cons_self ..) hx h₁
    exact hfirst.trans (ha.reachable.trans (ih h₂
      (fun a hm => hb a (List.mem_cons_of_mem _ hm))
      (fun d hm => hg d (List.mem_cons_of_mem _ hm))))

/-- Each nonloop gap is reachable in the restricted graph via its own assigned
midpoint. A loop gap uses the empty walk, not a pair of repeated spokes. -/
private theorem route_reachable {E F : ES} {T U M A : VS} {P : Finset (List ℕ)} {c : ℕ → ℕ}
    (hon : On E T) (hAU : A ⊆ U) (hd : Disjoint U M) (hF : F ⊆ ind E (U \ A))
    (sk : Skeleton P F c) (lk : Links P sk.B E M) {p : List ℕ} (hp : p ∈ P) :
    (routeGraph (routeSet sk.B lk.mid p) A p.head! p.getLast!).Reachable p.head! p.getLast! := by
  let G := routeGraph (routeSet sk.B lk.mid p) A p.head! p.getLast!
  have hOn : On F (U \ A) := by
    intro e he
    obtain ⟨hE,hv⟩ := mem_filter.mp (hF he)
    exact ⟨(hon e hE).1, hv⟩
  apply stitch (G := G) (V := Allowed A p.head! p.getLast!) (sk.B p)
      (.inr (.inl rfl)) (.inr (.inr rfl))
  · intro b hb
    obtain ⟨hne,h₁,h₂⟩ := hOn.ed (sk.valid p hp b hb)
    have h₁' := (mem_sdiff.mp h₁).2
    have h₂' := (mem_sdiff.mp h₂).2
    have he : unor b ∈ bridgeSet sk.B p := List.mem_toFinset.mpr (List.mem_map_of_mem hb)
    exact ⟨.inl h₁', .inl h₂', mem_union_left _ he, hne, .inl h₁', .inl h₂', .inl h₁'⟩
  · intro d hgap h₁ h₂
    by_cases hloop : d.1 = d.2
    · rw [hloop]
    obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem (show d ∈ legs sk.B p from hgap)
    let r : Req := (p,i)
    have hl : leg sk.B r = d := (getElem!_pos (legs sk.B p) i hi).trans hdi
    have hmid := lk.valid r (request_mem hp hi)
    rw [hl] at hmid
    obtain ⟨hm,hx,hy⟩ := hmid hloop
    have hmA : lk.mid r ∉ A := fun h => disjoint_left.mp hd (hAU h) hm
    have incl : spokes d (lk.mid r) ⊆ routeSet sk.B lk.mid p := by
      intro e he
      apply mem_union_right
      exact mem_biUnion.mpr ⟨i, mem_range.mpr hi, hl.symm ▸ he⟩
    rw [spokes, if_neg hloop] at incl
    have left : G.Adj d.1 (lk.mid r) :=
      ⟨incl (mem_insert_self ..), (hon.ed hx).1, h₁, .inl hmA, .inr hmA⟩
    have right : G.Adj (lk.mid r) d.2 :=
      ⟨incl (mem_insert_of_mem (mem_singleton_self _)), (hon.ed hy).1, .inl hmA, h₂, .inl hmA⟩
    exact left.reachable.trans right.reachable

private theorem walk_spec {D : ES} {A : VS} {s t u v : ℕ} (w : (routeGraph D A s t).Walk u v)
    (hu : Allowed A s t u) : pe w.support ⊆ D ∧ ∀ z ∈ w.support, Allowed A s t z := by
  induction w with
  | nil => exact ⟨by simp [pe, pel], by simpa using hu⟩
  | @cons x y z h w ih =>
    obtain ⟨he,hv⟩ := ih h.2.2.2.1
    refine ⟨?_, List.forall_mem_cons.mpr ⟨hu, hv⟩⟩
    rw [SimpleGraph.Walk.support_cons, ← w.cons_tail_support, pe_cons_cons, w.cons_tail_support,
      insert_subset_iff]
    exact ⟨h.1, he⟩

private theorem support_between {G : SimpleGraph ℕ} {u v : ℕ} (w : G.Walk u v) (hne : u ≠ v) :
    ∃ k, w.support = u :: (k ++ [v]) := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons _ w => exact ⟨_, congrArg (List.cons _) w.dropLast_support_concat.symm⟩

/-- Erase loops and read the simple return path from `t` back to `s`. The
interior is nonempty: a single return edge would join two vertices of `A`. -/
private theorem simple_return {D : ES} {A : VS} {s t : ℕ} (hs : s ∈ A) (ht : t ∈ A)
    (hne : s ≠ t) (hr : (routeGraph D A s t).Reachable s t) :
    ∃ k : List ℕ, k ≠ [] ∧ k.Nodup ∧ (∀ z ∈ k, z ∉ A) ∧ pe (t :: (k ++ [s])) ⊆ D := by
  obtain ⟨w, hw⟩ := hr.symm.exists_isPath
  obtain ⟨k, hk⟩ := support_between w hne.symm
  obtain ⟨he,hv⟩ := walk_spec w (.inr (.inr rfl))
  have hn := hw.support_nodup
  rw [hk] at hn he hv
  obtain ⟨ht', hr'⟩ := List.nodup_cons.mp hn
  obtain ⟨hk', _, hks⟩ := List.nodup_append'.mp hr'
  refine ⟨k, ?_, hk', ?_, he⟩
  · rintro rfl
    have hc := w.isChain_adj_support
    rw [hk] at hc
    have h := (List.isChain_pair.mp hc).2.2.2.2
    exact h.elim (· ht) (· hs)
  · intro z hz
    rcases hv z (List.mem_cons_of_mem _ (List.mem_append_left _ hz)) with h | rfl | rfl
    · exact h
    · exact (hks hz (List.mem_singleton_self _)).elim
    · exact (ht' (List.mem_append_left _ hz)).elim

/-- Continuing a nonempty vertex list introduces exactly the edges read
starting at its last vertex. -/
private theorem pe_continue (x : ℕ) (l r : List ℕ) :
    pe ((x :: l) ++ r) = pe (x :: l) ∪ pe ((x :: l).getLast! :: r) := by
  induction l generalizing x with
  | nil => simp [pe, pel]
  | cons y ys ih =>
    change pe (x :: y :: (ys ++ r)) = _
    rw [pe_cons_cons, pe_cons_cons, insert_union]
    exact congrArg (insert (ed x y)) (ih y)

/-- Put the simple return route after the base path. Their interiors cannot
collide, since the entire base is in `A` and the return interior avoids it. -/
private theorem close_one {p : List ℕ} {A : VS} {D : ES} (hp : Path p) (hv : ∀ z ∈ p, z ∈ A)
    (hr : (routeGraph D A p.head! p.getLast!).Reachable p.head! p.getLast!) :
    ∃ C : ES, Piece C ∧ pe p ⊆ C ∧ C ⊆ pe p ∪ D := by
  match p with
  | [] | [_] => simp [Path] at hp
  | x :: y :: ys =>
    let p := x :: y :: ys
    have ht : p.getLast! ∈ y :: ys := List.getLast_mem (List.cons_ne_nil y ys)
    have hne : x ≠ p.getLast! := fun h => (List.nodup_cons.mp hp.1).1 (h ▸ ht)
    obtain ⟨k, hne_k, hk, hvk, he⟩ := simple_return (hv x (List.mem_cons_self ..))
      (hv _ (List.mem_cons_of_mem x ht)) hne hr
    let q := p ++ (k ++ [x])
    have hc : Cycle q := by
      refine ⟨x, (y :: ys) ++ k, by simp [p, q], ?_, ?_⟩
      · exact hp.1.append hk (fun _ hz h => hvk _ h (hv _ hz))
      · have := List.length_pos_iff.mpr hne_k
        simp only [List.length_cons, List.length_append]
        omega
    have hpe : pe q = pe p ∪ pe (p.getLast! :: (k ++ [x])) := pe_continue ..
    refine ⟨pe q, Or.inr ⟨q, hc, rfl⟩, ?_, ?_⟩
    · rw [hpe]; exact subset_union_left
    · rw [hpe]; exact union_subset_union (Subset.refl _) he

private theorem bridge_subset {P : Finset (List ℕ)} {F : ES} {c : ℕ → ℕ} (sk : Skeleton P F c)
    {p : List ℕ} (hp : p ∈ P) : bridgeSet sk.B p ⊆ F := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact sk.valid p hp b hb

private theorem bridge_separate {P : Finset (List ℕ)} {F : ES} {c : ℕ → ℕ} (sk : Skeleton P F c) :
    (P : Set (List ℕ)).PairwiseDisjoint (bridgeSet sk.B) := by
  have hn := sk.uniqueEdges
  rw [List.map_flatMap, List.nodup_flatMap] at hn
  let _ : Std.Symm (fun p q => List.Disjoint ((sk.B p).map unor) ((sk.B q).map unor)) :=
    ⟨fun _ _ h => h.symm⟩
  intro p hp q hq hne
  exact List.disjoint_toFinset_iff_disjoint.mpr
    (hn.2.forall (mem_toList.mpr hp) (mem_toList.mpr hq) hne)

private theorem spoke_separate {P : Finset (List ℕ)} {B : Bridges} {E : ES} {M : VS}
    (lk : Links P B E M) : (P : Set (List ℕ)).PairwiseDisjoint (spokeSet B lk.mid) := by
  intro p hp q hq hpq
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
  obtain ⟨j,hj,hej⟩ := mem_biUnion.mp he'
  exact disjoint_left.mp (lk.separate (request_mem hp (mem_range.mp hi))
    (request_mem hq (mem_range.mp hj)) (fun h => hpq (congrArg Prod.fst h))) hei hej

private theorem mid_at_end (x m : ℕ) {M : VS} (hm : m ∈ M) :
    (ed x m).1 ∈ M ∨ (ed x m).2 ∈ M := by
  rcases le_total x m with h | h
  · right; simpa only [ed_snd, max_eq_right h] using hm
  · left; simpa only [ed_fst, min_eq_right h] using hm

private theorem spoke_spec {P : Finset (List ℕ)} {B : Bridges} {E : ES} {M : VS}
    (lk : Links P B E M) {p : List ℕ} (hp : p ∈ P) {e : Edge} (he : e ∈ spokeSet B lk.mid p) :
    e ∈ E ∧ (e.1 ∈ M ∨ e.2 ∈ M) := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
  let r : Req := (p,i)
  let d := leg B r
  change e ∈ spokes d (lk.mid r) at h
  by_cases hloop : d.1 = d.2
  · simp [spokes, hloop] at h
  obtain ⟨hm,h₁,h₂⟩ := lk.valid r (request_mem hp (mem_range.mp hi)) hloop
  rw [spokes, if_neg hloop] at h
  rcases mem_insert.mp h with rfl | h
  · exact ⟨h₁, mid_at_end _ _ hm⟩
  · obtain rfl := mem_singleton.mp h
    refine ⟨h₂, ?_⟩
    rw [ed_comm]; exact mid_at_end _ _ hm

private theorem ind_mono_vertices {E : ES} {V W : VS} (h : V ⊆ W) : ind E V ⊆ ind E W := by
  intro e he
  obtain ⟨hE,h₁,h₂⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hE, h h₁, h h₂⟩

/-- Combine disjoint edge families when edges of the two kinds never coincide. -/
private theorem separate_union {α : Type*} {P : Set α} {S R : α → ES} (hs : P.PairwiseDisjoint S)
    (hr : P.PairwiseDisjoint R) (hcross : ∀ p ∈ P, ∀ q ∈ P, Disjoint (S p) (R q)) :
    P.PairwiseDisjoint (fun p => S p ∪ R p) := by
  intro p hp q hq hne
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hs hp hq hne, hcross p hp q hq⟩,
     disjoint_union_right.mpr ⟨(hcross q hq p hp).symm, hr hp hq hne⟩⟩

/-- All edges available to the different cycles are already disjoint. The
three kinds are distinguished by location: inside `A`, inside `U \ A`, or
incident to `M`. Within each kind we use its own disjointness hypothesis. -/
private theorem allocations {E F : ES} {U M A : VS} {P : Finset (List ℕ)} {c : ℕ → ℕ}
    (hAU : A ⊆ U) (hd : Disjoint U M) (hF : F ⊆ ind E (U \ A)) (hP : Part P pe (ind E A))
    (sk : Skeleton P F c) (lk : Links P sk.B E M) :
    (∀ p ∈ P, pe p ∪ routeSet sk.B lk.mid p ⊆ E) ∧
      (P : Set (List ℕ)).PairwiseDisjoint (fun p => pe p ∪ routeSet sk.B lk.mid p) := by
  let B := bridgeSet sk.B
  let W := spokeSet sk.B lk.mid
  have hB (p) (hp : p ∈ P) : B p ⊆ ind E (U \ A) := (bridge_subset sk hp).trans hF
  have dry (p) (hp : p ∈ P) : pe p ∪ B p ⊆ ind E U := union_subset
    ((hP.subset hp).trans (ind_mono_vertices hAU)) ((hB p hp).trans (ind_mono_vertices sdiff_subset))
  have base_bridge (p) (hp : p ∈ P) (q) (hq : q ∈ P) : Disjoint (pe p) (B q) := by
    refine disjoint_left.mpr fun e ha hb => ?_
    exact (mem_sdiff.mp (mem_filter.mp (hB q hq hb)).2.1).2 (mem_filter.mp (hP.subset hp ha)).2.1
  have dry_wet (p) (hp : p ∈ P) (q) (hq : q ∈ P) : Disjoint (pe p ∪ B p) (W q) := by
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp (dry p hp he)
    exact (spoke_spec lk hq he').2.elim (disjoint_left.mp hd h₁) (disjoint_left.mp hd h₂)
  constructor
  · intro p hp
    change pe p ∪ (B p ∪ W p) ⊆ E
    rw [← union_assoc]
    exact union_subset ((dry p hp).trans (filter_subset _ _)) (fun _ h => (spoke_spec lk hp h).1)
  · have hdry := separate_union hP.1 (bridge_separate sk) base_bridge
    simpa only [union_assoc] using separate_union hdry (spoke_separate lk) dry_wet

end CloseRoutesAux

open CloseRoutesAux Finset in
/-- Close every base path using only its allotted edges. The resulting union
covers all edges induced on `A`, using at most one cycle per base path. -/
theorem closeRoutes {E F : ES} {T U M A : VS} {P : Finset (List ℕ)} {c : ℕ → ℕ}
    (hon : On E T) (hAU : A ⊆ U) (hd : Disjoint U M) (hF : F ⊆ ind E (U \ A))
    (hP : Part P pe (ind E A)) (hpa : PathsOn P A) (sk : Skeleton P F c) (lk : Links P sk.B E M) :
    ∃ H ⊆ E, ind E A ⊆ H ∧ Cov H P.card := by
  classical
  have one (p) (hp : p ∈ P) := close_one (hpa.1 p hp).1 (hpa.1 p hp).2
    (route_reachable hon hAU hd hF sk lk hp)
  choose! C hpiece hbase hsub using one
  obtain ⟨halloc, hsep⟩ := allocations hAU hd hF hP sk lk
  have hC : (P : Set (List ℕ)).PairwiseDisjoint C := hsep.mono_on (fun _ hp => hsub _ hp)
  refine ⟨P.biUnion C, biUnion_subset_iff_forall_subset.mpr (fun p hp => (hsub p hp).trans
    (halloc p hp)), ?_, ?_⟩
  · rw [← hP.2]
    exact biUnion_mono hbase
  · refine ⟨P.image C, ⟨?_, ?_⟩, ?_, card_image_le⟩
    · rw [coe_image]
      exact Set.Pairwise.image hC
    · simp only [image_biUnion, id_eq]
    · intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      exact hpiece p hp

end EG
