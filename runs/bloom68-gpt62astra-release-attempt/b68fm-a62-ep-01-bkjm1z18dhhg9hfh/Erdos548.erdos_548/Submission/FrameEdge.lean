import Submission.FrameBasic

/-! Counting the frames on a single planted edge. The host dart remembers the
ordered images, and its second endpoint marks the cut in a word omitting the
first endpoint. -/
namespace TreeFrames548
noncomputable section

section

variable {V W : Type*}

/-- All orderings of the letters of `s`, each listed once. -/
private def orderings (s : Finset W) : Finset (List W) :=
  ⟨s.val.lists, Multiset.lists_nodup_finset s⟩

private abbrev Word (s : Finset W) := ↥(orderings s)

private theorem mem_orderings {s : Finset W} {l : List W} :
    l ∈ orderings s ↔ (l : Multiset W) = s.val := by
  change l ∈ s.val.lists ↔ _
  rw [Multiset.mem_lists_iff]
  exact eq_comm

private theorem card_word (s : Finset W) : Nat.card (Word s) = s.card.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  change s.val.lists.card = _
  rw [← Finset.coe_toList s, Multiset.lists_coe, Multiset.coe_card,
    List.length_permutations, Finset.length_toList]

/-- In two decompositions at the first letter satisfying `P`, every part agrees. -/
private theorem first_cut {P : W → Prop} {l l' r r' : List W} {x y : W}
    (hl : ∀ z ∈ l, ¬ P z) (hx : P x) (hl' : ∀ z ∈ l', ¬ P z) (hy : P y)
    (e : l ++ x :: r = l' ++ y :: r') : l = l' ∧ x = y ∧ r = r' := by
  classical
  let skip (z : W) := decide (¬ P z)
  have drop (p q : List W) (z : W) (hp : ∀ t ∈ p, ¬ P t) (hz : P z) :
      (p ++ z :: q).dropWhile skip = z :: q := by
    rw [List.dropWhile_append_of_pos (fun t ht => decide_eq_true (hp t ht)),
      List.dropWhile_cons_of_neg (by simp [hz])]
  have tail_eq : x :: r = y :: r' := by
    simpa only [drop l r x hl hx, drop l' r' y hl' hy] using congrArg (List.dropWhile skip) e
  exact ⟨List.append_cancel_right (e.trans (congrArg (l' ++ ·) tail_eq.symm)),
    List.cons.inj tail_eq⟩

variable [Fintype W]

private def remaining (a : W) : Finset W := by classical exact Finset.univ.erase a

private theorem cons_remaining (a : W) : a ::ₘ (remaining a).val = Finset.univ.val := by
  classical
  exact Multiset.cons_erase (Finset.mem_univ a : a ∈ (Finset.univ : Finset W).val)

private theorem cover_iff_remaining {a : W} {l : List W} :
    ((a :: l : List W) : Multiset W) = Finset.univ.val ↔ l ∈ orderings (remaining a) := by
  rw [mem_orderings, ← cons_remaining a, ← Multiset.cons_coe, Multiset.cons_inj_right]

private theorem remaining_card (a : W) : (remaining a).card = Fintype.card W - 1 := by
  classical
  rw [remaining, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private abbrev EdgeCode (G : SimpleGraph W) := (d : G.Dart) × Word (remaining d.fst)

private theorem code_ext {G : SimpleGraph W} {c k : EdgeCode G} (hd : c.1 = k.1)
    (hl : c.2.val = k.2.val) : c = k := by
  rcases c with ⟨d, l⟩
  rcases k with ⟨d', l'⟩
  cases hd
  exact congrArg (Sigma.mk d) (Subtype.ext hl)

variable [DecidableEq V] {T : SimpleGraph V} {G : SimpleGraph W} {o : W} {u w : V}

private theorem edge_quota (h : T.Adj u w) (i : V) : quota T {u, w} i = 0 := by
  classical
  by_cases hi : i ∈ ({u, w} : Finset V)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;>
      simp [quota, Finset.filter_insert, Finset.filter_singleton, h, h.symm, h.ne, h.ne']
  · simp [quota, hi]

private theorem edge_blocks (h : T.Adj u w) (f : Frame T G o {u, w}) (i : V) :
    f.blocks i = [] := List.length_eq_zero_iff.mp ((f.sizes i).trans (edge_quota h i))

omit [Fintype W] in
private theorem edge_inventory (h : u ≠ w) (r : Raw V W) (hb : ∀ i, r.blocks i = []) :
    inventory {u, w} r = ((r.img u :: (r.front ++ r.img w :: r.back) : List W) : Multiset W) := by
  simp only [inventory, Finset.sum_pair h, hb, List.flatten_nil, Multiset.coe_nil, add_zero,
    ← Multiset.cons_coe, ← Multiset.coe_add, ← Multiset.singleton_add]
  ac_rfl

private theorem edge_cover (h : T.Adj u w) (f : Frame T G o {u, w}) :
    ((f.img u :: (f.front ++ f.img w :: f.back) : List W) : Multiset W) = Finset.univ.val :=
  (edge_inventory h.ne f.toRaw (edge_blocks h f)).symm.trans f.cover_names

private theorem second_not_front (h : T.Adj u w) (f : Frame T G o {u, w}) :
    f.img w ∉ f.front := by
  have nd : (f.img u :: (f.front ++ f.img w :: f.back)).Nodup := by
    rw [← Multiset.coe_nodup, edge_cover h f]
    exact Finset.univ.nodup
  have disj := (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2
  exact fun hmem => disj _ hmem _ List.mem_cons_self rfl

private theorem edge_adj (h : T.Adj u w) (f : Frame T G o {u, w}) : G.Adj (f.img u) (f.img w) :=
  f.map_adj u (by simp) w (by simp) h

private theorem edge_ext (h : T.Adj u w) {f g : Frame T G o {u, w}}
    (hu : f.img u = g.img u) (hw : f.img w = g.img w)
    (hl : f.front = g.front) (hr : f.back = g.back) : f = g := by
  apply Frame.ext_raw
  apply Raw.ext
  · funext i
    by_cases hi : i ∈ ({u, w} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hu
      · exact hw
    · exact (f.outside i hi).trans (g.outside i hi).symm
  · funext i
    exact (edge_blocks h f i).trans (edge_blocks h g i).symm
  · exact hl
  · exact hr

private def encodeEdge (h : T.Adj u w) (f : Frame T G o {u, w}) : EdgeCode G :=
  ⟨⟨(f.img u, f.img w), edge_adj h f⟩,
    ⟨f.front ++ f.img w :: f.back, cover_iff_remaining.mp (edge_cover h f)⟩⟩

private theorem encodeEdge_injective (h : T.Adj u w) :
    Function.Injective (encodeEdge (G := G) (o := o) h) := by
  intro f g he
  have hu : f.img u = g.img u := congrArg (fun c : EdgeCode G => c.1.fst) he
  have hw : f.img w = g.img w := congrArg (fun c : EdgeCode G => c.1.snd) he
  have heq : f.front ++ f.img w :: f.back = g.front ++ g.img w :: g.back :=
    congrArg (fun c : EdgeCode G => c.2.val) he
  have skipF (z) (hz : z ∈ f.front) : z ≠ f.img w := fun e => second_not_front h f (e ▸ hz)
  have skipG (z) (hz : z ∈ g.front) : z ≠ f.img w := by
    rw [hw]; exact fun e => second_not_front h g (e ▸ hz)
  obtain ⟨hl, _, hr⟩ := first_cut (P := (· = f.img w)) skipF rfl skipG hw.symm heq
  exact edge_ext h hu hw hl hr

private theorem encodeEdge_surjective (h : T.Adj u w) :
    Function.Surjective (encodeEdge (G := G) (o := o) h) := by
  classical
  rintro ⟨d, l⟩
  have hmem : d.snd ∈ l.val := by
    rw [← Multiset.mem_coe, mem_orderings.mp l.property]
    exact Finset.mem_erase.mpr ⟨d.snd_ne_fst, Finset.mem_univ _⟩
  obtain ⟨A, B, hcut, _⟩ := List.eq_append_cons_of_mem hmem
  let r : Raw V W := {
    img := fun i => if i = u then d.fst else if i = w then d.snd else o
    blocks := fun _ => []
    front := A
    back := B }
  have ru : r.img u = d.fst := by simp [r]
  have rw' : r.img w = d.snd := by simp [r, h.ne']
  let f : Frame T G o {u, w} := {
    toRaw := r
    outside := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [r, hi.1, hi.2]
    injOn := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rfl
      · exact (d.fst_ne_snd (ru.symm.trans (heq.trans rw'))).elim
      · exact (d.snd_ne_fst (rw'.symm.trans (heq.trans ru))).elim
      · rfl
    map_adj := by
      intro i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (hij.ne rfl).elim
      · simpa only [ru, rw'] using d.adj
      · simpa only [ru, rw'] using d.adj.symm
      · exact (hij.ne rfl).elim
    sizes := fun i => (edge_quota h i).symm
    rejected := by intro i C hc; exact (List.not_mem_nil hc).elim
    cover_names := by
      rw [edge_inventory h.ne r (fun _ => rfl)]
      change ((r.img u :: (A ++ r.img w :: B) : List W) : Multiset W) = _
      rw [ru, rw', ← hcut]
      exact cover_iff_remaining.mpr l.property }
  refine ⟨f, code_ext ?_ ?_⟩
  · apply SimpleGraph.Dart.ext
    exact Prod.ext ru rw'
  · change A ++ r.img w :: B = l.val
    rw [rw', ← hcut]

private def edgeEquiv (G : SimpleGraph W) (o : W) (h : T.Adj u w) :
    Frame T G o {u, w} ≃ EdgeCode G :=
  Equiv.ofBijective (encodeEdge h) ⟨encodeEdge_injective h, encodeEdge_surjective h⟩

end

variable {V W : Type*} [DecidableEq V] [Fintype W] {T : SimpleGraph V}
    (G : SimpleGraph W) (o : W) {u w : V} (h : T.Adj u w)
include h

/-- A two-vertex frame is finite even when the ambient tree type is infinite. -/
theorem edge_finite : Finite (Frame T G o {u, w}) := by
  classical
  exact Finite.of_injective (encodeEdge h) (encodeEdge_injective h)

/-- Choose a host dart, then order every host name except its first endpoint. -/
theorem edge_card :
    Nat.card (Frame T G o {u, w}) = (2 * G.edgeSet.ncard) * (Fintype.card W - 1).factorial := by
  classical
  rw [Nat.card_congr (edgeEquiv G o h), Nat.card_sigma]
  simp only [card_word, remaining_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    G.dart_card_eq_twice_card_edges, Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset, Nat.cast_id]

/-- Without a hit, the second endpoint is recoverable as the first neighbor
of the leading letter. Thus even without storing the dart the word is a code. -/
theorem edge_bad_le :
    Nat.card {f : Frame T G o {u, w} // ¬ Hit u f} ≤ (Fintype.card W).factorial := by
  let Bad := {f : Frame T G o {u, w} // ¬ Hit u f}
  let pack (f : Bad) : Word (Finset.univ : Finset W) :=
    ⟨f.val.img u :: (f.val.front ++ f.val.img w :: f.val.back),
      mem_orderings.mpr (edge_cover h f.val)⟩
  have hinj : Function.Injective pack := by
    intro f g he
    have heq : f.val.img u :: (f.val.front ++ f.val.img w :: f.val.back) =
        g.val.img u :: (g.val.front ++ g.val.img w :: g.val.back) := congrArg Subtype.val he
    obtain ⟨hu, ht⟩ := List.cons.inj heq
    have skip (k : Bad) (z : W) (hz : z ∈ k.val.front) : ¬ G.Adj (k.val.img u) z :=
      fun hadj => k.property ⟨z, hz, hadj⟩
    obtain ⟨hl, hw, hr⟩ := first_cut (skip f) (edge_adj h f.val)
      (hu ▸ skip g) (hu ▸ edge_adj h g.val) ht
    exact Subtype.ext (edge_ext h hu hw hl hr)
  calc
    Nat.card Bad ≤ Nat.card (Word (Finset.univ : Finset W)) := Nat.card_le_card_of_injective pack hinj
    _ = (Fintype.card W).factorial := by rw [card_word, Finset.card_univ]

end
end TreeFrames548
