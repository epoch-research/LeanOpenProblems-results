import Submission.SkipDefs

/-! Reversible attachment of a fresh leaf using the first neighbor in the free word. -/

namespace SkipTree

open Function

variable {V W : Type*}

-- Word operations, independent of a graph or a schedule.
private structure Pieces (W : Type*) where
  before : List W
  hit : W
  rest : List W

private def splitWord [Inhabited W] (miss : W → Bool) (l : List W) : Pieces W :=
  ⟨l.takeWhile miss, (l.dropWhile miss).headD default, (l.dropWhile miss).tail⟩

private theorem headD_cons_tail {l : List W} (d : W) (h : l ≠ []) :
    l.headD d :: l.tail = l := by cases l <;> simp_all

private theorem splitWord_spec [Inhabited W] (miss : W → Bool) {l : List W}
    (h : ∃ w ∈ l, miss w = false) :
    let t := splitWord miss l
    l = t.before ++ t.hit :: t.rest ∧ (∀ w ∈ t.before, miss w = true) ∧ miss t.hit = false := by
  obtain ⟨w, hw, hf⟩ := h
  have hn : l.dropWhile miss ≠ [] := by
    intro he
    have := List.dropWhile_eq_nil_iff.mp he w hw
    simp [hf] at this
  refine ⟨?_, fun _ hi => List.mem_takeWhile_imp hi, ?_⟩
  · change l = l.takeWhile miss ++ (l.dropWhile miss).headD default :: (l.dropWhile miss).tail
    rw [headD_cons_tail _ hn, List.takeWhile_append_dropWhile]
  · have hfirst := List.head?_dropWhile_not miss l
    cases hd : l.dropWhile miss with
    | nil => exact (hn hd).elim
    | cons x xs => simpa [splitWord, hd] using hfirst

private theorem splitWord_on [Inhabited W] {miss : W → Bool} (U : List W) (y : W) (R : List W)
    (hU : ∀ w ∈ U, miss w = true) (hy : miss y = false) :
    splitWord miss (U ++ y :: R) = ⟨U, y, R⟩ := by
  simp [splitWord, List.takeWhile_append_of_pos hU, List.dropWhile_append_of_pos hU, hy]

private noncomputable def nonNeighbor (G : SimpleGraph W) (x w : W) : Bool := by
  classical exact decide (¬G.Adj x w)

@[simp] private theorem nonNeighbor_true (G : SimpleGraph W) (x w : W) :
    nonNeighbor G x w = true ↔ ¬G.Adj x w := by classical simp [nonNeighbor]

@[simp] private theorem nonNeighbor_false (G : SimpleGraph W) (x w : W) :
    nonNeighbor G x w = false ↔ G.Adj x w := by classical simp [nonNeighbor]

-- A fresh role does not occur in the old edges or own any old slot.
private theorem ends_in_roles {p : Plan V} (hp : p.Legal) {u v : V} (he : (u,v) ∈ p.edges) :
    u ∈ p.roles ∧ v ∈ p.roles := by
  induction hp with
  | seed x y h =>
    obtain ⟨rfl, rfl⟩ : u = x ∧ v = y := by simpa using he
    simp
  | add hp a z ha hz ih =>
    simp only [Plan.add_edges, List.mem_append, List.mem_singleton, Prod.mk.injEq] at he
    rcases he with he | ⟨rfl, rfl⟩
    · obtain ⟨hu, hv⟩ := ih he
      simp [hu, hv]
    · simp [ha]

private theorem parent_in_roles {p : Plan V} (hp : p.Legal) {v : V} (h : v ∈ p.parents) :
    v ∈ p.roles := by
  obtain ⟨⟨u,b⟩, hb, rfl⟩ := List.mem_map.mp h
  exact (ends_in_roles hp (List.mem_cons_of_mem _ hb)).1

private theorem ne_fresh {p : Plan V} {x z : V} (hz : z ∉ p.roles) (hx : x ∈ p.roles) : x ≠ z :=
  fun e => hz (e ▸ hx)

section Inventory

variable [DecidableEq V]

private def pushSlot (s : V → List (List W)) (a : V) (U : List W) : V → List (List W) :=
  update s a (U :: s a)

private def popSlot (s : V → List (List W)) (a : V) : V → List (List W) :=
  update s a (s a).tail

private theorem pop_push (s : V → List (List W)) (a : V) (U : List W) :
    popSlot (pushSlot s a U) a = s := by simp [popSlot, pushSlot]

private theorem push_pop (s : V → List (List W)) (a : V) (h : s a ≠ []) :
    pushSlot (popSlot s a) a ((s a).headD []) = s := by
  simp only [popSlot, pushSlot, update_self, update_idem, headD_cons_tail _ h, update_eq_self]

private theorem map_roles_push {p : Plan V} (a z : V) (hz : z ∉ p.roles) (f : V → W) (y : W) :
    (p.add a z).roles.map (update f z y) = p.roles.map f ++ [y] := by
  simp only [Plan.add_roles, List.map_append, List.map_cons, List.map_nil, update_self]
  rw [List.map_congr_left (g := f) (fun v hv => update_of_ne (ne_fresh hz hv) y f)]

variable [Fintype V]

private theorem sum_push (s : V → List (List W)) (a : V) (U : List W) :
    (∑ v, (↑(pushSlot s a U v).flatten : Multiset W)) =
      (↑U : Multiset W) + ∑ v, (↑(s v).flatten : Multiset W) := by
  calc
    _ = ∑ v, ((if v = a then (↑U : Multiset W) else 0) + (↑(s v).flatten : Multiset W)) := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases e : v = a
      · subst v; simp [pushSlot]
      · simp [pushSlot, e]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private def inventory (p : Plan V) (f : V → W) (s : V → List (List W))
    (free waste : List W) : Multiset W :=
  (↑(p.roles.map f) : Multiset W) + (∑ v, (↑(s v).flatten : Multiset W)) + ↑free + ↑waste

/-- The skipped prefix moves into one slot and the delimiter into one role. -/
private theorem inventory_attach {p : Plan V} (a z : V) (hz : z ∉ p.roles) (f : V → W)
    (s : V → List (List W)) (U : List W) (y : W) (R waste : List W) :
    inventory (p.add a z) (update f z y) (pushSlot s a U) R waste =
      inventory p f s (U ++ y :: R) waste := by
  have hcons : (↑(y :: R) : Multiset W) = (↑[y] : Multiset W) + ↑R := rfl
  simp only [inventory, map_roles_push a z hz, sum_push, ← Multiset.coe_add, hcons]
  ac_rfl

end Inventory

variable [Fintype V] [Fintype W] [DecidableEq V] [Inhabited W] {p : Plan V} {G : SimpleGraph W}

private theorem slots_nil (c : Cfg p G) {v : V} (h : v ∉ p.parents) : c.slots v = [] :=
  List.eq_nil_iff_length_eq_zero.mpr ((c.size_slots v).trans (List.count_eq_zero_of_not_mem h))

/-- Perform an attachment with the specified first-neighbor decomposition. -/
private def attachCut (hp : p.Legal) (a z : V) (ha : a ∈ p.roles) (hz : z ∉ p.roles)
    (c : Cfg p G) (t : Pieces W) (hword : c.free = t.before ++ t.hit :: t.rest)
    (hskip : ∀ w ∈ t.before, ¬G.Adj (c.f a) w) (hnew : G.Adj (c.f a) t.hit) :
    Cfg (p.add a z) G := by
  have haz := ne_fresh hz ha
  have hzSlots : c.slots z = [] := slots_nil c (fun h => hz (parent_in_roles hp h))
  exact {
    f := update c.f z t.hit
    slots := pushSlot c.slots a t.before
    free := t.rest
    waste := c.waste
    outside := by
      intro v hv
      simp only [Plan.add_roles, List.mem_append, List.mem_singleton, not_or] at hv
      simpa only [update_of_ne hv.2] using c.outside v hv.1
    map_edge := by
      intro u v he
      simp only [Plan.add_edges, List.mem_append, List.mem_singleton, Prod.mk.injEq] at he
      rcases he with he | ⟨rfl,rfl⟩
      · obtain ⟨hu,hv⟩ := ends_in_roles hp he
        simpa only [update_of_ne (ne_fresh hz hu), update_of_ne (ne_fresh hz hv)] using
          c.map_edge u v he
      · simpa only [update_of_ne haz, update_self] using hnew
    size_slots := by
      intro v
      by_cases e : v = a
      · subst v; simp [pushSlot, c.size_slots]
      · simp [pushSlot, e, Ne.symm e, c.size_slots]
    skips := by
      intro v w hw
      by_cases ev : v = z
      · subst v; simp [pushSlot, haz.symm, hzSlots] at hw
      · rw [update_of_ne ev]
        by_cases ea : v = a
        · subst v
          simp only [pushSlot, update_self, List.flatten_cons, List.mem_append] at hw
          exact hw.elim (hskip w) (c.skips a w)
        · exact c.skips v w (by simpa only [pushSlot, update_of_ne ea] using hw)
    bag := by
      change inventory (p.add a z) (update c.f z t.hit) (pushSlot c.slots a t.before)
        t.rest c.waste = _
      rw [inventory_attach a z hz, ← hword]
      exact c.bag }

private noncomputable def attachForward (hp : p.Legal) (a z : V) (ha : a ∈ p.roles)
    (hz : z ∉ p.roles) (c : {c : Cfg p G // Live a c}) : Cfg (p.add a z) G := by
  let miss := nonNeighbor G (c.1.f a)
  have hl : ∃ w ∈ c.1.free, miss w = false := by simpa only [miss, nonNeighbor_false] using c.2
  have hs := splitWord_spec miss hl
  exact attachCut hp a z ha hz c.1 (splitWord miss c.1.free) hs.1
    (fun w hw => (nonNeighbor_true ..).mp (hs.2.1 w hw)) ((nonNeighbor_false ..).mp hs.2.2)

private theorem has_new_slot {a z : V} (c : Cfg (p.add a z) G) : c.slots a ≠ [] := by
  intro h
  have e := c.size_slots a
  simp [h] at e

private theorem head_skipped {a z : V} (c : Cfg (p.add a z) G) (w : W)
    (hw : w ∈ (c.slots a).headD []) : ¬G.Adj (c.f a) w := by
  apply c.skips a w
  rw [← headD_cons_tail [] (has_new_slot c), List.flatten_cons]
  exact List.mem_append_left _ hw

private theorem leaf_edge {a z : V} (c : Cfg (p.add a z) G) : G.Adj (c.f a) (c.f z) :=
  c.map_edge a z (by simp)

/-- Undo the attachment. The first word at `a`, with `f z` as delimiter, starts the old free word. -/
private def attachBack (hp : p.Legal) (a z : V) (ha : a ∈ p.roles) (hz : z ∉ p.roles)
    (c : Cfg (p.add a z) G) : {d : Cfg p G // Live a d} := by
  let f := update c.f z default
  let s := popSlot c.slots a
  let U := (c.slots a).headD []
  have haz := ne_fresh hz ha
  have hzp : z ∉ p.parents := fun h => hz (parent_in_roles hp h)
  have hzSlots : c.slots z = [] := slots_nil c (by simp [hzp, haz.symm])
  have hf : update f z (c.f z) = c.f := by simp [f]
  have hs : pushSlot s a U = c.slots := push_pop _ _ (has_new_slot c)
  refine ⟨{
    f := f
    slots := s
    free := U ++ c.f z :: c.free
    waste := c.waste
    outside := ?_
    map_edge := ?_
    size_slots := ?_
    skips := ?_
    bag := ?_ }, ?_⟩
  · intro v hv
    by_cases e : v = z
    · simp [f, e]
    · simpa only [f, update_of_ne e] using c.outside v (by simp [hv, e])
  · intro u v he
    obtain ⟨hu,hv⟩ := ends_in_roles hp he
    simpa only [f, update_of_ne (ne_fresh hz hu), update_of_ne (ne_fresh hz hv)] using
      c.map_edge u v (by simp [he])
  · intro v
    have h := c.size_slots v
    by_cases e : v = a
    · subst v
      simp only [Plan.add_parents, List.count_append, List.count_singleton_self] at h
      simp [s, popSlot, h]
    · simpa [s, popSlot, e, Ne.symm e] using h
  · intro v w hw
    by_cases ev : v = z
    · subst v; simp [s, popSlot, haz.symm, hzSlots] at hw
    · change ¬G.Adj (update c.f z default v) w
      rw [update_of_ne ev]
      apply c.skips v w
      by_cases ea : v = a
      · subst v
        apply (c.slots a).tail_sublist.flatten.subset
        simpa only [s, popSlot, update_self] using hw
      · simpa only [s, popSlot, update_of_ne ea] using hw
  · change inventory p f s (U ++ c.f z :: c.free) c.waste = _
    rw [← inventory_attach a z hz f s U (c.f z) c.free c.waste, hf, hs]
    exact c.bag
  · change ∃ w ∈ U ++ c.f z :: c.free, G.Adj (f a) w
    exact ⟨c.f z, List.mem_append_right _ List.mem_cons_self,
      by simpa only [f, update_of_ne haz] using leaf_edge c⟩

private theorem back_forward (hp : p.Legal) (a z : V) (ha : a ∈ p.roles) (hz : z ∉ p.roles)
    (c : {c : Cfg p G // Live a c}) :
    attachBack hp a z ha hz (attachForward hp a z ha hz c) = c := by
  let miss := nonNeighbor G (c.1.f a)
  let t := splitWord miss c.1.free
  have hl : ∃ w ∈ c.1.free, miss w = false := by simpa only [miss, nonNeighbor_false] using c.2
  apply Subtype.ext
  apply Cfg.ext
  · change update (update c.1.f z t.hit) z default = c.1.f
    rw [update_idem, ← c.1.outside z hz, update_eq_self]
  · exact pop_push c.1.slots a t.before
  · change (pushSlot c.1.slots a t.before a).headD [] ++ update c.1.f z t.hit z :: t.rest = c.1.free
    simp only [pushSlot, update_self, List.headD_cons]
    exact (splitWord_spec miss hl).1.symm
  · rfl

private theorem forward_back (hp : p.Legal) (a z : V) (ha : a ∈ p.roles) (hz : z ∉ p.roles)
    (c : Cfg (p.add a z) G) : attachForward hp a z ha hz (attachBack hp a z ha hz c) = c := by
  let U := (c.slots a).headD []
  let old := attachBack hp a z ha hz c
  let t := splitWord (nonNeighbor G (old.1.f a)) old.1.free
  have hscan : t = ⟨U, c.f z, c.free⟩ := by
    change splitWord (nonNeighbor G (update c.f z default a)) (U ++ c.f z :: c.free) = _
    rw [update_of_ne (ne_fresh hz ha)]
    exact splitWord_on U (c.f z) c.free
      (fun w hw => (nonNeighbor_true ..).mpr (head_skipped c w hw))
      ((nonNeighbor_false ..).mpr (leaf_edge c))
  apply Cfg.ext
  · change update (update c.f z default) z t.hit = c.f
    simp [hscan]
  · change pushSlot (popSlot c.slots a) a t.before = c.slots
    rw [hscan]
    exact push_pop _ _ (has_new_slot c)
  · exact congrArg Pieces.rest hscan
  · rfl

/-- Scan for the first neighbor of `f a`. Store the skipped prefix in a new head slot at `a`,
use the neighbor as the image of `z`, and retain the suffix as the new free word. -/
noncomputable def attachEquiv (hp : p.Legal) (a z : V) (ha : a ∈ p.roles) (hz : z ∉ p.roles)
    (G : SimpleGraph W) : {c : Cfg p G // Live a c} ≃ Cfg (p.add a z) G where
  toFun := attachForward hp a z ha hz
  invFun := attachBack hp a z ha hz
  left_inv := back_forward hp a z ha hz
  right_inv := forward_back hp a z ha hz

/-- Peeling leaves the waste word unchanged. -/
@[simp] theorem attach_back_waste (hp : p.Legal) (a z : V) (ha : a ∈ p.roles) (hz : z ∉ p.roles)
    (G : SimpleGraph W) (c : Cfg (p.add a z) G) :
    ((attachEquiv hp a z ha hz G).symm c).1.waste = c.waste := rfl

/-- Peeling leaves the image of every old role unchanged. -/
@[simp] theorem attach_back_old_f (hp : p.Legal) (a z : V) (ha : a ∈ p.roles) (hz : z ∉ p.roles)
    (G : SimpleGraph W) (c : Cfg (p.add a z) G) {x : V} (hx : x ∈ p.roles) :
    ((attachEquiv hp a z ha hz G).symm c).1.f x = c.f x :=
  update_of_ne (ne_fresh hz hx) default c.f

end SkipTree
