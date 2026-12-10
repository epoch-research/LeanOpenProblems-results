import Submission.EG184.ProxyWalks

/-! # Lifting a single optimal-partition block

An ordinary part costs at most one. A split-tag part instead produces exactly one
job; its single segment uses all the lifted edges and charges precisely the two
spokes. The endpoint charge is a multiset, not a set of boundary vertices.
-/

open SimpleGraph

namespace EG184.Proxy

variable {V W : Type*}

/-- Alternatives for a single piece, with real edges `E` and spoke ledger `T`. -/
def Lifted (L : Finset V) (E : Multiset (Sym2 V)) (T : Multiset V) : Prop :=
  Block E ∨ ∃ j : Job V, j.edges = E ∧ j.ends = T ∧ j.segs.length = 1 ∧ j.Fits L ∧
    ∀ s ∈ j.segs, 3 ≤ s.walk.length

/-- Lift the exterior path and attach the two boundary edges. Equal tags close a
cycle of length at least three; unequal tags give a simple path of that length. -/
private theorem lift_path {H : SimpleGraph W} (f : W → V) (hf : Function.Injective f)
    (L : Finset V) (outside : ∀ w, f w ∉ L) {u v : W} (r : H.Walk u v) (hr : r.IsPath)
    (hlen : 0 < r.length) {x y : V} (hx : x ∈ L) (hy : y ∈ L) :
    Lifted L ({s(x,f u)} + (r.edges : Multiset (Sym2 W)).map (Sym2.map f) + {s(y,f v)})
      ({x} + {y}) := by
  let g : H →g (⊤ : SimpleGraph V) := ⟨f, fun h ↦ (top_adj _ _).mpr (hf.ne h.ne)⟩
  let p := r.map g
  have hp : p.IsPath := Walk.IsPath.map (f := g) hf hr
  have avoid (z : V) (hz : z ∈ L) : z ∉ p.support := by
    rw [Walk.support_map]
    rintro hm
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
    exact outside w hz
  have first : (⊤ : SimpleGraph V).Adj x (f u) := (top_adj _ _).mpr (by
    rintro rfl; exact outside u hx)
  have last : (⊤ : SimpleGraph V).Adj (f v) y := (top_adj _ _).mpr (by
    rintro rfl; exact outside v hy)
  let z : (⊤ : SimpleGraph V).Walk x y := Walk.cons first (p.concat last)
  have hE : (z.edges : Multiset (Sym2 V)) = {s(x,f u)} +
      (r.edges : Multiset (Sym2 W)).map (Sym2.map f) + {s(y,f v)} := by
    rw [surround_edges p first last, Walk.edges_map]
    rfl
  have tailPath := hp.concat (avoid y hy) last
  have long : 3 ≤ z.length := by
    simp only [z, Walk.length_cons, Walk.length_concat, p, Walk.length_map]
    omega
  by_cases eq : x = y
  · subst y
    left
    rw [← hE]
    apply block_of_isCycle
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, long⟩
    rw [show z = Walk.cons first (p.concat last) from rfl, Walk.tail_cons]
    exact (Walk.isPath_copy (p.concat last) _ _).mpr tailPath
  · have hs : z.IsPath := tailPath.cons (by simp [avoid x hx, eq])
    let s : Segment V := ⟨x,y,z,hs⟩
    let j : Job V := {
      segs := [s]
      ne := by simp
      long := by simpa only [List.mem_singleton, forall_eq] using (show 2 ≤ z.length by omega)
      simple := by simpa using hs.support_nodup }
    right
    refine ⟨j, ?_, ?_, rfl, ?_, ?_⟩
    · simpa [j, Job.edges, s, Research184.PathPartition.Piece.edges] using hE
    · simp [j, Job.ends, s]
    · intro t ht
      obtain rfl : t = s := List.mem_singleton.mp ht
      refine ⟨hx,hy,?_⟩
      intro b hb hbL
      change b ∈ z.support at hb
      simp only [z, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hb
      exact hb.elim Or.inl fun h ↦ Or.inr (h.resolve_left (avoid b hbL))
    · intro t ht
      obtain rfl : t = s := List.mem_singleton.mp ht
      exact long

private theorem single_filterMap {A B : Type*} {g : A → Option B} {e : A} {t : B}
    (he : g e = some t) : ({e} : Multiset A).filterMap g = {t} := by
  simpa only [Multiset.cons_zero, Multiset.filterMap_zero] using
    Multiset.filterMap_cons_some g e 0 he

/-- Lift one block supported on actual proxy edges. The support condition lets us
transfer the complete-graph cycle in `Block` into the proxy before rotating it. -/
theorem lift_block (H : SimpleGraph W) (f : W → V) (hf : Function.Injective f)
    (L : Finset V) (outside : ∀ w, f w ∉ L) (a : W → Option V)
    (tagged : ∀ w x, a w = some x → x ∈ L) {b : Multiset (Sym2 (Option W))}
    (hb : Block b) (support : ∀ e ∈ b, e ∈ (proxy H a).edgeSet) :
    Lifted L (b.filterMap (liftEdge f a)) (b.filterMap (incidentTag a)) := by
  rcases hb with ⟨e, rfl⟩ | ⟨i, c, hc, rfl⟩
  · obtain ⟨t, ht⟩ := liftEdge_defined f (support e (by simp))
    left
    rw [single_filterMap ht]
    exact block_singleton t
  · have hm : ∀ e ∈ c.edges, e ∈ (proxy H a).edgeSet := fun e h ↦ support e h
    let p := c.transfer (proxy H a) hm
    have hp : p.IsCycle := hc.transfer hm
    have he : p.edges = c.edges := c.edges_transfer hm
    rw [← he]
    rcases cycle_cases hp with ⟨w,r,hr,hE⟩ | ⟨u,v,x,y,r,hu,hv,hr,hlen,hE⟩
    · left
      rw [hE, lift_interior]
      exact (block_of_isCycle hr).map f hf
    · rw [hE]
      simp only [Multiset.filterMap_add, lift_interior, tags_interior, add_zero,
        single_filterMap (show liftEdge f a (spoke u) = some s(x,f u) by simp [hu]),
        single_filterMap (show liftEdge f a (spoke v) = some s(y,f v) by simp [hv]),
        single_filterMap (g := incidentTag a) (e := spoke u) hu,
        single_filterMap (g := incidentTag a) (e := spoke v) hv]
      exact lift_path f hf L outside r hr hlen (tagged u x hu) (tagged v y hv)

end EG184.Proxy
