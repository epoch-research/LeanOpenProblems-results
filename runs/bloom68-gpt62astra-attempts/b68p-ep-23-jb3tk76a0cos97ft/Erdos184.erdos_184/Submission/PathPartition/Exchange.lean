import FormalConjecturesUtil

/-!
# Extending a simple path using a reserve of rooted paths

To add the unused edge `y-x` at the root `x` of a path, we would like to
prepend `y`. If `y` is already on the path, write the path as
`x ... z | y ... t`. Reverse the part before the bar and use `x-y` to join
it to the rest. This frees `z-y`. Put the rotated path into reserve at `z`
and continue with the old reserve path at `z`. Each exchange uses up one
reserve slot for this insertion. Multisets account for *all* edge occurrences.
-/

namespace ErdosGallaiPathPartition

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A simple path with a specified initial vertex and arbitrary final vertex. -/
structure RootedPath (G : SimpleGraph V) (x : V) where
  dst : V
  walk : G.Walk x dst
  isPath : walk.IsPath

namespace RootedPath

/-- A trivial path can hold an unused slot. -/
def trivial (G : SimpleGraph V) (x : V) : RootedPath G x :=
  ⟨x, .nil, .nil⟩

/-- The multiset of undirected edges of the path. -/
def bag {x : V} (p : RootedPath G x) : Multiset (Sym2 V) := p.walk.edges

@[simp] theorem bag_trivial (G : SimpleGraph V) (x : V) : (trivial G x).bag = 0 := rfl

/-- Sum of the edge multisets in the indicated slots. -/
def bags (S : Finset V) (R : ∀ x, RootedPath G x) : Multiset (Sym2 V) :=
  ∑ x ∈ S, (R x).bag

@[simp] theorem bags_trivial (G : SimpleGraph V) (S : Finset V) :
    bags S (trivial G) = 0 := by simp [bags]

private theorem split_before {x t y : V} (p : G.Walk x t) (hxy : x ≠ y) (hy : y ∈ p.support) :
    ∃ (z : V) (a : G.Walk x z) (hz : G.Adj z y) (b : G.Walk y t),
      p = a.append (.cons hz b) := by
  obtain ⟨q, b, rfl⟩ := Walk.mem_support_iff_exists_append.mp hy
  obtain ⟨w, h, q', rfl⟩ := Walk.exists_eq_cons_of_ne hxy q
  obtain ⟨z, a, hz, he⟩ := Walk.exists_cons_eq_concat h q'
  exact ⟨z, a, hz, b, by rw [he, Walk.concat_append]⟩

/-- Reverse the prefix before `y`, exchanging the edge into `y` for `x-y`. -/
private theorem exchange {x y : V} (p : RootedPath G x) (h : G.Adj y x)
    (hy : y ∈ p.walk.support) :
    ∃ (z : V) (_ : G.Adj y z) (q : RootedPath G z), s(y,z) ∈ p.bag ∧
      q.bag + {s(y,z)} = p.bag + {s(y,x)} := by
  obtain ⟨t, w, hp⟩ := p
  obtain ⟨z, a, hz, b, rfl⟩ := split_before w h.ne.symm hy
  let w' := a.reverse.append (Walk.cons h.symm b)
  have hn := hp.support_nodup
  simp only [Walk.support_append, Walk.support_cons, List.tail_cons] at hn
  have hp' : w'.IsPath := by
    apply Walk.IsPath.mk'
    simpa only [w', Walk.support_append, Walk.support_reverse, Walk.support_cons, List.tail_cons]
      using (a.support.reverse_perm.append_right b.support).nodup_iff.mpr hn
  refine ⟨z, hz.symm, ⟨t, w', hp'⟩, ?_, ?_⟩
  · change s(y,z) ∈ ((a.append (.cons hz b)).edges : Multiset _)
    simp [Sym2.eq_swap (a := y) (b := z)]
  · simp only [bag, w', Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
      ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_reverse, ← Multiset.singleton_add,
      Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := z) (b := y)]
    ac_rfl

/-- Split a slot off from a sum after replacing its path. -/
theorem bags_update [DecidableEq V] {S : Finset V} {x : V} (hx : x ∈ S)
    (R : ∀ v, RootedPath G v) (q : RootedPath G x) :
    bags S (Function.update R x q) = q.bag + bags (S.erase x) R := by
  unfold bags
  rw [← Finset.add_sum_erase _ _ hx, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun z hz ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]

/-- One edge insertion. `S` comprises the reserve slots still available for
this insertion. Every neighbor of `y` along any of the input paths has a slot
in `S`. The output is the same number of simple paths with exactly the added
edge, counted with multiplicity. -/
theorem augment {x y : V} (h : G.Adj y x) (S : Finset V) (p : RootedPath G x)
    (R : ∀ z, RootedPath G z) (hd : (p.bag + bags S R).Nodup)
    (hs : ∀ z, s(y,z) ∈ p.bag + bags S R → z ∈ S) :
    ∃ (q : RootedPath G y) (R' : ∀ z, RootedPath G z),
      q.bag + bags S R' = {s(y,x)} + (p.bag + bags S R) := by
  classical
  by_cases hy : y ∈ p.walk.support
  · obtain ⟨z, hz, q, hez, hq⟩ := exchange p h hy
    have hm : z ∈ S := hs z (Multiset.mem_add.mpr (.inl hez))
    have hsplit : (R z).bag + bags (S.erase z) R = bags S R :=
      Finset.add_sum_erase S (fun v ↦ (R v).bag) hm
    have hf : s(y,z) ∉ bags S R := fun he ↦
      Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hd) hez he
    have hd' : ((R z).bag + bags (S.erase z) R).Nodup :=
      hsplit ▸ (Multiset.nodup_add.mp hd).2.1
    have hs' (v : V) (hv : s(y,v) ∈ (R z).bag + bags (S.erase z) R) : v ∈ S.erase z := by
      rw [hsplit] at hv
      exact Finset.mem_erase.mpr ⟨fun he ↦ hf (he ▸ hv), hs v (Multiset.mem_add.mpr (.inr hv))⟩
    obtain ⟨b, R', hb⟩ := augment hz (S.erase z) (R z) R hd' hs'
    refine ⟨b, Function.update R' z q, ?_⟩
    rw [bags_update hm, add_left_comm b.bag, hb, hsplit, ← add_assoc, hq]
    ac_rfl
  · refine ⟨⟨p.dst, .cons h p.walk, p.isPath.cons hy⟩, R, ?_⟩
    simp only [bag, Walk.edges_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc]
termination_by S.card
decreasing_by
  classical
  exact Finset.card_erase_lt_of_mem hm

end RootedPath

end ErdosGallaiPathPartition
