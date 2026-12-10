import Submission.Base

/-! # Reserving class-crossing edges for paths

One request per *path* and unordered pair of distinct classes suffices. Repeated
transitions of the same type may use the same reserved edge in a walk: the walk
will ultimately be shortened to a path.
-/
namespace EG184.Routing
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {E : Edges V} {K X : Finset V} {b : ℕ}
variable {c : Classes E K X b} {r : Ports c} {P : PathPartition (inside E r.red)}

abbrev groups (c : Classes E K X b) := c.ids.biUnion c.group

theorem red_edges {p : List V} (hp : p ∈ P.paths) : pathEdges p ⊆ inside E r.red := by
  intro e he
  rw [← P.covers]
  exact mem_biUnion.mpr ⟨p,hp,he⟩

theorem group_unique {i j : ℕ} (hi : i ∈ c.ids) (hj : j ∈ c.ids) {v : V}
    (hvi : v ∈ c.group i) (hvj : v ∈ c.group j) : i = j := by
  by_contra hn
  exact disjoint_left.mp (c.disj hi hj hn) hvi hvj

/-- Port reservations, with a bridge in the appropriate orientation whenever a
red edge asks for a transition to a different class. -/
structure Reservation (r : Ports c) (P : PathPartition (inside E r.red)) where
  edges : List V → Edges V
  sub : ∀ p, edges p ⊆ r.ports
  disj : (P.paths : Set (List V)).PairwiseDisjoint edges
  bridge : ∀ p ∈ P.paths, ∀ i ∈ c.ids, ∀ j ∈ c.ids, i ≠ j →
    ∀ x ∈ c.group i, ∀ y ∈ c.group j, s(x,y) ∈ pathEdges p →
    ∃ u ∈ c.group i, ∃ v ∈ c.group j, s(u,v) ∈ edges p

private theorem ordered_type_unique {i j k l : ℕ} (hi : i ∈ c.ids) (hj : j ∈ c.ids)
    (hk : k ∈ c.ids) (hl : l ∈ c.ids) (hij : i < j) (hkl : k < l) {e : Sym2 V}
    (he : e ∈ between r.ports (c.group i) (c.group j))
    (hf : e ∈ between r.ports (c.group k) (c.group l)) : i = k ∧ j = l := by
  obtain ⟨u,hu,v,hv,huv⟩ := (mem_filter.mp he).2
  obtain ⟨x,hx,y,hy,hxy⟩ := (mem_filter.mp hf).2
  rcases Sym2.eq_iff.mp (huv.symm.trans hxy) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨group_unique hi hk hu hx, group_unique hj hl hv hy⟩
  · have := group_unique hi hl hu hy
    have := group_unique hj hk hv hx
    omega

theorem reservation_exists (hc : P.paths.card ≤ 100 * K.card) : Nonempty (Reservation r P) := by
  classical
  let req (i j : ℕ) := P.paths.filter fun p => (between (pathEdges p) (c.group i) (c.group j)).Nonempty
  let pool (i j : ℕ) := between r.ports (c.group i) (c.group j)
  have bound (i j : ℕ) : (req i j).card ≤ (between E (c.group i ∩ r.red) (c.group j ∩ r.red)).card := by
    let T := between E (c.group i ∩ r.red) (c.group j ∩ r.red)
    have pick (p : req i j) : ∃ e : T, e.val ∈ pathEdges p.val := by
      obtain ⟨hp,he⟩ := mem_filter.mp p.property
      obtain ⟨e,he⟩ := he
      obtain ⟨hep,x,hx,y,hy,rfl⟩ := mem_filter.mp he
      obtain ⟨hE,hr⟩ := mem_filter.mp (red_edges hp hep)
      refine ⟨⟨s(x,y), mem_filter.mpr ⟨hE,x,mem_inter.mpr ⟨hx,hr x (Sym2.mem_mk_left _ _)⟩,
        y,mem_inter.mpr ⟨hy,hr y (Sym2.mem_mk_right _ _)⟩,rfl⟩⟩,hep⟩
    choose f hf using pick
    apply card_le_card_of_injective (f := f)
    intro p q h
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (P.disj (mem_filter.mp p.2).1 (mem_filter.mp q.2).1 hn)
      (hf p) (h ▸ hf q)
  have alloc (i j : ℕ) (hi : i ∈ c.ids) (hj : j ∈ c.ids) (hlt : i < j) :
      Nonempty (req i j ↪ pool i j) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_coe]
    apply le_trans _ (r.enough i hi j hj hlt.ne)
    exact le_min ((card_filter_le ..).trans hc) (bound i j)
  let f i j hi hj hlt := (alloc i j hi hj hlt).some
  let A (p : List V) := r.ports.filter fun e => ∃ (i j : ℕ) (hi : i ∈ c.ids) (hj : j ∈ c.ids)
    (hlt : i < j) (hp : p ∈ req i j), (f i j hi hj hlt ⟨p,hp⟩).val = e
  have bridge' (p : List V) (hp : p ∈ P.paths) (i j : ℕ) (hi : i ∈ c.ids) (hj : j ∈ c.ids)
      (hlt : i < j) (x : V) (hx : x ∈ c.group i) (y : V) (hy : y ∈ c.group j)
      (he : s(x,y) ∈ pathEdges p) : ∃ u ∈ c.group i, ∃ v ∈ c.group j, s(u,v) ∈ A p := by
    have hreq : p ∈ req i j := mem_filter.mpr ⟨hp,s(x,y),mem_filter.mpr ⟨he,x,hx,y,hy,rfl⟩⟩
    let e := f i j hi hj hlt ⟨p,hreq⟩
    obtain ⟨he',u,hu,v,hv,huv⟩ := mem_filter.mp e.property
    exact ⟨u,hu,v,hv,mem_filter.mpr ⟨huv ▸ he',i,j,hi,hj,hlt,hreq,huv⟩⟩
  refine ⟨⟨A, fun _ => filter_subset .., ?_, ?_⟩⟩
  · intro p hp q hq hn
    apply disjoint_left.mpr
    intro e hep heq
    obtain ⟨i,j,hi,hj,hij,hrp,he₁⟩ := (mem_filter.mp hep).2
    obtain ⟨k,l,hk,hl,hkl,hrq,he₂⟩ := (mem_filter.mp heq).2
    obtain ⟨rfl,rfl⟩ := ordered_type_unique hi hj hk hl hij hkl
      (he₁ ▸ (f i j hi hj hij ⟨p,hrp⟩).property) (he₂ ▸ (f k l hk hl hkl ⟨q,hrq⟩).property)
    have := (f i j hi hj hij).injective (Subtype.ext (he₁.trans he₂.symm))
    exact hn (congrArg Subtype.val this)
  · intro p hp i hi j hj hn x hx y hy he
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact bridge' p hp i j hi hj hlt x hx y hy he
    · obtain ⟨v,hv,u,hu,he⟩ := bridge' p hp j i hj hi hlt y hy x hx (Sym2.eq_swap .. ▸ he)
      exact ⟨u,hu,v,hv,Sym2.eq_swap .. ▸ he⟩

end EG184.Routing
