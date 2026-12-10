import Submission.Cone

/-! # The outer triangle-free-leaf construction and the Ramsey triangle -/

open SimpleGraph

namespace EZ595

private structure Slot (R : Cone (Set ℕ)) where
  center : R.V
  leaves : Set R.V
  forward : ∀ y ∈ leaves, R.edge center y
  noTri : ∀ x ∈ leaves, ∀ y ∈ leaves, ∀ z ∈ leaves, R.edge x y → R.edge y z → ¬R.edge x z

private def emptySlot (R : Cone (Set ℕ)) (a : R.V) : Slot R where
  center := a
  leaves := ∅
  forward := by simp
  noTri := by simp

private abbrev OuterRow (R : Cone (Set ℕ)) :=
  Row R.V (Slot R) ℕ (Fin 3) Slot.center (fun t y ↦ y ∈ t.leaves)

private theorem projectEdge {R : Cone (Set ℕ)} (r : OuterRow R) {x y : r.V}
    (h : r.edge x y) : R.edge (r.key x) (r.key y) := by
  rw [r.source h]
  exact (r.owner x y).forward _ (r.target h)

private def outerGraph {R : Cone (Set ℕ)} (r : OuterRow R) : SimpleGraph r.V where
  Adj x y := r.edge x y ∨ r.edge y x
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun _ h ↦ lt_irrefl _ (R.incr (projectEdge r (h.elim id id)))⟩

/-- In increasing height order a clique of four would put the last three keys in
one and the same slot at the first vertex. -/
private theorem outer_free {R : Cone (Set ℕ)} (r : OuterRow R) : (outerGraph r).CliqueFree 4 := by
  classical
  intro s hs
  let ht (x : r.V) := R.ht (r.key x)
  have hi {x y} (h : r.edge x y) : ht x < ht y := R.incr (projectEdge r h)
  have inj : Set.InjOn ht (s : Set r.V) := by
    intro x hx y hy he
    by_contra ne
    rcases hs.isClique hx hy ne with h | h
    · exact (hi h).ne he
    · exact (hi h).ne he.symm
  let heights := s.image ht
  have sz : heights.card = 4 := (Finset.card_image_of_injOn inj).trans hs.card_eq
  let v := heights.orderEmbOfFin sz
  have vx (i : Fin 4) : ∃ x ∈ s, ht x = v i :=
    Finset.mem_image.mp (heights.orderEmbOfFin_mem sz i)
  choose x xs hx using vx
  have edge {i j : Fin 4} (hij : i < j) : r.edge (x i) (x j) := by
    have inc : ht (x i) < ht (x j) := hx i ▸ hx j ▸ v.strictMono hij
    have ne : x i ≠ x j := fun h ↦ inc.ne (congrArg ht h)
    rcases hs.isClique (xs i) (xs j) ne with h | h
    · exact h
    · exact (inc.asymm (hi h)).elim
  have e01 := edge (i:=0) (j:=1) (by decide)
  have e02 := edge (i:=0) (j:=2) (by decide)
  have e03 := edge (i:=0) (j:=3) (by decide)
  have e12 := edge (i:=1) (j:=2) (by decide)
  have e13 := edge (i:=1) (j:=3) (by decide)
  have e23 := edge (i:=2) (j:=3) (by decide)
  have k01 : r.key (x 0) ≠ r.key (x 1) := fun h ↦ (hi e01).ne (congrArg R.ht h)
  have h02 := r.common e01 e12 e02 k01
  have h03 := r.common e01 e13 e03 k01
  exact (r.owner (x 0) (x 1)).noTri _ (r.target e01) _ (h02 ▸ r.target e02)
    _ (h03 ▸ r.target e03) (projectEdge r e12) (projectEdge r e23) (projectEdge r e13)

private theorem outer_arrow {R : Cone (Set ℕ)} (r : OuterRow R) (c : r.V → r.V → ℕ) :
    ∃ a b d, r.edge a b ∧ r.edge a d ∧ r.edge b d ∧ c a b = c a d ∧ c a b = c b d := by
  classical
  obtain ⟨f, hf⟩ := r.realize c
  let P (a b : R.V) : Set ℕ := {n | ∃ t : Slot R, t.center = a ∧ b ∈ t.leaves ∧ f t b = n}
  obtain ⟨a,Y,p,spokes,inside,tf,chi⟩ := R.get P
  let A : Slot R := ⟨a, Y, fun y hy ↦ (spokes y hy).1, tf⟩
  obtain ⟨b,hb,d,hd,hbd,h⟩ := chi (f A)
  have mem : f A b ∈ P a b := ⟨A,rfl,hb,rfl⟩
  rw [(spokes b hb).2, ← inside b hb d hd hbd] at mem
  obtain ⟨B,hB,hdB,cB⟩ := mem
  let slots : Fin 3 → Slot R := ![A,B,emptySlot R d]
  obtain ⟨v, -, hv⟩ := hf slots
  have s01 := hv 0 1 (by decide)
  have s02 := hv 0 2 (by decide)
  have s12 := hv 1 2 (by decide)
  change (r.edge (v 0) (v 1) ↔ B.center ∈ Y) ∧ c (v 0) (v 1) = f A B.center at s01
  change (r.edge (v 0) (v 2) ↔ d ∈ Y) ∧ c (v 0) (v 2) = f A d at s02
  change (r.edge (v 1) (v 2) ↔ d ∈ B.leaves) ∧ c (v 1) (v 2) = f B d at s12
  rw [hB] at s01
  exact ⟨_, _, _, s01.1.2 hb, s02.1.2 hd, s12.1.2 hdB,
    s01.2.trans (h.trans s02.2.symm), s01.2.trans (cB.symm.trans s12.2.symm)⟩

theorem finish :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : Sym2 V → ℕ, ∃ a b d, G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧
        c s(a,b) = c s(a,d) ∧ c s(a,b) = c s(b,d) := by
  classical
  obtain ⟨R⟩ := cone_exists (Set ℕ)
  obtain ⟨a,_,_,_⟩ := R.get (fun _ _ ↦ ∅)
  have : Nonempty R.V := ⟨a⟩
  have : Nonempty (Slot R) := ⟨emptySlot R a⟩
  obtain ⟨r⟩ : Nonempty (OuterRow R) := row_exists _ _ _ _ _ _
  obtain ⟨v,_,_,_⟩ := outer_arrow r (fun _ _ ↦ 0)
  have : Nonempty r.V := ⟨v⟩
  let emb : r.V ↪ r.V ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨_, inferInstanceAs (Infinite (r.V ⊕ ℕ)), (outerGraph r).map emb,
      SimpleGraph.cliqueFree_map_iff.mpr (outer_free r), fun c ↦ ?_⟩
  obtain ⟨x,y,z,h1,h2,h3,e1,e2⟩ := outer_arrow r (fun x y ↦ c s(emb x,emb y))
  exact ⟨emb x, emb y, emb z, SimpleGraph.map_adj_apply.mpr (Or.inl h1),
    SimpleGraph.map_adj_apply.mpr (Or.inl h2), SimpleGraph.map_adj_apply.mpr (Or.inl h3), e1, e2⟩

end EZ595
