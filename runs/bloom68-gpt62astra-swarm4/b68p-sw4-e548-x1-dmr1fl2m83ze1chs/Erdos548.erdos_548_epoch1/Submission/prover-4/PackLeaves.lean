import Submission.PackDefs

/-! Leaf deletion and the choice of marked leaves for the tree recursion. -/

open SimpleGraph

namespace Erdos548.Pack

variable {V : Type*} {T : SimpleGraph V} {s : Finset V}

/-- Express `Leaf` in the vertex type of the induced graph. -/
private theorem leaf_iff_unique_adj (a : (s : Set V)) :
    Leaf T s a.val ↔ ∃! y : (s : Set V), (T.induce (s : Set V)).Adj a y := by
  constructor
  · rintro ⟨_, y, ⟨hy, hay⟩, hu⟩
    exact ⟨⟨y, hy⟩, hay, fun z hz ↦ Subtype.ext (hu z.val ⟨z.property, hz⟩)⟩
  · rintro ⟨y, hay, hu⟩
    refine ⟨a.property, y.val, ⟨y.property, hay⟩, ?_⟩
    rintro z ⟨hz, haz⟩
    exact congrArg Subtype.val (hu ⟨z, hz⟩ haz)

/-- Deleting a leaf from a tree presented on a finset again gives a tree. -/
private theorem tree_erase_leaf [DecidableEq V] {a : V}
    (ht : (T.induce (s : Set V)).IsTree) (ha : Leaf T s a) :
    (T.induce ((s.erase a : Finset V) : Set V)).IsTree := by
  classical
  let x : (s : Set V) := ⟨a, ha.1⟩
  let G := T.induce (s : Set V)
  let D : Set (s : Set V) := {x}ᶜ
  have hdeg : G.degree x = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr ((leaf_iff_unique_adj x).mp ha)
  have hd : (G.induce D).IsTree :=
    ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hdeg, ht.isAcyclic.induce D⟩
  let e : G.induce D ≃g T.induce ((s.erase a : Finset V) : Set V) := {
    toFun := fun v ↦ ⟨v.val.val, Finset.mem_erase.mpr
      ⟨fun he ↦ v.property (Subtype.ext he), v.val.property⟩⟩
    invFun := fun v ↦ ⟨⟨v.val, (Finset.mem_erase.mp v.property).2⟩,
      fun he ↦ (Finset.mem_erase.mp v.property).1 (congrArg Subtype.val he)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }
  exact e.isTree_iff.mp hd

/-- A vertex distinct from and nonadjacent to the erased vertex keeps the same neighbors. -/
private theorem leaf_erase_iff [DecidableEq V] {a i : V} (hia : i ≠ a) (hn : ¬T.Adj i a) :
    Leaf T (s.erase a) i ↔ Leaf T s i := by
  have h (y : V) : (y ∈ s.erase a ∧ T.Adj i y) ↔ (y ∈ s ∧ T.Adj i y) := by
    constructor
    · intro hy
      exact ⟨Finset.mem_of_mem_erase hy.1, hy.2⟩
    · intro hy
      exact ⟨Finset.mem_erase.mpr ⟨fun he ↦ hn (he ▸ hy.2), hy.1⟩, hy.2⟩
  exact and_congr (by simp [hia]) (existsUnique_congr h)

/-- Adjacent leaves cannot occur in a tree on three or more vertices: deleting one
would isolate the other in a connected graph of order at least two. -/
private theorem leaves_not_adj [DecidableEq V] {a b : V}
    (ht : (T.induce (s : Set V)).IsTree) (hs : 3 ≤ s.card)
    (ha : Leaf T s a) (hb : Leaf T s b) (hab : a ≠ b) : ¬T.Adj a b := by
  intro hadj
  let d := s.erase a
  have hcard : 1 < d.card := by
    rw [Finset.card_erase_of_mem ha.1]
    omega
  obtain ⟨c, hc, hcb⟩ := Finset.exists_mem_ne hcard b
  let b' : (d : Set V) := ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb.1⟩⟩
  let c' : (d : Set V) := ⟨c, hc⟩
  have hne : b' ≠ c' := fun he ↦ hcb (congrArg Subtype.val he.symm)
  obtain ⟨y, hy⟩ := ((tree_erase_leaf ht ha).connected b' c').nonempty_neighborSet_left hne
  have hya : y.val = a := hb.2.unique
    ⟨Finset.mem_of_mem_erase y.property, hy⟩ ⟨ha.1, hadj.symm⟩
  exact (Finset.mem_erase.mp y.property).1 hya

/-- Suppose `b` is greatest among the old leaves other than `a`. After deleting
`a`, only its unique neighbor can be a new leaf larger than `b`. -/
private theorem mark_erase_of_greatest [LinearOrder V] {a b : V}
    (ha : Leaf T s a) (hb : Leaf T s b) (hab : a ≠ b) (hn : ¬T.Adj a b)
    (hmax : ∀ i, Leaf T s i → i ≠ a → i ≤ b) : Mark T (s.erase a) b := by
  have new_neighbor {i : V} (hi : Leaf T (s.erase a) i) (hbi : b < i) : T.Adj a i := by
    by_contra hnai
    have hia := (Finset.mem_erase.mp hi.1).1
    have old : Leaf T s i := (leaf_erase_iff hia (fun h ↦ hnai h.symm)).mp hi
    exact (not_lt_of_ge (hmax i old hia)) hbi
  refine ⟨(leaf_erase_iff hab.symm (fun h ↦ hn h.symm)).mpr hb, ?_⟩
  intro i j hi hj hbi hbj
  exact ha.2.unique ⟨Finset.mem_of_mem_erase hi.1, new_neighbor hi hbi⟩
    ⟨Finset.mem_of_mem_erase hj.1, new_neighbor hj hbj⟩

/-- The two greatest leaves split an induced tree into the two one-leaf deletions
and their common two-leaf deletion. Each remains marked when the other is removed. -/
theorem split_leaves {V : Type*} [Fintype V] [LinearOrder V] (T : SimpleGraph V)
    (s : Finset V) (ht : (T.induce (s : Set V)).IsTree) (hs : 3 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ¬T.Adj a b ∧
      (∀ i, Mark T s i → i = a ∨ i = b) ∧ Mark T (s.erase a) b ∧ Mark T (s.erase b) a ∧
      (T.induce ((s.erase a : Finset V) : Set V)).IsTree ∧
      (T.induce ((s.erase b : Finset V) : Set V)).IsTree ∧
      (T.induce ((((s.erase a).erase b : Finset V)) : Set V)).IsTree := by
  classical
  have : Nontrivial (s : Set V) := Set.nontrivial_coe_sort.mpr <| Finset.nontrivial_coe.mpr <|
    Finset.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv, hu, hv⟩ := ht.exists_ne_and_degree_eq_one
  let L := s.filter (Leaf T s)
  have memL (i : V) : i ∈ L ↔ Leaf T s i := by
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩
  have huL : u.val ∈ L := (memL _).mpr <| (leaf_iff_unique_adj u).mpr <|
    degree_eq_one_iff_existsUnique_adj.mp hu
  have hvL : v.val ∈ L := (memL _).mpr <| (leaf_iff_unique_adj v).mpr <|
    degree_eq_one_iff_existsUnique_adj.mp hv
  let a := L.max' ⟨_, huL⟩
  have ha : Leaf T s a := (memL _).mp (L.max'_mem _)
  have amax (i : V) (hi : Leaf T s i) : i ≤ a := L.le_max' i ((memL _).mpr hi)
  have hremain : (L.erase a).Nonempty := by
    by_cases h : u.val = a
    · exact ⟨v.val, Finset.mem_erase.mpr ⟨fun hv' ↦ huv (Subtype.ext (h.trans hv'.symm)), hvL⟩⟩
    · exact ⟨u.val, Finset.mem_erase.mpr ⟨h, huL⟩⟩
  let b := (L.erase a).max' hremain
  have hbL : b ∈ L.erase a := (L.erase a).max'_mem _
  have hba : b ≠ a := (Finset.mem_erase.mp hbL).1
  have hb : Leaf T s b := (memL _).mp (Finset.mem_of_mem_erase hbL)
  have bmax (i : V) (hi : Leaf T s i) (hne : i ≠ a) : i ≤ b :=
    (L.erase a).le_max' i (Finset.mem_erase.mpr ⟨hne, (memL _).mpr hi⟩)
  have hn := leaves_not_adj ht hs ha hb hba.symm
  have mb := mark_erase_of_greatest ha hb hba.symm hn bmax
  have ma := mark_erase_of_greatest hb ha hba (fun h ↦ hn h.symm) (fun i hi _ ↦ amax i hi)
  have hta := tree_erase_leaf ht ha
  refine ⟨a, ha.1, b, hb.1, hba.symm, hn, ?_, mb, ma, hta, tree_erase_leaf ht hb,
    tree_erase_leaf hta mb.1⟩
  intro i hi
  by_cases hia : i = a
  · exact Or.inl hia
  right
  by_contra hib
  exact hba.symm (hi.2 a b ha hb ((amax i hi.1).lt_of_ne hia) ((bmax i hi.1 hia).lt_of_ne hib))

end Erdos548.Pack
