import Submission.StarExtension

/-!
# Core Induction, Leaf Moves, and Bare-Limb Collapse

This file develops the leaf-move reduction `moveLeaves`, the converse tree-preservation theorem
`isTree_of_induce_notMem_of_leaves`, bare-limb path reversal `copyCompReverseBareLimb`, the
bare-limb shift-injection bound `bare_limb_shift_card_le`, and the core-size base cases.
-/

open SimpleGraph

namespace Erdos548

/-
## 1. Converse Tree Preservation and Leaf-Move Construction (`moveLeaves`)
-/

/-- Converse of `isTree_induce_notMem_of_leaves`: if `L : Finset V` is a set of vertices of `T`
each having unique neighbor `u₀ ∉ L`, and `T.induce {x : V | x ∉ L}` is a tree, then `T` is a tree. -/
theorem isTree_of_induce_notMem_of_leaves {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} {u₀ : V} (L : Finset V) (hu₀ : u₀ ∉ L)
    (hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = u₀)
    (hT_sub : (T.induce {x : V | x ∉ L}).IsTree) :
    T.IsTree := by
  have : Nonempty V := ⟨u₀⟩
  let f : T.induce {x : V | x ∉ L} →g T := (Embedding.induce {x : V | x ∉ L}).toHom
  have hreach : ∀ x : V, T.Reachable u₀ x := by
    intro x
    by_cases hx : x ∈ L
    · exact ((hL x hx u₀).mpr rfl).symm.reachable
    · obtain ⟨p⟩ := hT_sub.connected.preconnected ⟨u₀, hu₀⟩ ⟨x, hx⟩
      exact ⟨p.map f⟩
  refine ⟨{ preconnected := fun x y => (hreach x).symm.trans (hreach y) }, ?_⟩
  intro v c hc
  have hnotL : ∀ x ∈ c.support, x ∉ L := by
    intro l hl hlL
    have hp : (c.rotate l hl).IsCycle := hc.rotate hl
    generalize c.rotate l hl = p at hp
    cases p with
    | nil => exact hp.ne_nil rfl
    | @cons _ w₁ _ h1 p₁ =>
      have hw₁ : w₁ = u₀ := (hL l hlL w₁).mp h1
      subst w₁
      cases p₁ with
      | nil => exact T.loopless.irrefl _ h1
      | @cons _ w₂ _ h2 p₂ =>
        cases hrev : (Walk.cons h2 p₂).reverse with
        | nil =>
          have hlen := congrArg Walk.length hrev
          simp at hlen
        | @cons _ w' _ h' q' =>
          have hw' : w' = u₀ := (hL l hlL w').mp h'
          subst w'
          have hnodup := hp.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hnodup
          apply hnodup.1
          have hmem : s(l, u₀) ∈ (Walk.cons h2 p₂).reverse.edges := by
            rw [hrev, Walk.edges_cons]
            exact List.mem_cons_self
          rw [Walk.edges_reverse, List.mem_reverse] at hmem
          exact hmem
  let c_ind := c.induce {x : V | x ∉ L} hnotL
  have hc_ind : c_ind.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · refine List.Nodup.of_map (Sym2.map f) ?_
      rw [← Walk.edges_map, Walk.map_induce]
      exact hc.edges_nodup
    · intro hnil
      have hmap := congrArg (Walk.map f) hnil
      rw [Walk.map_induce] at hmap
      exact hc.ne_nil hmap
    · refine List.Nodup.of_map f ?_
      have hsup : (c_ind.map f).support = v :: List.map f c_ind.support.tail := by
        rw [Walk.support_map, ← Walk.cons_tail_support, List.map_cons]
        rfl
      have hsup' : (c_ind.map f).support.tail = List.map f c_ind.support.tail := by
        rw [hsup]
        rfl
      rw [← hsup', Walk.map_induce]
      exact hc.support_nodup
  exact hT_sub.isAcyclic _ hc_ind

/-- Move a set of leaves `L` of `T` to a new parent `u ∉ L`. -/
def moveLeaves {V : Type*} [DecidableEq V] (T : SimpleGraph V) (L : Finset V) (u : V) (hu : u ∉ L) :
    SimpleGraph V where
  Adj x y :=
    if x ∈ L then y = u
    else if y ∈ L then x = u
    else T.Adj x y
  symm := ⟨fun x y hxy => by
    by_cases hx : x ∈ L
    · rw [if_pos hx] at hxy
      subst y
      rw [if_neg hu, if_pos hx]
    · rw [if_neg hx] at hxy
      by_cases hy : y ∈ L
      · rw [if_pos hy] at hxy ⊢
        exact hxy
      · rw [if_neg hy] at hxy ⊢
        rw [if_neg hx]
        exact hxy.symm⟩
  loopless := ⟨fun x hx => by
    by_cases hxL : x ∈ L
    · rw [if_pos hxL] at hx
      exact hu (hx ▸ hxL)
    · rw [if_neg hxL, if_neg hxL] at hx
      exact T.loopless.irrefl x hx⟩

instance instDecidableRelMoveLeavesAdj {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (L : Finset V) (u : V) (hu : u ∉ L) :
    DecidableRel (moveLeaves T L u hu).Adj := by
  intro x y
  dsimp [moveLeaves]
  infer_instance

theorem moveLeaves_adj_of_mem {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) (L : Finset V) (u : V) (hu : u ∉ L)
    {l : V} (hl : l ∈ L) (w : V) :
    (moveLeaves T L u hu).Adj l w ↔ w = u := by
  simp [moveLeaves, hl]

theorem moveLeaves_adj_of_notMem {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) (L : Finset V) (u : V) (hu : u ∉ L)
    {x y : V} (hx : x ∉ L) (hy : y ∉ L) :
    (moveLeaves T L u hu).Adj x y ↔ T.Adj x y := by
  simp [moveLeaves, hx, hy]

@[simp]
theorem moveLeaves_induce_notMem {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) (L : Finset V) (u : V) (hu : u ∉ L) :
    (moveLeaves T L u hu).induce {x : V | x ∉ L} = T.induce {x : V | x ∉ L} := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  exact moveLeaves_adj_of_notMem T L u hu hx hy

/-- Moving a set of leaves `L` from `v₁ ∉ L` to `u ∉ L` preserves `IsTree`. -/
theorem isTree_moveLeaves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v₁ u : V} (L : Finset V) (hv₁ : v₁ ∉ L) (hu : u ∉ L)
    (hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = v₁) :
    (moveLeaves T L u hu).IsTree := by
  apply isTree_of_induce_notMem_of_leaves L hu (fun l hl w => moveLeaves_adj_of_mem T L u hu hl w)
  rw [moveLeaves_induce_notMem]
  exact isTree_induce_notMem_of_leaves hT L hv₁ hL

/-- Restrict a copy `f : Copy (moveLeaves T L₁ v₂ hv₂_L₁) G` to `T.induce {x : V | x ∉ L₁ ∪ L₂}`. -/
def restrictCopyOfMoveLeaves {V : Type*} [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)}
    {v₂ : V} (L₁ L₂ : Finset V) (hv₂_L₁ : v₂ ∉ L₁)
    (f : Copy (moveLeaves T L₁ v₂ hv₂_L₁) G) :
    Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G where
  toHom :=
    { toFun := fun x => f x.val
      map_rel' := by
        intro x y hxy
        have hx₁ : x.val ∉ L₁ := fun h => x.property (Finset.mem_union_left L₂ h)
        have hy₁ : y.val ∉ L₁ := fun h => y.property (Finset.mem_union_left L₂ h)
        exact f.toHom.map_adj ((moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ hx₁ hy₁).mpr hxy) }
  injective' := fun x y hxy => Subtype.ext (f.injective hxy)

/-- The restricted copy `φ = restrictCopyOfMoveLeaves L₁ L₂ hv₂_L₁ f` has at least
`L₁.card + L₂.card` neighbors of `φ ⟨v₂, hv₂⟩` outside `Finset.univ.image φ`. -/
theorem restrictCopyOfMoveLeaves_sdiff_card_ge {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (f : Copy (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))) G) :
    L₁.card + L₂.card ≤
      (G.neighborFinset
        (restrictCopyOfMoveLeaves L₁ L₂ (fun h => hv₂ (Finset.mem_union_left L₂ h)) f ⟨v₂, hv₂⟩) \
        Finset.univ.image
          (restrictCopyOfMoveLeaves L₁ L₂ (fun h => hv₂ (Finset.mem_union_left L₂ h)) f)).card := by
  have hv₂_L₁ : v₂ ∉ L₁ := fun h => hv₂ (Finset.mem_union_left L₂ h)
  let φ := restrictCopyOfMoveLeaves L₁ L₂ hv₂_L₁ f
  have hsub : (L₁ ∪ L₂).image f ⊆ G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨l, hl, rfl⟩
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_⟩
    · have hadj : (moveLeaves T L₁ v₂ hv₂_L₁).Adj l v₂ := by
        rcases Finset.mem_union.mp hl with hl₁ | hl₂
        · exact (moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hl₁ v₂).mpr rfl
        · have hl₁_not : l ∉ L₁ := Finset.disjoint_right.mp hdisj hl₂
          exact (moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ hl₁_not hv₂_L₁).mpr ((hL₂ l hl₂ v₂).mpr rfl)
      exact (f.toHom.map_adj hadj).symm
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
      have h_eq : x.val = l := f.injective hx
      exact x.property (h_eq ▸ hl)
  calc L₁.card + L₂.card
    _ = (L₁ ∪ L₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = ((L₁ ∪ L₂).image f).card := (Finset.card_image_of_injective _ f.injective).symm
    _ ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card := Finset.card_le_card hsub

/-
## 2. Shadow-Set Closure under Automorphisms and Bare-Limb Reversals
-/

theorem image_univ_comp_equiv {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (e : α ≃ α) :
    Finset.univ.image (f ∘ e) = Finset.univ.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  refine ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩

theorem mem_shadow_of_swapLeaves {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {u r₀ : {x : V | x ∉ L₁ ∪ L₂}} (hv₂_v₁ : v₂ ≠ v₁) (hv₂_u : v₂ ≠ u.val)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂}, (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hu_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂}, (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj u w ↔ w = r₀) :
    φ u ∈ S := by
  let φ' := copyCompSwapLeaves φ hv₁_adj hu_adj
  have himg : Finset.univ.image φ' = Finset.univ.image φ :=
    image_univ_comp_equiv φ (Equiv.swap ⟨v₁, hv₁⟩ u)
  have hne1 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ ⟨v₁, hv₁⟩ := fun h => hv₂_v₁ (congrArg Subtype.val h)
  have hne2 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ u := fun h => hv₂_u (congrArg Subtype.val h)
  have hv₂_eq : φ' ⟨v₂, hv₂⟩ = φ ⟨v₂, hv₂⟩ := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ u ⟨v₂, hv₂⟩) = φ ⟨v₂, hv₂⟩
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h_apply : φ' ⟨v₁, hv₁⟩ = φ u := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ u ⟨v₁, hv₁⟩) = φ u
    rw [Equiv.swap_apply_left]
  rw [← h_apply]
  apply hS φ'
  rw [himg, hv₂_eq]
  exact hcard

theorem mem_shadow_of_swapSibling {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {q r₀ : {x : V | x ∉ L₁ ∪ L₂}} (hv₂_v₁ : v₂ ≠ v₁) (hv₂_q : v₂ ≠ q.val)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂}, (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hrq : (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj r₀ q)
    (hchild : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj q y → y ≠ r₀ →
      G.Adj (φ ⟨v₁, hv₁⟩) (φ y)) :
    φ q ∈ S := by
  let φ' := copyCompSwapSibling φ hv₁_adj hrq hchild
  have himg : Finset.univ.image φ' = Finset.univ.image φ :=
    image_univ_comp_equiv φ (Equiv.swap ⟨v₁, hv₁⟩ q)
  have hne1 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ ⟨v₁, hv₁⟩ := fun h => hv₂_v₁ (congrArg Subtype.val h)
  have hne2 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ q := fun h => hv₂_q (congrArg Subtype.val h)
  have hv₂_eq : φ' ⟨v₂, hv₂⟩ = φ ⟨v₂, hv₂⟩ := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ q ⟨v₂, hv₂⟩) = φ ⟨v₂, hv₂⟩
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h_apply : φ' ⟨v₁, hv₁⟩ = φ q := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ q ⟨v₁, hv₁⟩) = φ q
    rw [Equiv.swap_apply_left]
  rw [← h_apply]
  apply hS φ'
  rw [himg, hv₂_eq]
  exact hcard

theorem mem_shadow_of_swapParent {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {r₀ : {x : V | x ∉ L₁ ∪ L₂}} (hv₂_v₁ : v₂ ≠ v₁) (hv₂_r₀ : v₂ ≠ r₀.val)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂}, (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hnb : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj r₀ y → y ≠ ⟨v₁, hv₁⟩ →
      G.Adj (φ ⟨v₁, hv₁⟩) (φ y)) :
    φ r₀ ∈ S := by
  let φ' := copyCompSwapParent φ hv₁_adj hnb
  have himg : Finset.univ.image φ' = Finset.univ.image φ :=
    image_univ_comp_equiv φ (Equiv.swap ⟨v₁, hv₁⟩ r₀)
  have hne1 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ ⟨v₁, hv₁⟩ := fun h => hv₂_v₁ (congrArg Subtype.val h)
  have hne2 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ r₀ := fun h => hv₂_r₀ (congrArg Subtype.val h)
  have hv₂_eq : φ' ⟨v₂, hv₂⟩ = φ ⟨v₂, hv₂⟩ := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ r₀ ⟨v₂, hv₂⟩) = φ ⟨v₂, hv₂⟩
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h_apply : φ' ⟨v₁, hv₁⟩ = φ r₀ := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ r₀ ⟨v₁, hv₁⟩) = φ r₀
    rw [Equiv.swap_apply_left]
  rw [← h_apply]
  apply hS φ'
  rw [himg, hv₂_eq]
  exact hcard

noncomputable def revFun {V' : Type*} [DecidableEq V'] {m : ℕ} (p : Fin m ↪ V') (x : V') : V' :=
  if hx : x ∈ Finset.univ.image p then
    p (Classical.choose (Finset.mem_image.mp hx)).rev
  else x

@[simp]
theorem revFun_apply_mem {V' : Type*} [DecidableEq V'] {m : ℕ} (p : Fin m ↪ V') (i : Fin m) :
    revFun p (p i) = p i.rev := by
  have hx : p i ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ i)
  unfold revFun
  rw [dif_pos hx]
  have hspec := (Classical.choose_spec (Finset.mem_image.mp hx)).2
  have heq : Classical.choose (Finset.mem_image.mp hx) = i := p.injective hspec
  rw [heq]

@[simp]
theorem revFun_apply_notMem {V' : Type*} [DecidableEq V'] {m : ℕ} (p : Fin m ↪ V') {x : V'}
    (hx : x ∉ Finset.univ.image p) :
    revFun p x = x := by
  unfold revFun
  rw [dif_neg hx]

theorem revFun_involutive {V' : Type*} [DecidableEq V'] {m : ℕ} (p : Fin m ↪ V') :
    Function.Involutive (revFun p) := by
  intro x
  by_cases hx : x ∈ Finset.univ.image p
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [revFun_apply_mem, revFun_apply_mem, Fin.rev_rev]
  · rw [revFun_apply_notMem p hx, revFun_apply_notMem p hx]

noncomputable def revEquiv {V' : Type*} [DecidableEq V'] {m : ℕ} (p : Fin m ↪ V') : V' ≃ V' where
  toFun := revFun p
  invFun := revFun p
  left_inv := revFun_involutive p
  right_inv := revFun_involutive p

@[simp]
theorem revEquiv_apply_mem {V' : Type*} [DecidableEq V'] {m : ℕ} (p : Fin m ↪ V') (i : Fin m) :
    revEquiv p (p i) = p i.rev :=
  revFun_apply_mem p i

@[simp]
theorem revEquiv_apply_notMem {V' : Type*} [DecidableEq V'] {m : ℕ} (p : Fin m ↪ V') {x : V'}
    (hx : x ∉ Finset.univ.image p) :
    revEquiv p x = x :=
  revFun_apply_notMem p hx

/-- **Bare-Limb Path Reversal (`★★★_BARE-LIMB-REV`):**
Reversing a bare path `p 0 - p 1 - ... - p d` in `T'` gives a valid copy of `T'` in `G` mapping
`p 0` to `ψ (p (Fin.last d))` whenever `ψ (p 0)` is adjacent in `G` to `ψ y` for every neighbor
`y ∉ Finset.univ.image p` of `p (Fin.last d)` in `T'`. -/
noncomputable def copyCompReverseBareLimb {V' W : Type*} [DecidableEq V']
    {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) {d : ℕ} (p : Fin (d + 1) ↪ V')
    (h_int : ∀ (i : Fin (d + 1)), i ≠ Fin.last d → ∀ w : V', T'.Adj (p i) w → w ∈ Finset.univ.image p)
    (h_rev : ∀ i j : Fin (d + 1), T'.Adj (p i) (p j) → T'.Adj (p i.rev) (p j.rev))
    (h_end : ∀ y : V', y ∉ Finset.univ.image p → T'.Adj (p (Fin.last d)) y → G.Adj (ψ (p 0)) (ψ y)) :
    Copy T' G :=
  copyCompEquivOfAdj ψ (revEquiv p) (by
    intro a b hab
    by_cases ha : a ∈ Finset.univ.image p
    · rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      by_cases hb : b ∈ Finset.univ.image p
      · rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        rw [revEquiv_apply_mem, revEquiv_apply_mem]
        exact ψ.toHom.map_adj (h_rev i j hab)
      · have hi : i = Fin.last d := by
          by_contra hne
          exact hb (h_int i hne b hab)
        subst hi
        rw [revEquiv_apply_mem, Fin.rev_last, revEquiv_apply_notMem p hb]
        exact h_end b hb hab
    · by_cases hb : b ∈ Finset.univ.image p
      · rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
        have hj : j = Fin.last d := by
          by_contra hne
          exact ha (h_int j hne a hab.symm)
        subst hj
        rw [revEquiv_apply_notMem p ha, revEquiv_apply_mem, Fin.rev_last]
        exact (h_end a ha hab.symm).symm
      · rw [revEquiv_apply_notMem p ha, revEquiv_apply_notMem p hb]
        exact ψ.toHom.map_adj hab)

theorem mem_shadow_of_reverseBareLimb {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {d : ℕ} (p : Fin (d + 1) ↪ {x : V | x ∉ L₁ ∪ L₂})
    (hp₀ : p 0 = ⟨v₁, hv₁⟩)
    (hv₂_notMem : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ∉ Finset.univ.image p)
    (h_int : ∀ (i : Fin (d + 1)), i ≠ Fin.last d → ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i) w → w ∈ Finset.univ.image p)
    (h_rev : ∀ i j : Fin (d + 1),
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i) (p j) →
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i.rev) (p j.rev))
    (h_end : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ∉ Finset.univ.image p →
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p (Fin.last d)) y → G.Adj (φ (p 0)) (φ y)) :
    φ (p (Fin.last d)) ∈ S := by
  let φ' := copyCompReverseBareLimb φ p h_int h_rev h_end
  have himg : Finset.univ.image φ' = Finset.univ.image φ :=
    image_univ_comp_equiv φ (revEquiv p)
  have hv₂_eq : φ' ⟨v₂, hv₂⟩ = φ ⟨v₂, hv₂⟩ := by
    change φ (revEquiv p ⟨v₂, hv₂⟩) = φ ⟨v₂, hv₂⟩
    rw [revEquiv_apply_notMem p hv₂_notMem]
  have h_apply : φ' ⟨v₁, hv₁⟩ = φ (p (Fin.last d)) := by
    change φ (revEquiv p ⟨v₁, hv₁⟩) = φ (p (Fin.last d))
    rw [← hp₀, revEquiv_apply_mem, Fin.rev_zero]
  rw [← h_apply]
  apply hS φ'
  rw [himg, hv₂_eq]
  exact hcard

/-
## 3. Shift-Injection and Bare-Limb Collapse (`★★★_BARE-LIMB-COLLAPSE`)
-/

/-- **General Child Shift-Injection Lemma:**
Suppose `A ⊆ (N ∩ W₀) \ S` is a set of vertices in `N \ S`, and `c : Fin n → Fin n` is injective on `A`
such that for every `u ∈ A`, `c u ∈ W₀ \ N` (because `c u ∈ N → u ∈ S`). Then `A.card ≤ (W₀ \ N).card`,
and more generally if `c` maps `A` into a subset `B ⊆ W₀ \ N`, then `A.card ≤ B.card`. -/
theorem card_le_of_shift_notMem {α : Type*} [DecidableEq α]
    {A B N S : Finset α} (c : α → α)
    (hinj : Set.InjOn c A)
    (hA_notS : ∀ u ∈ A, u ∉ S)
    (hc_mem : ∀ u ∈ A, c u ∈ B)
    (h_imp : ∀ u ∈ A, c u ∈ N → u ∈ S) :
    A.card ≤ (B \ N).card := by
  apply Finset.card_le_card_of_injOn c
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_sdiff]
    exact ⟨hc_mem u hu, fun hN => hA_notS u hu (h_imp u hu hN)⟩
  · exact hinj

/-
## 4. Two-Star Move-Leaves Witness and Small Core Theorems
-/

/-- **Two-Star Move-Leaves Witness (`★★★_TWO-STAR-WITNESS`):**
If moving a non-empty subset of leaves `L₁` of `v₁` to `v₂` yields a tree contained in `G`, while `T` itself is not
contained in `G`, then there exist a shadow set `S : Finset (Fin n)` and a copy `φ : Copy T₁₂ G` such that:
1. `S` contains `φ' ⟨v₁, hv₁⟩` for every copy `φ'` of `T₁₂` having at least `|L₁| + |L₂|` external neighbors of `v₂`,
2. `φ ⟨v₁, hv₁⟩ ∈ S`,
3. `|L₁| + |L₂| ≤ |N_G(φ ⟨v₂, hv₂⟩) \ im(φ)|`,
4. `|W₀ \ N_G(w)| + |L₂| + 2 ≤ |(N_G(w) ∩ W₀) \ S| + |L₁|`
   where `w = φ ⟨v₁, hv₁⟩` and `W₀ = im(φ) \ {w}`. -/
theorem two_star_moveLeaves_witness {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1) (hnot : ¬ T.IsContained G)
    {v₁ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂) (hv_ne : v₁ ≠ v₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (hmove : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G) :
    ∃ (S : Finset (Fin n)) (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G),
      (∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
        L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
        φ' ⟨v₁, hv₁⟩ ∈ S) ∧
      φ ⟨v₁, hv₁⟩ ∈ S ∧
      L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card ∧
      (G.neighborFinset (φ ⟨v₁, hv₁⟩) \ Finset.univ.image φ).card < L₁.card ∧
      ((Finset.univ.image φ).erase (φ ⟨v₁, hv₁⟩) \ G.neighborFinset (φ ⟨v₁, hv₁⟩)).card +
        L₂.card + 2 ≤
        ((G.neighborFinset (φ ⟨v₁, hv₁⟩) ∩ (Finset.univ.image φ).erase (φ ⟨v₁, hv₁⟩)) \ S).card +
          L₁.card := by
  classical
  rcases hmove with ⟨ψ₀⟩
  let φ₀ := restrictCopyOfMoveLeaves L₁ L₂ (fun h => hv₂ (Finset.mem_union_left L₂ h)) ψ₀
  have hcard₀ : L₁.card + L₂.card ≤ (G.neighborFinset (φ₀ ⟨v₂, hv₂⟩) \ Finset.univ.image φ₀).card :=
    restrictCopyOfMoveLeaves_sdiff_card_ge L₁ L₂ hdisj hv₂ hL₂ ψ₀
  let S : Finset (Fin n) := Finset.univ.filter (fun w =>
    ∃ φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card ∧
      φ ⟨v₁, hv₁⟩ = w)
  have hS_mem : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S := by
    intro φ' hcard'
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, φ', hcard', rfl⟩
  have hne : S.Nonempty := ⟨φ₀ ⟨v₁, hv₁⟩, hS_mem φ₀ hcard₀⟩
  rcases two_star_shadow_witness hG hcardV hnot L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂ S hne
    (fun w hw => by
      rw [Finset.mem_filter] at hw
      rcases hw.2 with ⟨φ, hcard, hφw⟩
      exact ⟨φ, hφw, hcard⟩) with ⟨φ, hw, hcard, hB_lt, hineq⟩
  exact ⟨S, φ, hS_mem, hw, hcard, hB_lt, hineq⟩

/-- **Double-Star Core Theorem (`|V(K)| = 2`):**
If `T` has at most 2 non-leaf vertices `v₁, v₂` (i.e., `V(T) = {v₁, v₂} ∪ L₁ ∪ L₂` where `L₁` are leaves attached
to `v₁` and `L₂` are leaves attached to `v₂`), then `T.IsContained G`. -/
theorem isContained_of_double_star_core {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    {v₁ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂) (hv_ne : v₁ ≠ v₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (hcov : ∀ x : V, x ∉ L₁ ∪ L₂ → x = v₁ ∨ x = v₂) :
    T.IsContained G := by
  classical
  have hsub : (Finset.univ.filter (fun x : V => x ∉ L₁ ∪ L₂)) ⊆ ({v₁, v₂} : Finset V) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hcov x hx.2 with rfl | rfl <;> simp
  have hcard_core : (Finset.univ.filter (fun x : V => x ∉ L₁ ∪ L₂)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hpart := Finset.card_filter_add_card_filter_not (fun x : V => x ∉ L₁ ∪ L₂) (s := Finset.univ)
  simp only [not_not, Finset.card_univ, hcardV] at hpart
  have hcard_union : (L₁ ∪ L₂).card = L₁.card + L₂.card := Finset.card_union_of_disjoint hdisj
  have hfilter_union : (Finset.univ.filter (fun x : V => x ∈ L₁ ∪ L₂)) = L₁ ∪ L₂ := by
    ext x; simp
  rw [hfilter_union, hcard_union] at hpart
  rcases le_total L₁.card L₂.card with hle | hle
  · apply isContained_of_star_card_le hG hT hcardV L₂ (fun h => hv₂ (Finset.mem_union_right L₁ h)) hL₂
    omega
  · apply isContained_of_star_card_le hG hT hcardV L₁ (fun h => hv₁ (Finset.mem_union_left L₂ h)) hL₁
    omega

/-- **Three-Star Core Theorem (`|V(K)| = 3`, all trees of diameter `≤ 4`):**
Suppose `T` has a 3-vertex core `{v₁, r₀, v₂}` where `v₁` and `v₂` are adjacent only to `r₀` in `T₁₂ = T \ (L₁ ∪ L₂)`
(and `r₀` has leaf set `L₀`, so `V(T₁₂) = {v₁, r₀, v₂} ∪ L₀`), with `L₁.card ≤ L₂.card`. Then `T.IsContained G`. -/
theorem isContained_of_three_star_core_of_le {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    {v₁ r₀ v₂ : V} (L₁ L₂ L₀ : Finset V)
    (hdisj12 : Disjoint L₁ L₂) (hdisj10 : Disjoint L₁ L₀) (hdisj20 : Disjoint L₂ L₀)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hr₀ : r₀ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hv₁_not_L₀ : v₁ ∉ L₀) (hr₀_not_L₀ : r₀ ∉ L₀) (hv₂_not_L₀ : v₂ ∉ L₀)
    (hv₁_ne_r₀ : v₁ ≠ r₀) (hv₂_ne_r₀ : v₂ ≠ r₀) (hv₁_ne_v₂ : v₁ ≠ v₂)
    (hL_le : L₁.card ≤ L₂.card)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (hL₀ : ∀ l ∈ L₀, ∀ w : V, T.Adj l w ↔ w = r₀)
    (hv₁_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₁ w ↔ w = r₀))
    (hv₂_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₂ w ↔ w = r₀))
    (hcov : ∀ x : V, x ∉ L₁ ∪ L₂ → x = v₁ ∨ x = r₀ ∨ x = v₂ ∨ x ∈ L₀) :
    T.IsContained G := by
  classical
  by_contra hnot
  have hmove_tree : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsTree :=
    isTree_moveLeaves hT L₁ (fun h => hv₁ (Finset.mem_union_left L₂ h))
      (fun h => hv₂ (Finset.mem_union_left L₂ h)) hL₁
  have hmove_contained : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G := by
    have hv₂_L₁ : v₂ ∉ L₁ := fun h => hv₂ (Finset.mem_union_left L₂ h)
    let T' := moveLeaves T L₁ v₂ hv₂_L₁
    let L₀' : Finset V := insert v₁ L₀
    let L₂' : Finset V := L₁ ∪ L₂
    have hdisj' : Disjoint L₀' L₂' := by
      rw [Finset.disjoint_insert_left]
      exact ⟨hv₁, Finset.disjoint_union_right.2 ⟨hdisj10.symm, hdisj20.symm⟩⟩
    have hr₀' : r₀ ∉ L₀' ∪ L₂' := by
      simp only [L₀', L₂', Finset.mem_union, Finset.mem_insert, not_or]
      exact ⟨⟨hv₁_ne_r₀.symm, hr₀_not_L₀⟩, fun h => hr₀ (Finset.mem_union_left L₂ h),
        fun h => hr₀ (Finset.mem_union_right L₁ h)⟩
    have hv₂' : v₂ ∉ L₀' ∪ L₂' := by
      simp only [L₀', L₂', Finset.mem_union, Finset.mem_insert, not_or]
      exact ⟨⟨hv₁_ne_v₂.symm, hv₂_not_L₀⟩, hv₂_L₁, fun h => hv₂ (Finset.mem_union_right L₁ h)⟩
    have hL₀' : ∀ l ∈ L₀', ∀ w : V, T'.Adj l w ↔ w = r₀ := by
      intro l hl w
      rw [Finset.mem_insert] at hl
      rcases hl with hl | hl₀
      · subst hl
        have hv₁_not_L₁ : l ∉ L₁ := fun h => hv₁ (Finset.mem_union_left L₂ h)
        by_cases hw : w ∈ L₁
        · rw [T'.adj_comm, moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hw]
          exact ⟨fun h => False.elim (hv₁_ne_v₂ h), fun h => False.elim (hr₀ (Finset.mem_union_left L₂ (h ▸ hw)))⟩
        · rw [moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ hv₁_not_L₁ hw]
          by_cases hw2 : w ∈ L₂
          · exact ⟨fun hadj => False.elim (hv₁_ne_v₂ ((hL₂ w hw2 l).1 hadj.symm)),
              fun h => False.elim (hr₀ (Finset.mem_union_right L₁ (h ▸ hw2)))⟩
          · exact hv₁_core w (by simp [hw, hw2])
      · have hl_not_L₁ : l ∉ L₁ := Finset.disjoint_right.1 hdisj10 hl₀
        by_cases hw : w ∈ L₁
        · rw [T'.adj_comm, moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hw]
          exact ⟨fun h => False.elim (hv₂_not_L₀ (h ▸ hl₀)), fun h => False.elim (hr₀ (Finset.mem_union_left L₂ (h ▸ hw)))⟩
        · rw [moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ hl_not_L₁ hw]
          exact hL₀ l hl₀ w
    have hL₂' : ∀ l ∈ L₂', ∀ w : V, T'.Adj l w ↔ w = v₂ := by
      intro l hl w
      rw [Finset.mem_union] at hl
      rcases hl with hl₁ | hl₂
      · exact moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hl₁ w
      · have hl_not_L₁ : l ∉ L₁ := Finset.disjoint_right.1 hdisj12 hl₂
        by_cases hw : w ∈ L₁
        · rw [T'.adj_comm, moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hw]
          exact ⟨fun h => False.elim (hv₂ (Finset.mem_union_right L₁ (h ▸ hl₂))),
            fun h => False.elim (hv₂ (Finset.mem_union_left L₂ (h ▸ hw)))⟩
        · rw [moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ hl_not_L₁ hw]
          exact hL₂ l hl₂ w
    have hcov' : ∀ x : V, x ∉ L₀' ∪ L₂' → x = r₀ ∨ x = v₂ := by
      intro x hx
      have hx12 : x ∉ L₁ ∪ L₂ := fun h => hx (Finset.mem_union_right L₀' h)
      simp only [L₀', L₂', Finset.mem_union, Finset.mem_insert, not_or] at hx
      rcases hcov x hx12 with rfl | rfl | rfl | hx₀
      · exact False.elim (hx.1.1 rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hx.1.2 hx₀)
    exact isContained_of_double_star_core hG hmove_tree hcardV L₀' L₂' hdisj' hr₀' hv₂' hv₂_ne_r₀.symm hL₀' hL₂' hcov'
  rcases two_star_moveLeaves_witness hG hcardV hnot L₁ L₂ hdisj12 hv₁ hv₂ hv₁_ne_v₂ hL₁ hL₂ hmove_contained
    with ⟨S, φ, hS_mem, hwS, hcard_v₂, _, hineq⟩
  set w := φ ⟨v₁, hv₁⟩
  set W₀ := (Finset.univ.image φ).erase w
  set N := G.neighborFinset w
  have hL₀_notMem : ∀ l ∈ L₀, l ∉ L₁ ∪ L₂ := by
    intro l hl hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with hl₁ | hl₂
    · exact Finset.disjoint_left.1 hdisj10 hl₁ hl
    · exact Finset.disjoint_left.1 hdisj20 hl₂ hl
  have hL₀_in_S : ∀ (l : V) (hl : l ∈ L₀), φ ⟨l, hL₀_notMem l hl⟩ ∈ S := by
    intro l hl
    apply mem_shadow_of_swapLeaves hS_mem φ hcard_v₂ hv₁_ne_v₂.symm (r₀ := ⟨r₀, hr₀⟩)
    · intro h_eq
      exact hv₂_not_L₀ (h_eq ▸ hl)
    · intro u
      exact (hv₁_core u.1 u.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · intro u
      exact (hL₀ l hl u.1).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hNS_sub_two : (N ∩ W₀) \ S ⊆ ({φ ⟨r₀, hr₀⟩, φ ⟨v₂, hv₂⟩} : Finset (Fin n)) := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase] at hz
    rcases Finset.mem_image.1 hz.1.2.2 with ⟨⟨x, hx⟩, _, rfl⟩
    rcases hcov x hx with rfl | rfl | rfl | hx₀
    · exact False.elim (hz.1.2.1 rfl)
    · simp
    · simp
    · exact False.elim (hz.2 (hL₀_in_S x hx₀))
  have hNS_le_two : ((N ∩ W₀) \ S).card ≤ 2 :=
    (Finset.card_le_card hNS_sub_two).trans (Finset.card_le_two)
  have hWN_zero : (W₀ \ N).card = 0 := by omega
  have hW₀_sub_N : W₀ ⊆ N := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hWN_zero)
  have hr₀_in_S : φ ⟨r₀, hr₀⟩ ∈ S := by
    apply mem_shadow_of_swapParent hS_mem φ hcard_v₂ hv₁_ne_v₂.symm hv₂_ne_r₀
    · intro u
      exact (hv₁_core u.1 u.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · intro y _ hy_ne
      have hy_mem : φ y ∈ W₀ := by
        rw [Finset.mem_erase]
        exact ⟨fun h => hy_ne (φ.injective h), Finset.mem_image_of_mem φ (Finset.mem_univ y)⟩
      exact (G.mem_neighborFinset _ _).1 (hW₀_sub_N hy_mem)
  have hNS_sub_one : (N ∩ W₀) \ S ⊆ ({φ ⟨v₂, hv₂⟩} : Finset (Fin n)) := by
    intro z hz
    have hz2 := hNS_sub_two hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz2
    rcases hz2 with rfl | rfl
    · exact False.elim ((Finset.mem_sdiff.1 hz).2 hr₀_in_S)
    · exact Finset.mem_singleton_self _
  have hNS_le_one : ((N ∩ W₀) \ S).card ≤ 1 :=
    (Finset.card_le_card hNS_sub_one).trans (by simp)
  omega

/-- **Three-Star Core Theorem (`|V(K)| = 3`, all trees of diameter `≤ 4`):**
Suppose `T` has a 3-vertex core `{v₁, r₀, v₂}` where `v₁` and `v₂` are adjacent only to `r₀` in `T₁₂ = T \ (L₁ ∪ L₂)`
(and `r₀` has leaf set `L₀`, so `V(T₁₂) = {v₁, r₀, v₂} ∪ L₀`). Then `T.IsContained G`. -/
theorem isContained_of_three_star_core {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    {v₁ r₀ v₂ : V} (L₁ L₂ L₀ : Finset V)
    (hdisj12 : Disjoint L₁ L₂) (hdisj10 : Disjoint L₁ L₀) (hdisj20 : Disjoint L₂ L₀)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hr₀ : r₀ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hv₁_not_L₀ : v₁ ∉ L₀) (hr₀_not_L₀ : r₀ ∉ L₀) (hv₂_not_L₀ : v₂ ∉ L₀)
    (hv₁_ne_r₀ : v₁ ≠ r₀) (hv₂_ne_r₀ : v₂ ≠ r₀) (hv₁_ne_v₂ : v₁ ≠ v₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (hL₀ : ∀ l ∈ L₀, ∀ w : V, T.Adj l w ↔ w = r₀)
    (hv₁_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₁ w ↔ w = r₀))
    (hv₂_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₂ w ↔ w = r₀))
    (hcov : ∀ x : V, x ∉ L₁ ∪ L₂ → x = v₁ ∨ x = r₀ ∨ x = v₂ ∨ x ∈ L₀) :
    T.IsContained G := by
  rcases le_total L₁.card L₂.card with hle | hle
  · exact isContained_of_three_star_core_of_le hG hT hcardV L₁ L₂ L₀ hdisj12 hdisj10 hdisj20
      hv₁ hr₀ hv₂ hv₁_not_L₀ hr₀_not_L₀ hv₂_not_L₀ hv₁_ne_r₀ hv₂_ne_r₀ hv₁_ne_v₂ hle
      hL₁ hL₂ hL₀ hv₁_core hv₂_core hcov
  · rw [Finset.union_comm] at hv₁ hr₀ hv₂
    exact isContained_of_three_star_core_of_le hG hT hcardV L₂ L₁ L₀ hdisj12.symm hdisj20 hdisj10
      hv₂ hr₀ hv₁ hv₂_not_L₀ hr₀_not_L₀ hv₁_not_L₀ hv₂_ne_r₀ hv₁_ne_r₀ hv₁_ne_v₂.symm hle
      hL₂ hL₁ hL₀
      (fun w hw => hv₂_core w (Finset.union_comm L₂ L₁ ▸ hw))
      (fun w hw => hv₁_core w (Finset.union_comm L₂ L₁ ▸ hw))
      (fun x hx => by
        rcases hcov x (Finset.union_comm L₂ L₁ ▸ hx) with rfl | rfl | rfl | hx₀
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr hx₀)))

/-- **Bare-Stem Prefix Reversal (`★★★_BARE-STEM-PREFIX`):**
Suppose `p : Fin (d + 1) ↪ {x : V | x ∉ L₁ ∪ L₂}` is a bare stem starting at `p 0 = ⟨v₁, hv₁⟩` such that
`⟨v₂, hv₂⟩` does not lie among the first `d` vertices `p (i.castSucc)` (`i : Fin d`).
Then for every `i : Fin d`, if `G.Adj (φ ⟨v₁, hv₁⟩) (φ (p i.succ))`, we have `φ (p i.castSucc) ∈ S`. -/
theorem mem_shadow_of_reverseBareStemPrefix {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {d : ℕ} (p : Fin (d + 1) ↪ {x : V | x ∉ L₁ ∪ L₂})
    (hp₀ : p 0 = ⟨v₁, hv₁⟩)
    (hv₂_stem : ∀ m : Fin d, p m.castSucc ≠ ⟨v₂, hv₂⟩)
    (h_path_adj : ∀ a b : Fin (d + 1),
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p a) (p b) ↔
        (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ))
    (h_stem_int : ∀ (m : Fin d) (w : {x : V | x ∉ L₁ ∪ L₂}),
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p m.castSucc) w → w ∈ Finset.univ.image p)
    (i : Fin d)
    (hadj : G.Adj (φ ⟨v₁, hv₁⟩) (φ (p i.succ))) :
    φ (p i.castSucc) ∈ S := by
  let q : Fin (i.val + 1) ↪ {x : V | x ∉ L₁ ∪ L₂} :=
    ⟨fun j => p ⟨j.val, by omega⟩, fun j₁ j₂ h => by
      have hp_eq := p.injective h
      exact Fin.ext (Fin.mk.inj_iff.mp hp_eq)⟩
  have hq_last : q (Fin.last i.val) = p i.castSucc := rfl
  rw [← hq_last]
  apply mem_shadow_of_reverseBareLimb hS φ hcard q
  · exact hp₀
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact hv₂_stem ⟨j.val, by omega⟩ hj
  · intro j hj w hadj_jw
    have hj_lt : j.val < i.val := by
      by_contra hge
      apply hj
      ext
      simp only [Fin.val_last]
      omega
    have hw_mem : w ∈ Finset.univ.image p := h_stem_int ⟨j.val, by omega⟩ w hadj_jw
    rcases Finset.mem_image.mp hw_mem with ⟨k, _, rfl⟩
    have hstep := (h_path_adj ⟨j.val, by omega⟩ k).mp hadj_jw
    dsimp only at hstep
    have hk_le : k.val ≤ i.val := by omega
    exact Finset.mem_image.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩
  · intro j₁ j₂ hadj₁₂
    have hstep := (h_path_adj ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩).mp hadj₁₂
    dsimp only at hstep
    apply (h_path_adj ⟨j₁.rev.val, by omega⟩ ⟨j₂.rev.val, by omega⟩).mpr
    dsimp only
    simp only [Fin.val_rev]
    omega
  · intro y hy_notMem hadj_y
    have hy_mem : y ∈ Finset.univ.image p := h_stem_int i y hadj_y
    rcases Finset.mem_image.mp hy_mem with ⟨k, _, rfl⟩
    have hstep := (h_path_adj i.castSucc k).mp hadj_y
    simp only [Fin.val_castSucc] at hstep
    have hk_gt : i.val < k.val := by
      by_contra hle
      exact hy_notMem (Finset.mem_image.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩)
    have hk_eq : k = i.succ := by
      ext
      simp only [Fin.val_succ]
      omega
    subst hk_eq
    change G.Adj (φ (p 0)) (φ (p i.succ))
    rw [hp₀]
    exact hadj

/-- **Tree-Level Shift-Injection Bound (`★★★_TREE-SHIFT-BOUND`):**
Given a copy `φ : Copy T' G` on `V'`, a shadow `S : Finset (Fin n)`, an exception set `E' : Finset V'`,
and a shift map `c : V' → V'` that is injective on `U' = {x ≠ v₁' | φ x ∈ N_G(φ v₁') \ S ∧ x ∉ E'}`,
avoids `v₁'`, and satisfies `G.Adj (φ v₁') (φ (c x)) → φ x ∈ S` on `U'`, we have
`|((N_G(φ v₁') ∩ W₀) \ S)| ≤ |W₀ \ N_G(φ v₁')| + |E'|`. -/
theorem card_sdiff_le_of_tree_shift {V' : Type*} [Fintype V'] [DecidableEq V'] {n : ℕ}
    {T' : SimpleGraph V'} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (φ : Copy T' G) (v₁' : V') (S : Finset (Fin n)) (E' : Finset V')
    (c : V' → V')
    (hinj : Set.InjOn c
      (((Finset.univ.erase v₁').filter (fun x => G.Adj (φ v₁') (φ x) ∧ φ x ∉ S) \ E') : Finset V'))
    (hc_ne : ∀ x ∈ ((Finset.univ.erase v₁').filter (fun x => G.Adj (φ v₁') (φ x) ∧ φ x ∉ S)) \ E',
      c x ≠ v₁')
    (hc_imp : ∀ x ∈ ((Finset.univ.erase v₁').filter (fun x => G.Adj (φ v₁') (φ x) ∧ φ x ∉ S)) \ E',
      G.Adj (φ v₁') (φ (c x)) → φ x ∈ S) :
    ((G.neighborFinset (φ v₁') ∩ (Finset.univ.image φ).erase (φ v₁')) \ S).card ≤
      ((Finset.univ.image φ).erase (φ v₁') \ G.neighborFinset (φ v₁')).card + E'.card := by
  classical
  set w := φ v₁'
  set W₀ := (Finset.univ.image φ).erase w
  set N := G.neighborFinset w
  set A' := (Finset.univ.erase v₁').filter (fun x => G.Adj w (φ x) ∧ φ x ∉ S)
  set M' := (Finset.univ.erase v₁').filter (fun x => ¬ G.Adj w (φ x))
  have hφ_inj : Function.Injective φ := φ.injective
  have hA'_img : A'.image φ = (N ∩ W₀) \ S := by
    ext z
    simp only [A', W₀, N, w, Finset.mem_image, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, true_and, and_true, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset]
    constructor
    · rintro ⟨x, ⟨hx_ne, hadj, hnotS⟩, rfl⟩
      exact ⟨⟨hadj, fun h => hx_ne (hφ_inj h), x, rfl⟩, hnotS⟩
    · rintro ⟨⟨hadj, hz_ne, x, rfl⟩, hnotS⟩
      exact ⟨x, ⟨fun h => hz_ne (congrArg φ h), hadj, hnotS⟩, rfl⟩
  have hM'_img : M'.image φ = W₀ \ N := by
    ext z
    simp only [M', W₀, N, w, Finset.mem_image, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, true_and, and_true, Finset.mem_sdiff, G.mem_neighborFinset]
    constructor
    · rintro ⟨x, ⟨hx_ne, hnotAdj⟩, rfl⟩
      exact ⟨⟨fun h => hx_ne (hφ_inj h), x, rfl⟩, hnotAdj⟩
    · rintro ⟨⟨hz_ne, x, rfl⟩, hnotAdj⟩
      exact ⟨x, ⟨fun h => hz_ne (congrArg φ h), hnotAdj⟩, rfl⟩
  have hA'_card : ((N ∩ W₀) \ S).card = A'.card := by
    rw [← hA'_img, Finset.card_image_of_injective _ hφ_inj]
  have hM'_card : (W₀ \ N).card = M'.card := by
    rw [← hM'_img, Finset.card_image_of_injective _ hφ_inj]
  have hU'_le_M' : (A' \ E').card ≤ M'.card := by
    apply Finset.card_le_card_of_injOn c
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      rw [Finset.mem_filter, Finset.mem_erase]
      have hxA : x ∈ A' := (Finset.mem_sdiff.mp hx).1
      rw [Finset.mem_filter] at hxA
      exact ⟨⟨hc_ne x hx, Finset.mem_univ _⟩, fun hadj => hxA.2.2 (hc_imp x hx hadj)⟩
    · exact hinj
  have hA'_le : A'.card ≤ (A' \ E').card + E'.card := Finset.card_le_card_sdiff_add_card
  omega

/-- Shift map along a bare stem `p : Fin (d + 1) ↪ V'`, sending `p i.castSucc ↦ p i.succ`
for `i : Fin d` and fixing all other vertices. -/
noncomputable def stemShift {V' : Type*} [DecidableEq V'] {d : ℕ} (p : Fin (d + 1) ↪ V') (x : V') : V' :=
  if h : ∃ i : Fin d, p i.castSucc = x then p (Classical.choose h).succ else x

@[simp]
theorem stemShift_apply_castSucc {V' : Type*} [DecidableEq V'] {d : ℕ}
    (p : Fin (d + 1) ↪ V') (i : Fin d) :
    stemShift p (p i.castSucc) = p i.succ := by
  have hx : ∃ j : Fin d, p j.castSucc = p i.castSucc := ⟨i, rfl⟩
  unfold stemShift
  rw [dif_pos hx]
  have hspec := Classical.choose_spec hx
  have heq : Classical.choose hx = i := Fin.castSucc_inj.mp (p.injective hspec)
  rw [heq]

@[simp]
theorem stemShift_apply_notMem {V' : Type*} [DecidableEq V'] {d : ℕ}
    (p : Fin (d + 1) ↪ V') {x : V'} (hx : ∀ i : Fin d, p i.castSucc ≠ x) :
    stemShift p x = x := by
  have hnot : ¬ ∃ i : Fin d, p i.castSucc = x := fun ⟨i, hi⟩ => hx i hi
  unfold stemShift
  rw [dif_neg hnot]

/-- **Bare-Path Collapse Theorem (`★★★_BARE-PATH-COLLAPSE`):**
Suppose `T₁₂ = T \ (L₁ ∪ L₂)` is a bare path `p 0 - p 1 - ... - p d` from `v₁ = p 0` to `v₂ = p (Fin.last d)`
with `L₁.card ≤ L₂.card`. If `moveLeaves T L₁ v₂` is contained in `G`, then `T` is contained in `G`. -/
theorem isContained_of_bare_path_moveLeaves {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1)
    {v₁ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂) (hv_ne : v₁ ≠ v₂)
    (hL_le : L₁.card ≤ L₂.card)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    {d : ℕ} (p : Fin (d + 1) ↪ {x : V | x ∉ L₁ ∪ L₂})
    (hp₀ : p 0 = ⟨v₁, hv₁⟩)
    (hp_last : p (Fin.last d) = ⟨v₂, hv₂⟩)
    (h_path_adj : ∀ a b : Fin (d + 1),
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p a) (p b) ↔
        (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ))
    (hcov : ∀ w : {x : V | x ∉ L₁ ∪ L₂}, w ∈ Finset.univ.image p)
    (hmove : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G) :
    T.IsContained G := by
  classical
  by_contra hnot
  rcases two_star_moveLeaves_witness hG hcardV hnot L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂ hmove
    with ⟨S, φ, hS_mem, _, hcard_v₂, _, hineq⟩
  have hv₂_stem : ∀ m : Fin d, p m.castSucc ≠ ⟨v₂, hv₂⟩ := by
    intro m hm
    rw [← hp_last] at hm
    have h_eq := p.injective hm
    have : m.val < d := m.isLt
    have : (m.castSucc : ℕ) = (Fin.last d : ℕ) := congrArg Fin.val h_eq
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  have hx_castSucc : ∀ x : {x : V | x ∉ L₁ ∪ L₂}, x ≠ ⟨v₂, hv₂⟩ → ∃ i : Fin d, p i.castSucc = x := by
    intro x hx_ne
    rcases Finset.mem_image.mp (hcov x) with ⟨k, _, rfl⟩
    have hk_ne : k ≠ Fin.last d := fun h => hx_ne (h ▸ hp_last)
    have hk_lt : k.val < d := by
      by_contra hge
      apply hk_ne
      ext
      simp only [Fin.val_last]
      omega
    exact ⟨⟨k.val, hk_lt⟩, rfl⟩
  have hshift_bound := card_sdiff_le_of_tree_shift φ ⟨v₁, hv₁⟩ S ({⟨v₂, hv₂⟩} : Finset _) (stemShift p)
    (by
      intro x₁ hx₁ x₂ hx₂ h_eq
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton] at hx₁ hx₂
      rcases hx_castSucc x₁ hx₁.2 with ⟨i₁, rfl⟩
      rcases hx_castSucc x₂ hx₂.2 with ⟨i₂, rfl⟩
      rw [stemShift_apply_castSucc, stemShift_apply_castSucc] at h_eq
      have hi : i₁ = i₂ := Fin.succ_inj.mp (p.injective h_eq)
      rw [hi])
    (by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      rcases hx_castSucc x hx.2 with ⟨i, rfl⟩
      rw [stemShift_apply_castSucc, ← hp₀]
      intro h_eq
      exact Fin.succ_ne_zero i (p.injective h_eq))
    (by
      intro x hx hadj
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
      rcases hx_castSucc x hx.2 with ⟨i, rfl⟩
      rw [stemShift_apply_castSucc] at hadj
      exact mem_shadow_of_reverseBareStemPrefix hS_mem φ hcard_v₂ p hp₀ hv₂_stem h_path_adj
        (fun _ w _ => hcov w) i hadj)
  simp only [Finset.card_singleton] at hshift_bound
  omega

/-- Helper for `isContained_of_double_broom` when `L₁.card ≤ L₂.card` and the induction hypothesis holds for `d`. -/
theorem isContained_of_double_broom_of_le {V : Type*} [Fintype V] [DecidableEq V] {n k d : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    (ih : ∀ {T' : SimpleGraph V}, T'.IsTree →
      ∀ (L₁' L₂' : Finset V), Disjoint L₁' L₂' →
      ∀ (p' : Fin (d + 1) ↪ V),
      (∀ a : Fin (d + 1), p' a ∉ L₁' ∪ L₂') →
      (∀ l ∈ L₁', ∀ w : V, T'.Adj l w ↔ w = p' 0) →
      (∀ l ∈ L₂', ∀ w : V, T'.Adj l w ↔ w = p' (Fin.last d)) →
      (∀ a b : Fin (d + 1), T'.Adj (p' a) (p' b) ↔ (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) →
      (∀ x : V, x ∉ L₁' ∪ L₂' → x ∈ Finset.univ.image p') →
      T'.IsContained G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂) (hL_le : L₁.card ≤ L₂.card)
    (p : Fin (d + 2) ↪ V)
    (hp_notMem : ∀ a : Fin (d + 2), p a ∉ L₁ ∪ L₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = p 0)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = p (Fin.last (d + 1)))
    (h_path_adj : ∀ a b : Fin (d + 2),
      T.Adj (p a) (p b) ↔ (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ))
    (hcov : ∀ x : V, x ∉ L₁ ∪ L₂ → x ∈ Finset.univ.image p) :
    T.IsContained G := by
  classical
  let v₁ := p 0
  let v₂ := p (Fin.last (d + 1))
  have hv₁ : v₁ ∉ L₁ ∪ L₂ := hp_notMem 0
  have hv₂ : v₂ ∉ L₁ ∪ L₂ := hp_notMem (Fin.last (d + 1))
  have hv_ne : v₁ ≠ v₂ := fun h => by
    have h0 : ((0 : Fin (d + 2)) : ℕ) = (Fin.last (d + 1) : ℕ) := congrArg Fin.val (p.injective h)
    simp only [Fin.val_zero, Fin.val_last] at h0
    omega
  have hv₁_L₁ : v₁ ∉ L₁ := fun h => hv₁ (Finset.mem_union_left L₂ h)
  have hv₂_L₁ : v₂ ∉ L₁ := fun h => hv₂ (Finset.mem_union_left L₂ h)
  let T' := moveLeaves T L₁ v₂ hv₂_L₁
  have hT' : T'.IsTree := isTree_moveLeaves hT L₁ hv₁_L₁ hv₂_L₁ hL₁
  let L₁' : Finset V := {v₁}
  let L₂' : Finset V := L₁ ∪ L₂
  let p' : Fin (d + 1) ↪ V :=
    ⟨fun a => p a.succ, fun a₁ a₂ h => Fin.succ_inj.mp (p.injective h)⟩
  have hmove : T'.IsContained G := by
    apply ih hT' L₁' L₂' (Finset.disjoint_singleton_left.mpr hv₁) p'
    · intro a ha
      rw [Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with h_eq | ha12
      · exact Fin.succ_ne_zero a (p.injective h_eq)
      · exact hp_notMem a.succ ha12
    · intro l hl w
      rw [Finset.mem_singleton] at hl
      subst hl
      change T'.Adj v₁ w ↔ w = p (0 : Fin (d + 1)).succ
      by_cases hw : w ∈ L₁
      · rw [T'.adj_comm, moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hw]
        exact ⟨fun h => False.elim (hv_ne h),
          fun h => False.elim (hp_notMem ((0 : Fin (d + 1)).succ) (Finset.mem_union_left L₂ (h ▸ hw)))⟩
      · rw [moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ hv₁_L₁ hw]
        by_cases hw2 : w ∈ L₂
        · exact ⟨fun hadj => False.elim (hv_ne ((hL₂ w hw2 v₁).mp hadj.symm)),
            fun h => False.elim (hp_notMem ((0 : Fin (d + 1)).succ) (Finset.mem_union_right L₁ (h ▸ hw2)))⟩
        · have hw12 : w ∉ L₁ ∪ L₂ := by simp [hw, hw2]
          rcases Finset.mem_image.mp (hcov w hw12) with ⟨b, _, rfl⟩
          rw [h_path_adj 0 b]
          constructor
          · intro hstep
            have hb : b = (0 : Fin (d + 1)).succ := by
              ext
              simp only [Fin.val_succ, Fin.val_zero] at hstep ⊢
              omega
            exact congrArg p hb
          · intro h_eq
            have hb : b = (0 : Fin (d + 1)).succ := p.injective h_eq
            subst hb
            left
            rfl
    · intro l hl w
      have hp'_last : p' (Fin.last d) = v₂ := by
        change p (Fin.last d).succ = p (Fin.last (d + 1))
        rw [Fin.succ_last]
      rw [hp'_last]
      rw [Finset.mem_union] at hl
      rcases hl with hl₁ | hl₂
      · exact moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hl₁ w
      · have hl_not_L₁ : l ∉ L₁ := Finset.disjoint_right.mp hdisj hl₂
        by_cases hw : w ∈ L₁
        · rw [T'.adj_comm, moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hw]
          exact ⟨fun h => False.elim (hv₂ (Finset.mem_union_right L₁ (h ▸ hl₂))),
            fun h => False.elim (hv₂_L₁ (h ▸ hw))⟩
        · rw [moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ hl_not_L₁ hw]
          exact hL₂ l hl₂ w
    · intro a b
      have ha_not_L₁ : p' a ∉ L₁ := fun h => hp_notMem a.succ (Finset.mem_union_left L₂ h)
      have hb_not_L₁ : p' b ∉ L₁ := fun h => hp_notMem b.succ (Finset.mem_union_left L₂ h)
      rw [moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ ha_not_L₁ hb_not_L₁]
      change T.Adj (p a.succ) (p b.succ) ↔ _
      rw [h_path_adj a.succ b.succ]
      simp only [Fin.val_succ]
      omega
    · intro x hx
      rw [Finset.mem_union, Finset.mem_singleton, not_or] at hx
      rcases Finset.mem_image.mp (hcov x hx.2) with ⟨b, _, rfl⟩
      have hb_ne : b ≠ 0 := fun h => hx.1 (congrArg p h)
      rcases Fin.eq_succ_of_ne_zero hb_ne with ⟨a, rfl⟩
      exact Finset.mem_image_of_mem p' (Finset.mem_univ a)
  let p_sub : Fin (d + 2) ↪ {x : V | x ∉ L₁ ∪ L₂} :=
    ⟨fun a => ⟨p a, hp_notMem a⟩, fun a₁ a₂ h => p.injective (congrArg Subtype.val h)⟩
  exact isContained_of_bare_path_moveLeaves hG hcardV L₁ L₂ hdisj hv₁ hv₂ hv_ne hL_le hL₁ hL₂
    p_sub rfl rfl (fun a b => h_path_adj a b)
    (fun ⟨w, hw⟩ => by
      rcases Finset.mem_image.mp (hcov w hw) with ⟨a, _, rfl⟩
      exact Finset.mem_image_of_mem p_sub (Finset.mem_univ a))
    hmove

/-- **Double-Broom Theorem (all diameters `d + 2`):**
Every double broom (whose non-leaf core is a path `p 0 - p 1 - ... - p d` with leaf sets `L₁` at `p 0`
and `L₂` at `p (Fin.last d)`) is contained in `G`. Includes all stars, double stars, brooms, and paths `P_{k+1}`. -/
theorem isContained_of_double_broom {V : Type*} [Fintype V] [DecidableEq V] {n k d : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (p : Fin (d + 1) ↪ V)
    (hp_notMem : ∀ a : Fin (d + 1), p a ∉ L₁ ∪ L₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = p 0)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = p (Fin.last d))
    (h_path_adj : ∀ a b : Fin (d + 1),
      T.Adj (p a) (p b) ↔ (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ))
    (hcov : ∀ x : V, x ∉ L₁ ∪ L₂ → x ∈ Finset.univ.image p) :
    T.IsContained G := by
  classical
  induction d generalizing T L₁ L₂ with
  | zero =>
    have hsub : Finset.univ.filter (fun x : V => x ∉ L₁ ∪ L₂) ⊆ ({p 0} : Finset V) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases Finset.mem_image.mp (hcov x hx.2) with ⟨a, _, rfl⟩
      rw [Fin.eq_zero a]
      exact Finset.mem_singleton_self _
    have hcard_core : (Finset.univ.filter (fun x : V => x ∉ L₁ ∪ L₂)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hpart := Finset.card_filter_add_card_filter_not (fun x : V => x ∉ L₁ ∪ L₂) (s := Finset.univ)
    simp only [not_not, Finset.card_univ, hcardV] at hpart
    have hfilter_union : (Finset.univ.filter (fun x : V => x ∈ L₁ ∪ L₂)) = L₁ ∪ L₂ := by
      ext x; simp
    rw [hfilter_union] at hpart
    apply isContained_of_star_card_le hG hT hcardV (L₁ ∪ L₂) (hp_notMem 0) _ (by omega)
    intro l hl w
    rw [Finset.mem_union] at hl
    rcases hl with hl₁ | hl₂
    · exact hL₁ l hl₁ w
    · exact hL₂ l hl₂ w
  | succ d ih =>
    rcases le_total L₁.card L₂.card with hle | hle
    · exact isContained_of_double_broom_of_le hG
        (fun hT' L₁' L₂' hdisj' p' hp' hL₁' hL₂' hadj' hcov' =>
          ih hT' L₁' L₂' hdisj' p' hp' hL₁' hL₂' hadj' hcov')
        hT hcardV L₁ L₂ hdisj hle p hp_notMem hL₁ hL₂ h_path_adj hcov
    · let p_rev : Fin (d + 2) ↪ V :=
        ⟨fun a => p a.rev, fun a₁ a₂ h => Fin.rev_inj.mp (p.injective h)⟩
      have hp_rev_zero : p_rev 0 = p (Fin.last (d + 1)) := by
        change p (0 : Fin (d + 2)).rev = p (Fin.last (d + 1))
        rw [Fin.rev_zero]
      have hp_rev_last : p_rev (Fin.last (d + 1)) = p 0 := by
        change p (Fin.last (d + 1)).rev = p 0
        rw [Fin.rev_last]
      exact isContained_of_double_broom_of_le hG
        (fun hT' L₁' L₂' hdisj' p' hp' hL₁' hL₂' hadj' hcov' =>
          ih hT' L₁' L₂' hdisj' p' hp' hL₁' hL₂' hadj' hcov')
        hT hcardV L₂ L₁ hdisj.symm hle p_rev
        (fun a => Finset.union_comm L₁ L₂ ▸ hp_notMem a.rev)
        (by rw [hp_rev_zero]; exact hL₂)
        (by rw [hp_rev_last]; exact hL₁)
        (fun a b => by
          change T.Adj (p a.rev) (p b.rev) ↔ _
          rw [h_path_adj a.rev b.rev]
          simp only [Fin.val_rev]
          omega)
        (fun x hx => by
          rcases Finset.mem_image.mp (hcov x (Finset.union_comm L₂ L₁ ▸ hx)) with ⟨a, _, rfl⟩
          exact Finset.mem_image.mpr ⟨a.rev, Finset.mem_univ _, by
            change p a.rev.rev = p a
            rw [Fin.rev_rev]⟩)

/-
## 5. Equal-Length Bare-Stem / Subtree Swap (`★★★_BARE-STEM-SWAP`)
-/

/-- Involution swapping `p i ↔ q i` for two disjoint embeddings `p, q : Fin d ↪ V'` and fixing all other vertices. -/
noncomputable def swapStemsFun {V' : Type*} [DecidableEq V'] {d : ℕ}
    (p q : Fin d ↪ V') (x : V') : V' :=
  if hp : x ∈ Finset.univ.image p then
    q (Classical.choose (Finset.mem_image.mp hp))
  else if hq : x ∈ Finset.univ.image q then
    p (Classical.choose (Finset.mem_image.mp hq))
  else x

@[simp]
theorem swapStemsFun_apply_left {V' : Type*} [DecidableEq V'] {d : ℕ}
    {p q : Fin d ↪ V'} (i : Fin d) :
    swapStemsFun p q (p i) = q i := by
  have hp : p i ∈ Finset.univ.image p := Finset.mem_image_of_mem p (Finset.mem_univ i)
  unfold swapStemsFun
  rw [dif_pos hp]
  have hspec := (Classical.choose_spec (Finset.mem_image.mp hp)).2
  have heq : Classical.choose (Finset.mem_image.mp hp) = i := p.injective hspec
  rw [heq]

@[simp]
theorem swapStemsFun_apply_right {V' : Type*} [DecidableEq V'] {d : ℕ}
    {p q : Fin d ↪ V'} (hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q)) (i : Fin d) :
    swapStemsFun p q (q i) = p i := by
  have hq : q i ∈ Finset.univ.image q := Finset.mem_image_of_mem q (Finset.mem_univ i)
  have hp : q i ∉ Finset.univ.image p := Finset.disjoint_right.mp hdisj hq
  unfold swapStemsFun
  rw [dif_neg hp, dif_pos hq]
  have hspec := (Classical.choose_spec (Finset.mem_image.mp hq)).2
  have heq : Classical.choose (Finset.mem_image.mp hq) = i := q.injective hspec
  rw [heq]

@[simp]
theorem swapStemsFun_apply_notMem {V' : Type*} [DecidableEq V'] {d : ℕ}
    {p q : Fin d ↪ V'} {x : V'} (hp : x ∉ Finset.univ.image p) (hq : x ∉ Finset.univ.image q) :
    swapStemsFun p q x = x := by
  unfold swapStemsFun
  rw [dif_neg hp, dif_neg hq]

theorem swapStemsFun_involutive {V' : Type*} [DecidableEq V'] {d : ℕ}
    {p q : Fin d ↪ V'} (hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q)) :
    Function.Involutive (swapStemsFun p q) := by
  intro x
  by_cases hp : x ∈ Finset.univ.image p
  · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rw [swapStemsFun_apply_left, swapStemsFun_apply_right hdisj]
  · by_cases hq : x ∈ Finset.univ.image q
    · rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      rw [swapStemsFun_apply_right hdisj, swapStemsFun_apply_left]
    · rw [swapStemsFun_apply_notMem hp hq, swapStemsFun_apply_notMem hp hq]

noncomputable def swapStemsEquiv {V' : Type*} [DecidableEq V'] {d : ℕ}
    {p q : Fin d ↪ V'} (hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q)) : V' ≃ V' where
  toFun := swapStemsFun p q
  invFun := swapStemsFun p q
  left_inv := swapStemsFun_involutive hdisj
  right_inv := swapStemsFun_involutive hdisj

@[simp]
theorem swapStemsEquiv_apply_left {V' : Type*} [DecidableEq V'] {d : ℕ}
    {p q : Fin d ↪ V'} (hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q)) (i : Fin d) :
    swapStemsEquiv hdisj (p i) = q i :=
  swapStemsFun_apply_left i

@[simp]
theorem swapStemsEquiv_apply_right {V' : Type*} [DecidableEq V'] {d : ℕ}
    {p q : Fin d ↪ V'} (hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q)) (i : Fin d) :
    swapStemsEquiv hdisj (q i) = p i :=
  swapStemsFun_apply_right hdisj i

@[simp]
theorem swapStemsEquiv_apply_notMem {V' : Type*} [DecidableEq V'] {d : ℕ}
    {p q : Fin d ↪ V'} (hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q))
    {x : V'} (hp : x ∉ Finset.univ.image p) (hq : x ∉ Finset.univ.image q) :
    swapStemsEquiv hdisj x = x :=
  swapStemsFun_apply_notMem hp hq

/-- **Equal-Length Bare-Stem / Subtree Swap (`★★★_BARE-STEM-SWAP`):**
Swapping two disjoint `d`-tuples `p, q : Fin d ↪ V'` in `T'` produces a valid copy of `T'` in `G`
whenever `p` and `q` induce isomorphic subgraphs, every external neighbor of `p i` is a shared
external neighbor of `q i`, and every external neighbor `y` of `q i` is either a shared external
neighbor of `p i` in `T'` or satisfies `G.Adj (ψ (p i)) (ψ y)`. -/
noncomputable def copyCompSwapBareStems {V' W : Type*} [DecidableEq V']
    {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) {d : ℕ} (p q : Fin d ↪ V')
    (hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q))
    (h_iso : ∀ i j : Fin d, T'.Adj (p i) (p j) ↔ T'.Adj (q i) (q j))
    (hp_ext : ∀ (i : Fin d) (y : V'), y ∉ Finset.univ.image p → T'.Adj (p i) y →
      T'.Adj (q i) y ∧ y ∉ Finset.univ.image q)
    (hq_ext : ∀ (i : Fin d) (y : V'), y ∉ Finset.univ.image q → T'.Adj (q i) y →
      (T'.Adj (p i) y ∨ G.Adj (ψ (p i)) (ψ y)) ∧ y ∉ Finset.univ.image p) :
    Copy T' G :=
  copyCompEquivOfAdj ψ (swapStemsEquiv hdisj) (by
    intro a b hab
    by_cases hap : a ∈ Finset.univ.image p
    · rcases Finset.mem_image.mp hap with ⟨i, _, rfl⟩
      by_cases hbp : b ∈ Finset.univ.image p
      · rcases Finset.mem_image.mp hbp with ⟨j, _, rfl⟩
        rw [swapStemsEquiv_apply_left, swapStemsEquiv_apply_left]
        exact ψ.toHom.map_adj ((h_iso i j).mp hab)
      · rcases hp_ext i b hbp hab with ⟨hadj_q, hbq⟩
        rw [swapStemsEquiv_apply_left, swapStemsEquiv_apply_notMem hdisj hbp hbq]
        exact ψ.toHom.map_adj hadj_q
    · by_cases haq : a ∈ Finset.univ.image q
      · rcases Finset.mem_image.mp haq with ⟨i, _, rfl⟩
        by_cases hbq : b ∈ Finset.univ.image q
        · rcases Finset.mem_image.mp hbq with ⟨j, _, rfl⟩
          rw [swapStemsEquiv_apply_right, swapStemsEquiv_apply_right]
          exact ψ.toHom.map_adj ((h_iso i j).mpr hab)
        · rcases hq_ext i b hbq hab with ⟨hadj_or, hbp⟩
          rw [swapStemsEquiv_apply_right, swapStemsEquiv_apply_notMem hdisj hbp hbq]
          rcases hadj_or with hadj_p | hadj_G
          · exact ψ.toHom.map_adj hadj_p
          · exact hadj_G
      · by_cases hbp : b ∈ Finset.univ.image p
        · rcases Finset.mem_image.mp hbp with ⟨j, _, rfl⟩
          rcases hp_ext j a hap hab.symm with ⟨hadj_q, _⟩
          rw [swapStemsEquiv_apply_notMem hdisj hap haq, swapStemsEquiv_apply_left]
          exact (ψ.toHom.map_adj hadj_q).symm
        · by_cases hbq : b ∈ Finset.univ.image q
          · rcases Finset.mem_image.mp hbq with ⟨j, _, rfl⟩
            rcases hq_ext j a haq hab.symm with ⟨hadj_or, _⟩
            rw [swapStemsEquiv_apply_notMem hdisj hap haq, swapStemsEquiv_apply_right]
            rcases hadj_or with hadj_p | hadj_G
            · exact (ψ.toHom.map_adj hadj_p).symm
            · exact hadj_G.symm
          · rw [swapStemsEquiv_apply_notMem hdisj hap haq, swapStemsEquiv_apply_notMem hdisj hbp hbq]
            exact ψ.toHom.map_adj hab)

theorem mem_shadow_of_swapBareStems {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {d : ℕ} (p q : Fin (d + 1) ↪ {x : V | x ∉ L₁ ∪ L₂})
    (hp₀ : p 0 = ⟨v₁, hv₁⟩)
    (hdisj : Disjoint (Finset.univ.image p) (Finset.univ.image q))
    (hv₂_p : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ∉ Finset.univ.image p)
    (hv₂_q : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ∉ Finset.univ.image q)
    (h_iso : ∀ i j : Fin (d + 1),
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i) (p j) ↔
        (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (q i) (q j))
    (hp_ext : ∀ (i : Fin (d + 1)) (y : {x : V | x ∉ L₁ ∪ L₂}), y ∉ Finset.univ.image p →
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i) y →
        (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (q i) y ∧ y ∉ Finset.univ.image q)
    (hq_ext : ∀ (i : Fin (d + 1)) (y : {x : V | x ∉ L₁ ∪ L₂}), y ∉ Finset.univ.image q →
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (q i) y →
        ((T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i) y ∨ G.Adj (φ (p i)) (φ y)) ∧ y ∉ Finset.univ.image p) :
    φ (q 0) ∈ S := by
  let φ' := copyCompSwapBareStems φ p q hdisj h_iso hp_ext hq_ext
  have himg : Finset.univ.image φ' = Finset.univ.image φ :=
    image_univ_comp_equiv φ (swapStemsEquiv hdisj)
  have hv₂_eq : φ' ⟨v₂, hv₂⟩ = φ ⟨v₂, hv₂⟩ := by
    change φ (swapStemsEquiv hdisj ⟨v₂, hv₂⟩) = φ ⟨v₂, hv₂⟩
    rw [swapStemsEquiv_apply_notMem hdisj hv₂_p hv₂_q]
  have h_apply : φ' ⟨v₁, hv₁⟩ = φ (q 0) := by
    change φ (swapStemsEquiv hdisj ⟨v₁, hv₁⟩) = φ (q 0)
    rw [← hp₀, swapStemsEquiv_apply_left]
  rw [← h_apply]
  apply hS φ'
  rw [himg, hv₂_eq]
  exact hcard

/-- **Conjunctive Parent-Map Shift Bound (`★★★_PARENT-MAP-SHIFT`):**
Suppose `parent : V' → V'` is any function on `V'`, and for every `x ∉ {v₁'} ∪ E'`,
if `φ v₁'` is adjacent in `G` to `φ y` for every `y ≠ v₁'` with `parent y = x`, then `φ x ∈ S`.
Then `|((N_G(φ v₁') ∩ W₀) \ S)| ≤ |W₀ \ N_G(φ v₁')| + |E'|`. -/
theorem card_sdiff_le_of_parent_map {V' : Type*} [Fintype V'] [DecidableEq V'] {n : ℕ}
    {T' : SimpleGraph V'} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (φ : Copy T' G) (v₁' : V') (S : Finset (Fin n)) (E' : Finset V')
    (parent : V' → V')
    (h_conj : ∀ x : V', x ≠ v₁' → x ∉ E' → G.Adj (φ v₁') (φ x) →
      (∀ y : V', y ≠ v₁' → parent y = x → G.Adj (φ v₁') (φ y)) → φ x ∈ S) :
    ((G.neighborFinset (φ v₁') ∩ (Finset.univ.image φ).erase (φ v₁')) \ S).card ≤
      ((Finset.univ.image φ).erase (φ v₁') \ G.neighborFinset (φ v₁')).card + E'.card := by
  classical
  let P (x y : V') : Prop := y ≠ v₁' ∧ parent y = x ∧ ¬ G.Adj (φ v₁') (φ y)
  let c (x : V') : V' := if h : ∃ y : V', P x y then Classical.choose h else x
  have hP_of_mem : ∀ x ∈ ((Finset.univ.erase v₁').filter (fun x => G.Adj (φ v₁') (φ x) ∧ φ x ∉ S)) \ E',
      ∃ y : V', P x y := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase] at hx
    by_contra hno
    have hall : ∀ y : V', y ≠ v₁' → parent y = x → G.Adj (φ v₁') (φ y) := by
      intro y hy_ne hpy
      by_contra hnotAdj
      exact hno ⟨y, hy_ne, hpy, hnotAdj⟩
    exact hx.1.2.2 (h_conj x hx.1.1.1 hx.2 hx.1.2.1 hall)
  apply card_sdiff_le_of_tree_shift φ v₁' S E' c
  · intro x₁ hx₁ x₂ hx₂ h_eq
    have h₁ := hP_of_mem x₁ hx₁
    have h₂ := hP_of_mem x₂ hx₂
    have hc₁ : c x₁ = Classical.choose h₁ := dif_pos h₁
    have hc₂ : c x₂ = Classical.choose h₂ := dif_pos h₂
    have hp₁ : parent (c x₁) = x₁ := hc₁ ▸ (Classical.choose_spec h₁).2.1
    have hp₂ : parent (c x₂) = x₂ := hc₂ ▸ (Classical.choose_spec h₂).2.1
    exact hp₁.symm.trans ((congrArg parent h_eq).trans hp₂)
  · intro x hx
    have h := hP_of_mem x hx
    have hc : c x = Classical.choose h := dif_pos h
    exact hc ▸ (Classical.choose_spec h).1
  · intro x hx hadj
    have h := hP_of_mem x hx
    have hc : c x = Classical.choose h := dif_pos h
    exact False.elim ((Classical.choose_spec h).2.2 (hc ▸ hadj))

/-- **Target-Killer Principle (`★★★_TARGET-KILLER`):**
When `L₂ = ∅` (or more generally `L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ im(φ')).card`),
any copy `φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G` that maps `⟨v₁, hv₁⟩` to a vertex with at least
`L₁.card + L₂.card` external neighbors (such as `φ ⟨v₂, hv₂⟩` when `im(φ') = im(φ)`) immediately
extends to a copy of `T` in `G`. -/
theorem isContained_of_target_hit {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} (L₁ L₂ : Finset V)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard₁ : L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₁, hv₁⟩) \ Finset.univ.image φ').card)
    (hcard₂ : L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card) :
    T.IsContained G := by
  let e : {x : V | x ∉ L₂ ∪ L₁} ≃ {x : V | x ∉ L₁ ∪ L₂} :=
    Equiv.subtypeEquivRight (fun x => by simp [Finset.mem_union, or_comm])
  let φ'' : Copy (T.induce {x : V | x ∉ L₂ ∪ L₁}) G :=
    { toHom :=
        { toFun := fun x => φ' (e x)
          map_rel' := fun hab => φ'.toHom.map_adj hab }
      injective' := φ'.injective.comp e.injective }
  have himg : Finset.univ.image φ'' = Finset.univ.image φ' := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa [φ'', e] using hx⟩⟩
  have hv₁' : v₁ ∉ L₂ ∪ L₁ := Finset.union_comm L₁ L₂ ▸ hv₁
  have hv₂' : v₂ ∉ L₂ ∪ L₁ := Finset.union_comm L₁ L₂ ▸ hv₂
  have hφ''_v₁ : φ'' ⟨v₁, hv₁'⟩ = φ' ⟨v₁, hv₁⟩ := rfl
  have hφ''_v₂ : φ'' ⟨v₂, hv₂'⟩ = φ' ⟨v₂, hv₂⟩ := rfl
  exact ⟨extendCopyOfTwoStars L₂ L₁ hv₂' hv₁' hL₂ hL₁ φ''
    (by rw [himg, hφ''_v₂]; exact hcard₂)
    (by rw [himg, hφ''_v₁, add_comm]; exact hcard₁)⟩

/-- **General Parent-Map Move-Leaves Theorem (`★★★_PARENT-MAP-COLLAPSE`):**
Suppose moving a leaf set `L₁` of `v₁` to `v₂` yields a graph contained in `G`, and on
`V' = {x : V | x ∉ L₁ ∪ L₂}` there is a `parent : V' → V'` and an exception set `E' : Finset V'`
with `E'.card + L₁.card ≤ L₂.card + 1` such that for every copy `φ : Copy (T.induce V') G` and
shadow set `S` from `two_star_moveLeaves_witness`, every `x ∉ {⟨v₁, hv₁⟩} ∪ E'` whose `parent`-children
all lie in `N_G(φ ⟨v₁, hv₁⟩)` satisfies `φ x ∈ S ∨ T.IsContained G`. Then `T.IsContained G`. -/
theorem isContained_of_parent_map_moveLeaves {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1)
    {v₁ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂) (hv_ne : v₁ ≠ v₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (E' : Finset {x : V | x ∉ L₁ ∪ L₂})
    (hE_card : E'.card + L₁.card ≤ L₂.card + 1)
    (parent : {x : V | x ∉ L₁ ∪ L₂} → {x : V | x ∉ L₁ ∪ L₂})
    (h_conj : ∀ (S : Finset (Fin n)) (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G),
      (∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
        L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
        φ' ⟨v₁, hv₁⟩ ∈ S) →
      L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card →
      ∀ x : {x : V | x ∉ L₁ ∪ L₂}, x ≠ ⟨v₁, hv₁⟩ → x ∉ E' →
        G.Adj (φ ⟨v₁, hv₁⟩) (φ x) →
        (∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ≠ ⟨v₁, hv₁⟩ → parent y = x →
          G.Adj (φ ⟨v₁, hv₁⟩) (φ y)) →
        φ x ∈ S ∨ T.IsContained G)
    (hmove : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G) :
    T.IsContained G := by
  classical
  by_contra hnot
  rcases two_star_moveLeaves_witness hG hcardV hnot L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂ hmove
    with ⟨S, φ, hS_mem, _, hcard_v₂, _, hineq⟩
  have hbound := card_sdiff_le_of_parent_map φ ⟨v₁, hv₁⟩ S E' parent
    (fun x hx_ne hx_E hadj_x hall =>
      (h_conj S φ hS_mem hcard_v₂ x hx_ne hx_E hadj_x hall).resolve_right hnot)
  omega

/-
## 6. Universal Tree Parent Map (`treeParent`) and Longest-Path Core-Leaves
-/

/-- Unique path in a tree `T'` from `w` to the root `r`. -/
noncomputable def treePath {V' : Type*} {T' : SimpleGraph V'} (hT' : T'.IsTree) (r w : V') : T'.Walk w r :=
  (hT'.existsUnique_path w r).choose

theorem treePath_isPath {V' : Type*} {T' : SimpleGraph V'} (hT' : T'.IsTree) (r w : V') :
    (treePath hT' r w).IsPath :=
  (hT'.existsUnique_path w r).choose_spec.1

theorem treePath_unique {V' : Type*} {T' : SimpleGraph V'} (hT' : T'.IsTree) {r w : V'}
    (p : T'.Walk w r) (hp : p.IsPath) : p = treePath hT' r w :=
  (hT'.existsUnique_path w r).choose_spec.2 p hp

/-- Canonical parent of `w` in a tree `T'` rooted at `r`, defined as the second vertex on the
unique path in `T'` from `w` to `r`. -/
noncomputable def treeParent {V' : Type*} {T' : SimpleGraph V'} (hT' : T'.IsTree) (r w : V') : V' :=
  (treePath hT' r w).snd

theorem treeParent_adj_and_length {V' : Type*} {T' : SimpleGraph V'} (hT' : T'.IsTree)
    {r w : V'} (hw : w ≠ r) :
    T'.Adj (treeParent hT' r w) w ∧
      (treePath hT' r (treeParent hT' r w)).length + 1 = (treePath hT' r w).length := by
  classical
  have hnil : ¬ (treePath hT' r w).Nil := SimpleGraph.Walk.not_nil_of_ne hw
  have hadj : T'.Adj w (treeParent hT' r w) := (treePath hT' r w).adj_snd hnil
  have htail_eq : (treePath hT' r w).tail = treePath hT' r (treeParent hT' r w) :=
    treePath_unique hT' _ (treePath_isPath hT' r w).tail
  have htail_len : (treePath hT' r w).tail.length = (treePath hT' r (treeParent hT' r w)).length :=
    congrArg SimpleGraph.Walk.length htail_eq
  have hlen : (treePath hT' r (treeParent hT' r w)).length + 1 = (treePath hT' r w).length := by
    rw [← htail_len, SimpleGraph.Walk.length_tail_add_one hnil]
  exact ⟨hadj.symm, hlen⟩

theorem treeParent_of_adj_of_length_le {V' : Type*} {T' : SimpleGraph V'} (hT' : T'.IsTree)
    {r x y : V'} (hadj : T'.Adj x y)
    (hle : (treePath hT' r x).length ≤ (treePath hT' r y).length) :
    y ≠ r ∧ treeParent hT' r y = x := by
  classical
  have hy_ne : y ≠ r := by
    rintro rfl
    have hnil_r : treePath hT' y y = .nil := (treePath_unique hT' .nil SimpleGraph.Walk.IsPath.nil).symm
    have hcons_x : treePath hT' y x = .cons hadj .nil :=
      (treePath_unique hT' (.cons hadj .nil) (SimpleGraph.Walk.IsPath.nil.cons (by simpa using hadj.ne))).symm
    rw [hnil_r, hcons_x] at hle
    simp at hle
  refine ⟨hy_ne, ?_⟩
  have hy_not_supp : y ∉ (treePath hT' r x).support := by
    intro hy
    have htake : (treePath hT' r x).takeUntil y hy = .cons hadj .nil := by
      refine (hT'.existsUnique_path x y).unique ((treePath_isPath hT' r x).takeUntil hy) ?_
      simp [hadj.ne]
    have hdrop : (treePath hT' r x).dropUntil y hy = treePath hT' r y :=
      treePath_unique hT' _ ((treePath_isPath hT' r x).dropUntil hy)
    have hspec := SimpleGraph.Walk.take_spec (treePath hT' r x) hy
    have hlen := congrArg SimpleGraph.Walk.length hspec
    rw [SimpleGraph.Walk.length_append, htake, hdrop] at hlen
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    omega
  have hcons_eq : SimpleGraph.Walk.cons hadj.symm (treePath hT' r x) = treePath hT' r y := by
    apply treePath_unique hT'
    exact (SimpleGraph.Walk.cons_isPath_iff hadj.symm (treePath hT' r x)).mpr
      ⟨treePath_isPath hT' r x, hy_not_supp⟩
  change (treePath hT' r y).snd = x
  rw [← hcons_eq, SimpleGraph.Walk.snd_cons]

/-- In any tree `T'` rooted at `r`, two vertices `x` and `y` are adjacent if and only if
one is the `treeParent` of the other. -/
theorem adj_iff_treeParent {V' : Type*} {T' : SimpleGraph V'} (hT' : T'.IsTree) (r x y : V') :
    T'.Adj x y ↔ (y ≠ r ∧ treeParent hT' r y = x) ∨ (x ≠ r ∧ treeParent hT' r x = y) := by
  constructor
  · intro hadj
    rcases le_total (treePath hT' r x).length (treePath hT' r y).length with hle | hle
    · exact Or.inl (treeParent_of_adj_of_length_le hT' hadj hle)
    · exact Or.inr (treeParent_of_adj_of_length_le hT' hadj.symm hle)
  · rintro (⟨hy, rfl⟩ | ⟨hx, rfl⟩)
    · exact (treeParent_adj_and_length hT' hy).1
    · exact (treeParent_adj_and_length hT' hx).1.symm

/-- For any vertex `x` in a tree `T'` rooted at `r`, every neighbor `y` of `x` other than
`treeParent hT' r x` satisfies `y ≠ r` and `treeParent hT' r y = x`. -/
theorem treeParent_eq_of_adj_of_ne_treeParent {V' : Type*} {T' : SimpleGraph V'} (hT' : T'.IsTree)
    {r x y : V'} (hadj : T'.Adj x y) (hne : y ≠ treeParent hT' r x) :
    y ≠ r ∧ treeParent hT' r y = x := by
  rcases (adj_iff_treeParent hT' r x y).mp hadj with h | ⟨_, hpx⟩
  · exact h
  · exact False.elim (hne hpx.symm)

theorem mem_support_of_adj_start {V : Type*} {T : SimpleGraph V} {u v x : V}
    {p : T.Walk u v} (hp : p.IsPath)
    (hmax : ∀ (a b : V) (q : T.Walk a b), q.IsPath → q.length ≤ p.length)
    (hadj : T.Adj x u) :
    x ∈ p.support := by
  classical
  by_contra hx
  have hcons : (SimpleGraph.Walk.cons hadj p).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hadj p).mpr ⟨hp, hx⟩
  have hle := hmax x v _ hcons
  rw [SimpleGraph.Walk.length_cons] at hle
  omega

/-- The start vertex `u` of any non-nil longest path `p` in a tree `T` is a leaf of `T`
with unique neighbor `p.snd`. -/
theorem adj_start_iff_eq_snd_of_longest_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) (hnil : ¬ p.Nil)
    (hmax : ∀ (a b : V) (q : T.Walk a b), q.IsPath → q.length ≤ p.length) (w : V) :
    T.Adj u w ↔ w = p.snd := by
  refine ⟨fun hadj => hT.isAcyclic.eq_snd_of_adj_start hp hadj
    (mem_support_of_adj_start hp hmax hadj.symm), ?_⟩
  rintro rfl
  exact p.adj_snd hnil

/-- For any longest path `p` of length `≥ 2` in a tree `T`, the second vertex `v₁ = p.snd` is a
core-leaf: every neighbor `l` of `v₁` other than `r₀ = p.tail.snd` is a leaf of `T` with unique
neighbor `v₁`. -/
theorem leaf_of_adj_snd_of_longest_path {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} {p : T.Walk u v} (hp : p.IsPath) (hlen : 2 ≤ p.length)
    (hmax : ∀ (a b : V) (q : T.Walk a b), q.IsPath → q.length ≤ p.length)
    {l : V} (hadj : T.Adj p.snd l) (hne : l ≠ p.tail.snd) (w : V) :
    T.Adj l w ↔ w = p.snd := by
  classical
  have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hq : p.tail.IsPath := hp.tail
  have hq_len : p.tail.length + 1 = p.length := SimpleGraph.Walk.length_tail_add_one hnil
  have hl_not_supp : l ∉ p.tail.support := by
    intro hl
    exact hne (hT.isAcyclic.eq_snd_of_adj_start hq hadj hl)
  let p' : T.Walk l v := SimpleGraph.Walk.cons hadj.symm p.tail
  have hp' : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hadj.symm p.tail).mpr ⟨hq, hl_not_supp⟩
  have hp'_len : p'.length = p.length := by
    change p.tail.length + 1 = p.length
    exact hq_len
  have hp'_nil : ¬ p'.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hmax' : ∀ (a b : V) (q : T.Walk a b), q.IsPath → q.length ≤ p'.length := by
    intro a b q hq'
    rw [hp'_len]
    exact hmax a b q hq'
  have hsnd : p'.snd = p.snd := SimpleGraph.Walk.snd_cons _ _
  rw [← hsnd]
  exact adj_start_iff_eq_snd_of_longest_path hT hp' hp'_nil hmax' w

/-- The set of internal (non-leaf) vertices of `T`, i.e., vertices with at least two distinct neighbors. -/
noncomputable def internalSet {V : Type*} [Fintype V] (T : SimpleGraph V) : Finset V :=
  haveI := Classical.decPred (fun x : V => ∃ y z : V, y ≠ z ∧ T.Adj x y ∧ T.Adj x z)
  Finset.univ.filter (fun x : V => ∃ y z : V, y ≠ z ∧ T.Adj x y ∧ T.Adj x z)

theorem mem_internalSet_iff {V : Type*} [Fintype V] {T : SimpleGraph V} {x : V} :
    x ∈ internalSet T ↔ ∃ y z : V, y ≠ z ∧ T.Adj x y ∧ T.Adj x z := by
  unfold internalSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Moving all leaves `L₁` of a core-leaf `v₁` (with parent `r₀ ∉ L₁` and `L₁.Nonempty`) to another
internal vertex `u ∈ internalSet T` (`u ≠ v₁`, `u ∉ L₁`) strictly decreases `(internalSet T).card`. -/
theorem internalSet_moveLeaves_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ r₀ u : V} (L₁ : Finset V)
    (hL₁_ne : L₁.Nonempty) (hr₀_notMem : r₀ ∉ L₁) (hu_notMem : u ∉ L₁)
    (hu_ne : u ≠ v₁) (hu_int : u ∈ internalSet T)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hv₁ : ∀ w : V, T.Adj v₁ w ↔ w = r₀ ∨ w ∈ L₁) :
    (internalSet (moveLeaves T L₁ u hu_notMem)).card < (internalSet T).card := by
  classical
  have hv₁_int : v₁ ∈ internalSet T := by
    rcases hL₁_ne with ⟨l₁, hl₁⟩
    rw [mem_internalSet_iff]
    exact ⟨r₀, l₁, fun h => hr₀_notMem (h ▸ hl₁), (hv₁ r₀).mpr (Or.inl rfl),
      (hv₁ l₁).mpr (Or.inr hl₁)⟩
  have hv₁_not_int' : v₁ ∉ internalSet (moveLeaves T L₁ u hu_notMem) := by
    rw [mem_internalSet_iff]
    rintro ⟨y, z, hyz, hadj_y, hadj_z⟩
    have hv₁_not_L₁ : v₁ ∉ L₁ := fun h => (T.loopless.irrefl v₁) ((hL₁ v₁ h v₁).mpr rfl)
    have hy_r₀ : y = r₀ := by
      by_cases hy : y ∈ L₁
      · rw [(moveLeaves T L₁ u hu_notMem).adj_comm, moveLeaves_adj_of_mem T L₁ u hu_notMem hy] at hadj_y
        exact False.elim (hu_ne hadj_y.symm)
      · rw [moveLeaves_adj_of_notMem T L₁ u hu_notMem hv₁_not_L₁ hy] at hadj_y
        exact ((hv₁ y).mp hadj_y).resolve_right hy
    have hz_r₀ : z = r₀ := by
      by_cases hz : z ∈ L₁
      · rw [(moveLeaves T L₁ u hu_notMem).adj_comm, moveLeaves_adj_of_mem T L₁ u hu_notMem hz] at hadj_z
        exact False.elim (hu_ne hadj_z.symm)
      · rw [moveLeaves_adj_of_notMem T L₁ u hu_notMem hv₁_not_L₁ hz] at hadj_z
        exact ((hv₁ z).mp hadj_z).resolve_right hz
    exact hyz (hy_r₀.trans hz_r₀.symm)
  have hsub : internalSet (moveLeaves T L₁ u hu_notMem) ⊆ (internalSet T).erase v₁ := by
    intro x hx
    rw [Finset.mem_erase]
    refine ⟨fun h => hv₁_not_int' (h ▸ hx), ?_⟩
    by_cases hxu : x = u
    · exact hxu ▸ hu_int
    · rw [mem_internalSet_iff] at hx ⊢
      rcases hx with ⟨y, z, hyz, hadj_y, hadj_z⟩
      have hx_not_L₁ : x ∉ L₁ := by
        intro hxL
        have hy_u : y = u := (moveLeaves_adj_of_mem T L₁ u hu_notMem hxL y).mp hadj_y
        have hz_u : z = u := (moveLeaves_adj_of_mem T L₁ u hu_notMem hxL z).mp hadj_z
        exact hyz (hy_u.trans hz_u.symm)
      have hy_not_L₁ : y ∉ L₁ := by
        intro hyL
        rw [(moveLeaves T L₁ u hu_notMem).adj_comm, moveLeaves_adj_of_mem T L₁ u hu_notMem hyL] at hadj_y
        exact hxu hadj_y
      have hz_not_L₁ : z ∉ L₁ := by
        intro hzL
        rw [(moveLeaves T L₁ u hu_notMem).adj_comm, moveLeaves_adj_of_mem T L₁ u hu_notMem hzL] at hadj_z
        exact hxu hadj_z
      rw [moveLeaves_adj_of_notMem T L₁ u hu_notMem hx_not_L₁ hy_not_L₁] at hadj_y
      rw [moveLeaves_adj_of_notMem T L₁ u hu_notMem hx_not_L₁ hz_not_L₁] at hadj_z
      exact ⟨y, z, hyz, hadj_y, hadj_z⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hv₁_int)

/-- Every vertex `l ∉ insert r (internalSet T)` in a tree `T` is a leaf of `T` whose unique
neighbor `treeParent hT r l` lies in `insert r (internalSet T)`. -/
theorem leaf_of_notMem_internalSet {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r l : V} (hl_ne : l ≠ r) (hl_not_int : l ∉ internalSet T) :
    (∀ w : V, T.Adj l w ↔ w = treeParent hT r l) ∧
      (treeParent hT r l = r ∨ treeParent hT r l ∈ internalSet T) := by
  obtain ⟨hadj_pl, hlen_l⟩ := treeParent_adj_and_length hT hl_ne
  refine ⟨fun w => ⟨fun hadj_lw => ?_, fun h => h ▸ hadj_pl.symm⟩, ?_⟩
  · by_contra hne
    apply hl_not_int
    rw [mem_internalSet_iff]
    exact ⟨w, treeParent hT r l, hne, hadj_lw, hadj_pl.symm⟩
  · by_cases hp_r : treeParent hT r l = r
    · exact Or.inl hp_r
    · right
      obtain ⟨hadj_qp, hlen_p⟩ := treeParent_adj_and_length hT hp_r
      rw [mem_internalSet_iff]
      refine ⟨l, treeParent hT r (treeParent hT r l), ?_, hadj_pl, hadj_qp.symm⟩
      intro heq
      have hlen_eq : (treePath hT r l).length =
          (treePath hT r (treeParent hT r (treeParent hT r l))).length := by
        rw [← heq]
      omega

/-- Any tree `T` with `(internalSet T).card ≤ 1` is a star and is contained in `G`. -/
theorem isContained_of_internalSet_card_le_one {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    (hcard_int : (internalSet T).card ≤ 1) :
    T.IsContained G := by
  classical
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨r, hr_int⟩ : ∃ r : V, ∀ x ∈ internalSet T, x = r := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard_int with ⟨r, hr⟩
    exact ⟨r, fun x hx => Finset.mem_singleton.mp (hr hx)⟩
  let L : Finset V := Finset.univ.erase r
  have hr_notMem : r ∉ L := Finset.notMem_erase r Finset.univ
  have hL : ∀ l ∈ L, ∀ w : V, T.Adj l w ↔ w = r := by
    intro l hl w
    have hl_ne : l ≠ r := (Finset.mem_erase.mp hl).1
    have hl_not_int : l ∉ internalSet T := fun h => hl_ne (hr_int l h)
    obtain ⟨hl_adj, hp_mem⟩ := leaf_of_notMem_internalSet hT hl_ne hl_not_int
    have hp_eq : treeParent hT r l = r := hp_mem.elim id (hr_int _)
    rw [hp_eq] at hl_adj
    exact hl_adj w
  have hL_card : L.card = k := by
    change (Finset.univ.erase r).card = k
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcardV]
    omega
  apply isContained_of_star_card_le hG hT hcardV L hr_notMem hL
  omega

/-- Any tree `T` with `(internalSet T).card ≤ 2` is a star or double star and is contained in `G`. -/
theorem isContained_of_internalSet_card_le_two {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    (hcard_int : (internalSet T).card ≤ 2) :
    T.IsContained G := by
  classical
  by_cases hle1 : (internalSet T).card ≤ 1
  · exact isContained_of_internalSet_card_le_one hG hT hcardV hle1
  · have hcard2 : (internalSet T).card = 2 := by omega
    rcases Finset.card_eq_two.mp hcard2 with ⟨v₁, v₂, hv_ne, hint_eq⟩
    let L₁ : Finset V := (Finset.univ \ {v₁, v₂}).filter (fun l => treeParent hT v₁ l = v₁)
    let L₂ : Finset V := (Finset.univ \ {v₁, v₂}).filter (fun l => treeParent hT v₁ l = v₂)
    have hdisj : Disjoint L₁ L₂ := by
      rw [Finset.disjoint_filter]
      intro x _ h₁ h₂
      exact hv_ne (h₁.symm.trans h₂)
    have hv₁ : v₁ ∉ L₁ ∪ L₂ := by simp [L₁, L₂]
    have hv₂ : v₂ ∉ L₁ ∪ L₂ := by simp [L₁, L₂]
    have h_not_int : ∀ l ∈ Finset.univ \ ({v₁, v₂} : Finset V), l ≠ v₁ ∧ l ∉ internalSet T := by
      intro l hl
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      refine ⟨hl.2.1, ?_⟩
      rw [hint_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact hl.2
    have hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁ := by
      intro l hl w
      rw [Finset.mem_filter] at hl
      obtain ⟨hl_ne, hl_not_int⟩ := h_not_int l hl.1
      obtain ⟨hadj, _⟩ := leaf_of_notMem_internalSet hT hl_ne hl_not_int
      rw [hl.2] at hadj
      exact hadj w
    have hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂ := by
      intro l hl w
      rw [Finset.mem_filter] at hl
      obtain ⟨hl_ne, hl_not_int⟩ := h_not_int l hl.1
      obtain ⟨hadj, _⟩ := leaf_of_notMem_internalSet hT hl_ne hl_not_int
      rw [hl.2] at hadj
      exact hadj w
    have hcov : ∀ x : V, x ∉ L₁ ∪ L₂ → x = v₁ ∨ x = v₂ := by
      intro x hx
      by_contra hne
      have hne' := not_or.mp hne
      have hx_sdiff : x ∈ Finset.univ \ ({v₁, v₂} : Finset V) := by
        simp [hne'.1, hne'.2]
      obtain ⟨hx_ne, hx_not_int⟩ := h_not_int x hx_sdiff
      obtain ⟨_, hp_mem⟩ := leaf_of_notMem_internalSet hT hx_ne hx_not_int
      rw [hint_eq, Finset.mem_insert, Finset.mem_singleton] at hp_mem
      rcases hp_mem with hp₁ | hp₁ | hp₂
      · exact hx (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx_sdiff, hp₁⟩))
      · exact hx (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx_sdiff, hp₁⟩))
      · exact hx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx_sdiff, hp₂⟩))
    exact isContained_of_double_star_core hG hT hcardV L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂ hcov

/-- For any `r ∈ internalSet T` and any `x ≠ r`, `treeParent hT r x ∈ internalSet T`. -/
theorem treeParent_mem_internalSet {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {r x : V} (hr : r ∈ internalSet T) (hx_ne : x ≠ r) :
    treeParent hT r x ∈ internalSet T := by
  obtain ⟨hadj_px, hlen_x⟩ := treeParent_adj_and_length hT hx_ne
  by_cases hp_r : treeParent hT r x = r
  · rw [hp_r]; exact hr
  · obtain ⟨hadj_qp, hlen_p⟩ := treeParent_adj_and_length hT hp_r
    rw [mem_internalSet_iff]
    refine ⟨x, treeParent hT r (treeParent hT r x), ?_, hadj_px, hadj_qp.symm⟩
    intro heq
    have hlen_eq : (treePath hT r x).length =
        (treePath hT r (treeParent hT r (treeParent hT r x))).length := by
      rw [← heq]
    omega

/-- When `internalSet T` is nonempty, the induced subgraph `T.induce (internalSet T)` is a tree. -/
theorem isTree_induce_internalSet {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hne : (internalSet T).Nonempty) :
    (T.induce (internalSet T : Set V)).IsTree := by
  rcases hne with ⟨r, hr⟩
  have hreach_len : ∀ (m : ℕ) (x : V) (hx : x ∈ internalSet T),
      (treePath hT r x).length = m →
      (T.induce (internalSet T : Set V)).Reachable ⟨r, hr⟩ ⟨x, hx⟩ := by
    intro m
    induction m with
    | zero =>
      intro x hx hlen
      have hxr : x = r := by
        by_contra hx_ne
        obtain ⟨_, hlen_px⟩ := treeParent_adj_and_length hT hx_ne
        omega
      subst hxr
      exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro x hx hlen
      have hx_ne : x ≠ r := by
        rintro rfl
        have hnil_r : treePath hT x x = .nil :=
          (treePath_unique hT .nil SimpleGraph.Walk.IsPath.nil).symm
        rw [hnil_r] at hlen
        simp at hlen
      have hp_mem : treeParent hT r x ∈ internalSet T := treeParent_mem_internalSet hT hr hx_ne
      obtain ⟨hadj_px, hlen_px⟩ := treeParent_adj_and_length hT hx_ne
      have hreach_p := ih (treeParent hT r x) hp_mem (by omega)
      exact hreach_p.trans (SimpleGraph.Adj.reachable hadj_px)
  have : Nonempty (internalSet T : Set V) := ⟨⟨r, hr⟩⟩
  have hconn : (T.induce (internalSet T : Set V)).Connected := by
    refine SimpleGraph.Connected.mk ?_
    intro ⟨x, hx⟩ ⟨y, hy⟩
    exact (hreach_len _ x hx rfl).symm.trans (hreach_len _ y hy rfl)
  exact ⟨hconn, hT.isAcyclic.induce (internalSet T : Set V)⟩

/-- Given a root `r ∈ internalSet T` and a vertex `v₁ ∈ internalSet T` (`v₁ ≠ r`) with no children
in `internalSet T`, the set `L₁` of tree-children of `v₁` is nonempty, disjoint from `internalSet T`,
consists of leaves of `T` attached only to `v₁`, and contains all neighbors of `v₁` except
`r₀ = treeParent hT r v₁ ∈ internalSet T`. -/
theorem coreLeaf_spec_of_no_internal_child {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v₁ : V} (hr : r ∈ internalSet T)
    (hv₁ : v₁ ∈ internalSet T) (hv₁_ne : v₁ ≠ r)
    (hno_child : ∀ y ∈ internalSet T, y ≠ r → treeParent hT r y ≠ v₁) :
    let r₀ := treeParent hT r v₁
    let L₁ := Finset.univ.filter (fun l => l ≠ r ∧ treeParent hT r l = v₁)
    r₀ ∈ internalSet T ∧ T.Adj v₁ r₀ ∧ L₁.Nonempty ∧ Disjoint L₁ (internalSet T) ∧
      (∀ l ∈ L₁, ∀ w, T.Adj l w ↔ w = v₁) ∧
      (∀ w, T.Adj v₁ w → w ∉ L₁ → w = r₀) := by
  classical
  dsimp only
  set r₀ := treeParent hT r v₁
  set L₁ := Finset.univ.filter (fun l => l ≠ r ∧ treeParent hT r l = v₁)
  have hr₀_int : r₀ ∈ internalSet T := treeParent_mem_internalSet hT hr hv₁_ne
  obtain ⟨hadj_r₀, _⟩ := treeParent_adj_and_length hT hv₁_ne
  have hdisj : Disjoint L₁ (internalSet T) := by
    rw [Finset.disjoint_left]
    intro l hl hlint
    rw [Finset.mem_filter] at hl
    exact hno_child l hlint hl.2.1 hl.2.2
  have hL₁_leaf : ∀ l ∈ L₁, ∀ w, T.Adj l w ↔ w = v₁ := by
    intro l hl
    have hnot_int : l ∉ internalSet T := Finset.disjoint_left.mp hdisj hl
    rw [Finset.mem_filter] at hl
    obtain ⟨hleaf, _⟩ := leaf_of_notMem_internalSet hT hl.2.1 hnot_int
    intro w
    rw [hleaf w, hl.2.2]
  have hv₁_other : ∀ w, T.Adj v₁ w → w ∉ L₁ → w = r₀ := by
    intro w hadj hnotL₁
    by_contra hne_r₀
    have hchild := treeParent_eq_of_adj_of_ne_treeParent hT hadj hne_r₀
    exact hnotL₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hchild⟩)
  have hL₁_ne : L₁.Nonempty := by
    obtain ⟨y₁, y₂, hne12, hadj1, hadj2⟩ := mem_internalSet_iff.mp hv₁
    by_cases hy₁ : y₁ ∈ L₁
    · exact ⟨y₁, hy₁⟩
    · refine ⟨y₂, ?_⟩
      by_contra hy₂
      exact hne12 ((hv₁_other y₁ hadj1 hy₁).trans (hv₁_other y₂ hadj2 hy₂).symm)
  exact ⟨hr₀_int, hadj_r₀.symm, hL₁_ne, hdisj, hL₁_leaf, hv₁_other⟩

/-- In any tree `T` with `r ∈ internalSet T` and `((internalSet T).erase r).Nonempty`, there exists
`v₁ ∈ (internalSet T).erase r` of maximum distance from `r` in `internalSet T`, which consequently
has no children in `internalSet T`. -/
theorem exists_max_depth_internalSet {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (hne : ((internalSet T).erase r).Nonempty) :
    ∃ v₁ ∈ (internalSet T).erase r,
      (∀ y ∈ internalSet T, (treePath hT r y).length ≤ (treePath hT r v₁).length) ∧
      (∀ y ∈ internalSet T, y ≠ r → treeParent hT r y ≠ v₁) := by
  obtain ⟨v₁, hv₁, hmax⟩ :=
    Finset.exists_max_image ((internalSet T).erase r) (fun x => (treePath hT r x).length) hne
  refine ⟨v₁, hv₁, ?_, ?_⟩
  · intro y hy
    by_cases hyr : y = r
    · subst hyr
      have hnil_r : treePath hT y y = .nil :=
        (treePath_unique hT .nil SimpleGraph.Walk.IsPath.nil).symm
      rw [hnil_r]
      exact Nat.zero_le _
    · exact hmax y (Finset.mem_erase.mpr ⟨hyr, hy⟩)
  · intro y hy hy_ne hpar
    have hlen_le := hmax y (Finset.mem_erase.mpr ⟨hy_ne, hy⟩)
    obtain ⟨_, hlen_eq⟩ := treeParent_adj_and_length hT hy_ne
    rw [hpar] at hlen_eq
    omega

/-- `IsCoreLeaf T v₁ r₀ L₁` means `v₁ ∈ internalSet T` is a leaf of the core `internalSet T`
with unique core neighbor `r₀ ∈ internalSet T` and nonempty leaf-cluster `L₁`. -/
structure IsCoreLeaf {V : Type*} [Fintype V] (T : SimpleGraph V)
    (v₁ r₀ : V) (L₁ : Finset V) : Prop where
  v_mem : v₁ ∈ internalSet T
  r_mem : r₀ ∈ internalSet T
  adj : T.Adj v₁ r₀
  nonempty : L₁.Nonempty
  disjoint_internal : Disjoint L₁ (internalSet T)
  leaf_adj : ∀ l ∈ L₁, ∀ w, T.Adj l w ↔ w = v₁
  other_adj : ∀ w, T.Adj v₁ w → w ∉ L₁ → w = r₀

lemma IsCoreLeaf.v_notMem {V : Type*} [Fintype V] {T : SimpleGraph V}
    {v₁ r₀ : V} {L₁ : Finset V} (h : IsCoreLeaf T v₁ r₀ L₁) : v₁ ∉ L₁ :=
  Finset.disjoint_right.mp h.disjoint_internal h.v_mem

lemma IsCoreLeaf.r_notMem {V : Type*} [Fintype V] {T : SimpleGraph V}
    {v₁ r₀ : V} {L₁ : Finset V} (h : IsCoreLeaf T v₁ r₀ L₁) : r₀ ∉ L₁ :=
  Finset.disjoint_right.mp h.disjoint_internal h.r_mem

lemma IsCoreLeaf.ne_parent {V : Type*} [Fintype V] {T : SimpleGraph V}
    {v₁ r₀ : V} {L₁ : Finset V} (h : IsCoreLeaf T v₁ r₀ L₁) : v₁ ≠ r₀ :=
  h.adj.ne

lemma IsCoreLeaf.adj_iff {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {v₁ r₀ : V} {L₁ : Finset V} (h : IsCoreLeaf T v₁ r₀ L₁) (w : V) :
    T.Adj v₁ w ↔ w = r₀ ∨ w ∈ L₁ := by
  refine ⟨fun hadj => ?_, ?_⟩
  · by_cases hw : w ∈ L₁
    · exact Or.inr hw
    · exact Or.inl (h.other_adj w hadj hw)
  · rintro (rfl | hw)
    · exact h.adj
    · exact ((h.leaf_adj w hw v₁).mpr rfl).symm

lemma IsCoreLeaf.disjoint_of_ne {V : Type*} [Fintype V] {T : SimpleGraph V}
    {v₁ r₁ v₂ r₂ : V} {L₁ L₂ : Finset V}
    (h₁ : IsCoreLeaf T v₁ r₁ L₁) (h₂ : IsCoreLeaf T v₂ r₂ L₂) (hne : v₁ ≠ v₂) :
    Disjoint L₁ L₂ := by
  classical
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  have hadj : T.Adj l v₁ := (h₁.leaf_adj l hl₁ v₁).mpr rfl
  exact hne ((h₂.leaf_adj l hl₂ v₁).mp hadj)

lemma IsCoreLeaf.treeParent_leaf_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {v₁ r₀ z l : V} {L₁ : Finset V}
    (h : IsCoreLeaf T v₁ r₀ L₁) (hz : z ∈ internalSet T) (hl : l ∈ L₁) :
    l ≠ z ∧ treeParent hT z l = v₁ := by
  have hl_ne : l ≠ z := by
    intro h_eq
    subst h_eq
    exact Finset.disjoint_left.mp h.disjoint_internal hl hz
  obtain ⟨hadj, _⟩ := treeParent_adj_and_length hT hl_ne
  exact ⟨hl_ne, (h.leaf_adj l hl (treeParent hT z l)).mp hadj.symm⟩

lemma IsCoreLeaf.treeParent_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {v₁ r₀ z : V} {L₁ : Finset V}
    (h : IsCoreLeaf T v₁ r₀ L₁) (hz : z ∈ internalSet T) (hv₁_ne : v₁ ≠ z) :
    treeParent hT z v₁ = r₀ := by
  have hpar_int : treeParent hT z v₁ ∈ internalSet T :=
    treeParent_mem_internalSet hT hz hv₁_ne
  have hpar_notMem : treeParent hT z v₁ ∉ L₁ :=
    Finset.disjoint_right.mp h.disjoint_internal hpar_int
  obtain ⟨hadj, _⟩ := treeParent_adj_and_length hT hv₁_ne
  exact h.other_adj (treeParent hT z v₁) hadj.symm hpar_notMem

lemma IsCoreLeaf.not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 3 ≤ (internalSet T).card)
    {v₁ r₁ v₂ r₂ : V} {L₁ L₂ : Finset V}
    (h₁ : IsCoreLeaf T v₁ r₁ L₁) (h₂ : IsCoreLeaf T v₂ r₂ L₂) :
    ¬ T.Adj v₁ v₂ := by
  intro hadj
  have hr₁_eq : v₂ = r₁ :=
    h₁.other_adj v₂ hadj (Finset.disjoint_right.mp h₁.disjoint_internal h₂.v_mem)
  have hr₂_eq : v₁ = r₂ :=
    h₂.other_adj v₁ hadj.symm (Finset.disjoint_right.mp h₂.disjoint_internal h₁.v_mem)
  have hne_erase : (((internalSet T).erase v₁).erase v₂).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.pred_card_le_card_erase (s := (internalSet T).erase v₁) (a := v₂)
    have h2 := Finset.pred_card_le_card_erase (s := internalSet T) (a := v₁)
    omega
  obtain ⟨z, hz_mem⟩ := hne_erase
  have hz_ne₂ : z ≠ v₂ := (Finset.mem_erase.mp hz_mem).1
  have hz_mem₁ : z ∈ (internalSet T).erase v₁ := (Finset.mem_erase.mp hz_mem).2
  have hz_ne₁ : z ≠ v₁ := (Finset.mem_erase.mp hz_mem₁).1
  have hz_int : z ∈ internalSet T := (Finset.mem_erase.mp hz_mem₁).2
  have hpar₁ : treeParent hT z v₁ = v₂ := by
    rw [h₁.treeParent_eq hT hz_int hz_ne₁.symm, hr₁_eq]
  have hpar₂ : treeParent hT z v₂ = v₁ := by
    rw [h₂.treeParent_eq hT hz_int hz_ne₂.symm, hr₂_eq]
  obtain ⟨_, hlen₁⟩ := treeParent_adj_and_length hT hz_ne₁.symm
  obtain ⟨_, hlen₂⟩ := treeParent_adj_and_length hT hz_ne₂.symm
  rw [hpar₁] at hlen₁
  rw [hpar₂] at hlen₂
  omega

theorem isCoreLeaf_of_no_internal_child {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r v₁ : V} (hr : r ∈ internalSet T)
    (hv₁ : v₁ ∈ internalSet T) (hv₁_ne : v₁ ≠ r)
    (hno_child : ∀ y ∈ internalSet T, y ≠ r → treeParent hT r y ≠ v₁) :
    IsCoreLeaf T v₁ (treeParent hT r v₁)
      (Finset.univ.filter (fun l => l ≠ r ∧ treeParent hT r l = v₁)) := by
  obtain ⟨hr₀, hadj, hne, hdisj, hleaf, hother⟩ :=
    coreLeaf_spec_of_no_internal_child hT hr hv₁ hv₁_ne hno_child
  exact ⟨hv₁, hr₀, hadj, hne, hdisj, hleaf, hother⟩

/-- In any tree `T` with `3 ≤ (internalSet T).card`, there exist two distinct core-leaves
`(v₁, r₁, L₁)` and `(v₂, r₂, L₂)` with `v₁ ≠ v₂`, `¬ T.Adj v₁ v₂`, `r₁ ≠ v₂`, `r₂ ≠ v₁`,
`Disjoint L₁ L₂`, and `L₁.card ≤ L₂.card`. -/
theorem exists_two_coreLeaves {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 3 ≤ (internalSet T).card) :
    ∃ (v₁ r₁ v₂ r₂ : V) (L₁ L₂ : Finset V),
      IsCoreLeaf T v₁ r₁ L₁ ∧ IsCoreLeaf T v₂ r₂ L₂ ∧
        v₁ ≠ v₂ ∧ ¬ T.Adj v₁ v₂ ∧ r₁ ≠ v₂ ∧ r₂ ≠ v₁ ∧
        Disjoint L₁ L₂ ∧ L₁.card ≤ L₂.card := by
  have hne_int : (internalSet T).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r_init, hr_init⟩ := hne_int
  have hne_erase₀ : ((internalSet T).erase r_init).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.pred_card_le_card_erase (s := internalSet T) (a := r_init)
    omega
  obtain ⟨u₁, hu₁_mem, _, hu₁_no_child⟩ := exists_max_depth_internalSet hT hne_erase₀
  have hu₁_ne : u₁ ≠ r_init := (Finset.mem_erase.mp hu₁_mem).1
  have hu₁_int : u₁ ∈ internalSet T := (Finset.mem_erase.mp hu₁_mem).2
  have hcore₁ := isCoreLeaf_of_no_internal_child hT hr_init hu₁_int hu₁_ne hu₁_no_child
  have hne_erase₁ : ((internalSet T).erase u₁).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.pred_card_le_card_erase (s := internalSet T) (a := u₁)
    omega
  obtain ⟨u₂, hu₂_mem, _, hu₂_no_child⟩ := exists_max_depth_internalSet hT hne_erase₁
  have hu₂_ne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_mem).1
  have hu₂_int : u₂ ∈ internalSet T := (Finset.mem_erase.mp hu₂_mem).2
  have hcore₂ := isCoreLeaf_of_no_internal_child hT hu₁_int hu₂_int hu₂_ne hu₂_no_child
  set M₁ := Finset.univ.filter (fun l => l ≠ r_init ∧ treeParent hT r_init l = u₁)
  set M₂ := Finset.univ.filter (fun l => l ≠ u₁ ∧ treeParent hT u₁ l = u₂)
  rcases le_total M₁.card M₂.card with hle | hle
  · have hnot_adj := hcore₁.not_adj hT hcard hcore₂
    exact ⟨u₁, treeParent hT r_init u₁, u₂, treeParent hT u₁ u₂, M₁, M₂,
      hcore₁, hcore₂, hu₂_ne.symm, hnot_adj,
      fun h => hnot_adj (h ▸ hcore₁.adj), fun h => hnot_adj (h ▸ hcore₂.adj.symm),
      hcore₁.disjoint_of_ne hcore₂ hu₂_ne.symm, hle⟩
  · have hnot_adj := hcore₂.not_adj hT hcard hcore₁
    exact ⟨u₂, treeParent hT u₁ u₂, u₁, treeParent hT r_init u₁, M₂, M₁,
      hcore₂, hcore₁, hu₂_ne, hnot_adj,
      fun h => hnot_adj (h ▸ hcore₂.adj), fun h => hnot_adj (h ▸ hcore₁.adj.symm),
      hcore₂.disjoint_of_ne hcore₁ hu₂_ne, hle⟩

/-- Any tree `T` with `(internalSet T).card ≤ 3` (which includes all trees of diameter `≤ 4`
and all trees with `k ≤ 4`) is contained in `G`. -/
theorem isContained_of_internalSet_card_le_three {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1)
    (hcard_int : (internalSet T).card ≤ 3) :
    T.IsContained G := by
  classical
  by_cases hle2 : (internalSet T).card ≤ 2
  · exact isContained_of_internalSet_card_le_two hG hT hcardV hle2
  · have hcard3 : 3 ≤ (internalSet T).card := by omega
    obtain ⟨v₁, r₀, v₂, r₂, L₁, L₂, h₁, h₂, hv₁_ne_v₂, hnot_adj, hr₀_ne_v₂, hr₂_ne_v₁,
      hdisj12, hle⟩ := exists_two_coreLeaves hT hcard3
    have hv₁_ne_r₀ : v₁ ≠ r₀ := h₁.ne_parent
    have hv₂_ne_r₀ : v₂ ≠ r₀ := hr₀_ne_v₂.symm
    have hsub_int : ({v₁, r₀, v₂} : Finset V) ⊆ internalSet T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h₁.v_mem
      · exact h₁.r_mem
      · exact h₂.v_mem
    have hcard_triple : ({v₁, r₀, v₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hr₀_ne_v₂]
      · simp [hv₁_ne_r₀, hv₁_ne_v₂]
    have hint_eq : internalSet T = {v₁, r₀, v₂} :=
      (Finset.eq_of_subset_of_card_le hsub_int (by omega)).symm
    have hr₂_eq : r₂ = r₀ := by
      have hr₂_mem : r₂ ∈ ({v₁, r₀, v₂} : Finset V) := hint_eq ▸ h₂.r_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr₂_mem
      rcases hr₂_mem with rfl | rfl | rfl
      · exact False.elim (hr₂_ne_v₁ rfl)
      · rfl
      · exact False.elim (h₂.ne_parent rfl)
    subst r₂
    let L₀ : Finset V := Finset.univ \ ({v₁, r₀, v₂} ∪ L₁ ∪ L₂)
    have hdisj10 : Disjoint L₁ L₀ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₀
      rw [Finset.mem_sdiff] at hx₀
      exact hx₀.2 (Finset.mem_union_left _ (Finset.mem_union_right _ hx₁))
    have hdisj20 : Disjoint L₂ L₀ := by
      rw [Finset.disjoint_left]
      intro x hx₂ hx₀
      rw [Finset.mem_sdiff] at hx₀
      exact hx₀.2 (Finset.mem_union_right _ hx₂)
    have hv₁_notMem : v₁ ∉ L₁ ∪ L₂ :=
      Finset.notMem_union.mpr ⟨h₁.v_notMem, Finset.disjoint_right.mp h₂.disjoint_internal h₁.v_mem⟩
    have hr₀_notMem : r₀ ∉ L₁ ∪ L₂ :=
      Finset.notMem_union.mpr ⟨h₁.r_notMem, h₂.r_notMem⟩
    have hv₂_notMem : v₂ ∉ L₁ ∪ L₂ :=
      Finset.notMem_union.mpr ⟨Finset.disjoint_right.mp h₁.disjoint_internal h₂.v_mem, h₂.v_notMem⟩
    have hv₁_not_L₀ : v₁ ∉ L₀ := by simp [L₀]
    have hr₀_not_L₀ : r₀ ∉ L₀ := by simp [L₀]
    have hv₂_not_L₀ : v₂ ∉ L₀ := by simp [L₀]
    have hL₀ : ∀ l ∈ L₀, ∀ w : V, T.Adj l w ↔ w = r₀ := by
      intro l hl w
      have hl_not_int : l ∉ internalSet T := by
        rw [hint_eq]
        intro hmem
        exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
      have hl_ne_r₀ : l ≠ r₀ := fun h => hr₀_not_L₀ (h ▸ hl)
      obtain ⟨hadj_l, hp_mem⟩ := leaf_of_notMem_internalSet hT hl_ne_r₀ hl_not_int
      have hp_eq : treeParent hT r₀ l = r₀ := by
        rcases hp_mem with hp | hp
        · exact hp
        · rw [hint_eq] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with hp | hp | hp
          · have hl_L₁ : l ∈ L₁ := by
              by_contra hl_not_L₁
              exact hl_ne_r₀ (h₁.other_adj l (hp ▸ ((hadj_l _).mpr rfl).symm) hl_not_L₁)
            exact False.elim (Finset.disjoint_left.mp hdisj10 hl_L₁ hl)
          · exact hp
          · have hl_L₂ : l ∈ L₂ := by
              by_contra hl_not_L₂
              exact hl_ne_r₀ (h₂.other_adj l (hp ▸ ((hadj_l _).mpr rfl).symm) hl_not_L₂)
            exact False.elim (Finset.disjoint_left.mp hdisj20 hl_L₂ hl)
      rw [hp_eq] at hadj_l
      exact hadj_l w
    have hv₁_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₁ w ↔ w = r₀) := by
      intro w hw
      exact ⟨fun hadj => h₁.other_adj w hadj (fun h => hw (Finset.mem_union_left _ h)),
        fun h => h ▸ h₁.adj⟩
    have hv₂_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₂ w ↔ w = r₀) := by
      intro w hw
      exact ⟨fun hadj => h₂.other_adj w hadj (fun h => hw (Finset.mem_union_right _ h)),
        fun h => h ▸ h₂.adj⟩
    have hcov : ∀ x : V, x ∉ L₁ ∪ L₂ → x = v₁ ∨ x = r₀ ∨ x = v₂ ∨ x ∈ L₀ := by
      intro x hx
      by_cases hx_int : x ∈ ({v₁, r₀, v₂} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_int
        rcases hx_int with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · right; right; right
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ x, ?_⟩
        simp only [Finset.mem_union, not_or] at hx ⊢
        exact ⟨⟨hx_int, hx.1⟩, hx.2⟩
    exact isContained_of_three_star_core_of_le hG hT hcardV L₁ L₂ L₀ hdisj12 hdisj10 hdisj20
      hv₁_notMem hr₀_notMem hv₂_notMem hv₁_not_L₀ hr₀_not_L₀ hv₂_not_L₀
      hv₁_ne_r₀ hv₂_ne_r₀ hv₁_ne_v₂ hle h₁.leaf_adj h₂.leaf_adj hL₀ hv₁_core hv₂_core hcov

/-- In `T₁₂ = T.induce {x : V | x ∉ L₁ ∪ L₂}` rooted at `r₀` (the unique neighbor of `⟨v₁, hv₁⟩`),
any vertex `x ≠ ⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩` at depth `≤ 1` from `r₀` (`x = r₀ ∨ treeParent hT₁₂ r₀ x = r₀`)
whose `treeParent`-children `y ≠ ⟨v₁, hv₁⟩` all satisfy `G.Adj (φ ⟨v₁, hv₁⟩) (φ y)` belongs to `S`. -/
theorem mem_shadow_of_treeParent_root_or_child {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {r₀ x : {x : V | x ∉ L₁ ∪ L₂}} (hv₂_v₁ : v₂ ≠ v₁) (hv₂_x : v₂ ≠ x.val)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hx_depth : x = r₀ ∨ treeParent hT₁₂ r₀ x = r₀)
    (hall : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ≠ ⟨v₁, hv₁⟩ → treeParent hT₁₂ r₀ y = x →
      G.Adj (φ ⟨v₁, hv₁⟩) (φ y)) :
    φ x ∈ S := by
  by_cases hxr : x = r₀
  · subst hxr
    apply mem_shadow_of_swapParent hS φ hcard hv₂_v₁ hv₂_x hv₁_adj
    intro y hadj hy_ne
    rcases (adj_iff_treeParent hT₁₂ x x y).mp hadj with ⟨_, hpy⟩ | ⟨hne, _⟩
    · exact hall y hy_ne hpy
    · exact False.elim (hne rfl)
  · have hpx : treeParent hT₁₂ r₀ x = r₀ := hx_depth.resolve_left hxr
    have hrx : (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj r₀ x :=
      hpx ▸ (treeParent_adj_and_length hT₁₂ hxr).1
    apply mem_shadow_of_swapSibling hS φ hcard hv₂_v₁ hv₂_x hv₁_adj hrx
    intro y hadj hy_ne_r₀
    have hpy : treeParent hT₁₂ r₀ y = x :=
      (treeParent_eq_of_adj_of_ne_treeParent hT₁₂ hadj (hpx.symm ▸ hy_ne_r₀)).2
    have hy_ne_v₁ : y ≠ ⟨v₁, hv₁⟩ := fun h => hxr ((hv₁_adj x).mp (h ▸ hadj.symm))
    exact hall y hy_ne_v₁ hpy

/-- **Depth-One Parent-Map Collapse Theorem (`★★★_DEPTH-ONE-COLLAPSE`):**
Suppose `(v₁, r₀, L₁)` is a core-leaf of `T` and `(v₂, L₂)` is another leaf-star (`v₁ ≠ v₂`),
and on `T₁₂ = T.induce {x : V | x ∉ L₁ ∪ L₂}` rooted at `r₀' = ⟨r₀, hr₀⟩`, the set `E'` of vertices
outside `{⟨v₁, hv₁⟩, r₀'}` whose `treeParent` is not `r₀'` (together with `⟨v₂, hv₂⟩`) satisfies
`E'.card + L₁.card ≤ L₂.card + 1`. If `moveLeaves T L₁ v₂` is contained in `G`, then `T.IsContained G`. -/
theorem isContained_of_depth_one_parent_map {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1)
    {v₁ r₀ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hr₀ : r₀ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hv_ne : v₁ ≠ v₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hv₁_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₁ w ↔ w = r₀))
    (E' : Finset {x : V | x ∉ L₁ ∪ L₂})
    (hE_card : E'.card + L₁.card ≤ L₂.card + 1)
    (hE_cover : ∀ x : {x : V | x ∉ L₁ ∪ L₂}, x ≠ ⟨v₁, hv₁⟩ → x ∉ E' →
      x.val ≠ v₂ ∧ (x = ⟨r₀, hr₀⟩ ∨ treeParent hT₁₂ ⟨r₀, hr₀⟩ x = ⟨r₀, hr₀⟩))
    (hmove : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G) :
    T.IsContained G := by
  have hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = ⟨r₀, hr₀⟩ := by
    intro w
    exact (hv₁_core w.1 w.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  apply isContained_of_parent_map_moveLeaves hG hcardV L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂
    E' hE_card (treeParent hT₁₂ ⟨r₀, hr₀⟩) _ hmove
  intro S φ hS_mem hcard_v₂ x hx_ne hx_E _ hall
  obtain ⟨hx_v₂, hx_depth⟩ := hE_cover x hx_ne hx_E
  exact Or.inl (mem_shadow_of_treeParent_root_or_child hT₁₂ hS_mem φ hcard_v₂ hv_ne.symm hx_v₂.symm
    hv₁_adj hx_depth hall)

/-- **Universal Single-Vertex Replacement (`★★★_REPLACE-VERTEX`):**
In any copy `φ : Copy T' G`, if `w₁ ∉ Set.range φ` is adjacent in `G` to `φ u` for every `T'`-neighbor `u`
of `x`, then replacing `φ x` with `w₁` (`x ↦ w₁` and `y ↦ φ y` for `y ≠ x`) yields a valid copy of `T'`
in `G` that ejects `φ x` from its image. -/
def replaceVertexCopy {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'} {G : SimpleGraph W}
    (φ : Copy T' G) (x : V') {w₁ : W} (hw₁ : w₁ ∉ Set.range φ)
    (hnb : ∀ u : V', T'.Adj x u → G.Adj w₁ (φ u)) :
    Copy T' G where
  toHom :=
    { toFun := fun y => if y = x then w₁ else φ y
      map_rel' := by
        intro a b hab
        have hne : a ≠ b := T'.ne_of_adj hab
        by_cases ha : a = x
        · subst ha
          rw [if_pos rfl, if_neg hne.symm]
          exact hnb b hab
        · rw [if_neg ha]
          by_cases hb : b = x
          · subst hb
            rw [if_pos rfl]
            exact (hnb a hab.symm).symm
          · rw [if_neg hb]
            exact φ.toHom.map_adj hab }
  injective' := by
    intro a b hab
    dsimp at hab
    by_cases ha : a = x <;> by_cases hb : b = x
    · exact ha.trans hb.symm
    · rw [if_pos ha, if_neg hb] at hab
      exact False.elim (hw₁ ⟨b, hab.symm⟩)
    · rw [if_neg ha, if_pos hb] at hab
      exact False.elim (hw₁ ⟨a, hab⟩)
    · rw [if_neg ha, if_neg hb] at hab
      exact φ.injective hab

@[simp]
theorem replaceVertexCopy_apply_self {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'}
    {G : SimpleGraph W} (φ : Copy T' G) (x : V') {w₁ : W} (hw₁ : w₁ ∉ Set.range φ)
    (hnb : ∀ u : V', T'.Adj x u → G.Adj w₁ (φ u)) :
    replaceVertexCopy φ x hw₁ hnb x = w₁ := by
  change (if x = x then w₁ else φ x) = w₁
  rw [if_pos rfl]

@[simp]
theorem replaceVertexCopy_apply_ne {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'}
    {G : SimpleGraph W} (φ : Copy T' G) (x : V') {w₁ : W} (hw₁ : w₁ ∉ Set.range φ)
    (hnb : ∀ u : V', T'.Adj x u → G.Adj w₁ (φ u)) {y : V'} (hy : y ≠ x) :
    replaceVertexCopy φ x hw₁ hnb y = φ y := by
  change (if y = x then w₁ else φ y) = φ y
  rw [if_neg hy]

theorem notMem_image_replaceVertexCopy {V' W : Type*} [Fintype V'] [DecidableEq V'] [DecidableEq W]
    {T' : SimpleGraph V'} {G : SimpleGraph W} (φ : Copy T' G) (x : V') {w₁ : W}
    (hw₁ : w₁ ∉ Set.range φ) (hnb : ∀ u : V', T'.Adj x u → G.Adj w₁ (φ u)) :
    φ x ∉ Finset.univ.image (replaceVertexCopy φ x hw₁ hnb) := by
  rw [Finset.mem_image]
  rintro ⟨y, _, hy⟩
  by_cases hyx : y = x
  · subst hyx
    rw [replaceVertexCopy_apply_self] at hy
    exact hw₁ ⟨y, hy.symm⟩
  · rw [replaceVertexCopy_apply_ne φ x hw₁ hnb hyx] at hy
    exact hyx (φ.injective hy)

theorem image_replaceVertexCopy_subset {V' W : Type*} [Fintype V'] [DecidableEq V'] [DecidableEq W]
    {T' : SimpleGraph V'} {G : SimpleGraph W} (φ : Copy T' G) (x : V') {w₁ : W}
    (hw₁ : w₁ ∉ Set.range φ) (hnb : ∀ u : V', T'.Adj x u → G.Adj w₁ (φ u)) :
    Finset.univ.image (replaceVertexCopy φ x hw₁ hnb) ⊆
      insert w₁ ((Finset.univ.image φ).erase (φ x)) := by
  intro z hz
  rw [Finset.mem_image] at hz
  rcases hz with ⟨y, _, rfl⟩
  by_cases hyx : y = x
  · subst hyx
    rw [replaceVertexCopy_apply_self]
    exact Finset.mem_insert_self _ _
  · rw [replaceVertexCopy_apply_ne φ x hw₁ hnb hyx]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun h => hyx (φ.injective h), Finset.mem_image_of_mem φ (Finset.mem_univ y)⟩)

/-- **Multi-Leaf Root Cross-Swap Theorem (`★★★_MULTI-ROOT-CROSS-SWAP`):**
For any core-leaf `(v₁, r₀, L₁)` of `T` and any copy `φ : Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G`,
if `w₁ ∉ Finset.univ.image φ` is an external neighbor of `φ r₀'` that is adjacent in `G` to `φ u`
for every `T⁻`-neighbor `u` of `r₀'`, and `φ r₀'` has at least `L₁.card + 1` external neighbors outside
`Finset.univ.image φ`, then `T.IsContained G`. -/
theorem isContained_of_multi_root_cross_swap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ r₀ : V} (L₁ : Finset V) (hv₁_notMem : v₁ ∉ L₁)
    (hr₀_ne : r₀ ≠ v₁) (hr₀_notMem : r₀ ∉ L₁)
    (hL₁ : ∀ l ∈ L₁, ∀ u : V, T.Adj l u ↔ u = v₁)
    (hv₁ : ∀ u : V, T.Adj v₁ u ↔ u = r₀ ∨ u ∈ L₁)
    (φ : Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G)
    {w₁ : Fin n} (hw₁_notMem : w₁ ∉ Finset.univ.image φ)
    (hr₀_w₁ : G.Adj (φ ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩) w₁)
    (hr₀_nb : ∀ u : {x : V | x ≠ v₁ ∧ x ∉ L₁}, T.Adj r₀ u.val → G.Adj w₁ (φ u))
    (hcard_ext : L₁.card + 1 ≤
      (G.neighborFinset (φ ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩) \ Finset.univ.image φ).card) :
    T.IsContained G := by
  let r₀' : {x : V | x ≠ v₁ ∧ x ∉ L₁} := ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩
  change L₁.card + 1 ≤ (G.neighborFinset (φ r₀') \ Finset.univ.image φ).card at hcard_ext
  have hw₁_range : w₁ ∉ Set.range φ := by
    rintro ⟨u, rfl⟩
    exact hw₁_notMem (Finset.mem_image_of_mem φ (Finset.mem_univ u))
  let φ' := replaceVertexCopy φ r₀' hw₁_range hr₀_nb
  have hr₀_notMem' : φ r₀' ∉ Finset.univ.image φ' :=
    notMem_image_replaceVertexCopy φ r₀' hw₁_range hr₀_nb
  have hadj' : G.Adj (φ' r₀') (φ r₀') := by
    have hself : φ' r₀' = w₁ := replaceVertexCopy_apply_self φ r₀' hw₁_range hr₀_nb
    rw [hself]
    exact hr₀_w₁.symm
  have hsub : (G.neighborFinset (φ r₀') \ Finset.univ.image φ).erase w₁ ⊆
      G.neighborFinset (φ r₀') \ Finset.univ.image φ' := by
    intro z hz
    rw [Finset.mem_erase, Finset.mem_sdiff] at hz
    rw [Finset.mem_sdiff]
    refine ⟨hz.2.1, fun hz' => ?_⟩
    have hz_ins := image_replaceVertexCopy_subset φ r₀' hw₁_range hr₀_nb hz'
    rw [Finset.mem_insert, Finset.mem_erase] at hz_ins
    rcases hz_ins with rfl | ⟨_, hz_img⟩
    · exact hz.1 rfl
    · exact hz.2.2 hz_img
  have hw₁_mem_sdiff : w₁ ∈ G.neighborFinset (φ r₀') \ Finset.univ.image φ :=
    Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hr₀_w₁, hw₁_notMem⟩
  have hcard' : L₁.card ≤ (G.neighborFinset (φ r₀') \ Finset.univ.image φ').card := by
    have hle := Finset.card_le_card hsub
    have herase := Finset.card_erase_of_mem hw₁_mem_sdiff
    omega
  exact ⟨extendCopyOfBranchStar L₁ hv₁_notMem hr₀_ne hr₀_notMem hL₁ hv₁ φ' hr₀_notMem' hadj' hcard'⟩

/-- **Multi-Leaf Universal Cross-Swap Theorem (`★★★_MULTI-UNIVERSAL-CROSS-SWAP`):**
For any core-leaf `(v₁, r₀, L₁)` of `T`, any copy `φ : Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G`,
any `w₁, w₂ ∉ Finset.univ.image φ` (`w₁ ≠ w₂`) with `G.Adj (φ r₀') w₂`, and any `x ≠ r₀'`:
if `w₁` is adjacent in `G` to `φ u` for every `T⁻`-neighbor `u` of `x`, `G.Adj w₂ (φ x)`,
`¬ G.Adj w₂ w₁`, and `L₁.card ≤ (G.neighborFinset w₂ \ Finset.univ.image φ).card + 1`,
then `T.IsContained G`. -/
theorem isContained_of_multi_universal_cross_swap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ r₀ : V} (L₁ : Finset V) (hv₁_notMem : v₁ ∉ L₁)
    (hr₀_ne : r₀ ≠ v₁) (hr₀_notMem : r₀ ∉ L₁)
    (hL₁ : ∀ l ∈ L₁, ∀ u : V, T.Adj l u ↔ u = v₁)
    (hv₁ : ∀ u : V, T.Adj v₁ u ↔ u = r₀ ∨ u ∈ L₁)
    (φ : Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G)
    {w₁ w₂ : Fin n} (hw_ne : w₁ ≠ w₂)
    (hw₁_notMem : w₁ ∉ Finset.univ.image φ) (hw₂_notMem : w₂ ∉ Finset.univ.image φ)
    (hr₀_w₂ : G.Adj (φ ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩) w₂)
    (x : {x : V | x ≠ v₁ ∧ x ∉ L₁}) (hx_r₀ : x.val ≠ r₀)
    (hx_w₂ : G.Adj w₂ (φ x)) (hw₂_w₁ : ¬ G.Adj w₂ w₁)
    (hx_w₁ : ∀ u : {x : V | x ≠ v₁ ∧ x ∉ L₁}, T.Adj x.val u.val → G.Adj w₁ (φ u))
    (hcard_ext : L₁.card ≤ (G.neighborFinset w₂ \ Finset.univ.image φ).card + 1) :
    T.IsContained G := by
  let r₀' : {x : V | x ≠ v₁ ∧ x ∉ L₁} := ⟨r₀, ⟨hr₀_ne, hr₀_notMem⟩⟩
  have hxr₀' : r₀' ≠ x := fun h => hx_r₀ (congrArg Subtype.val h).symm
  have hw₁_range : w₁ ∉ Set.range φ := by
    rintro ⟨u, rfl⟩
    exact hw₁_notMem (Finset.mem_image_of_mem φ (Finset.mem_univ u))
  let φ' := replaceVertexCopy φ x hw₁_range hx_w₁
  have hw₂_notMem' : w₂ ∉ Finset.univ.image φ' := by
    intro hw₂'
    have hins := image_replaceVertexCopy_subset φ x hw₁_range hx_w₁ hw₂'
    rw [Finset.mem_insert, Finset.mem_erase] at hins
    rcases hins with rfl | ⟨_, hz_img⟩
    · exact hw_ne rfl
    · exact hw₂_notMem hz_img
  have hadj' : G.Adj (φ' r₀') w₂ := by
    have hne : φ' r₀' = φ r₀' := replaceVertexCopy_apply_ne φ x hw₁_range hx_w₁ hxr₀'
    rw [hne]
    exact hr₀_w₂
  have hsub : insert (φ x) (G.neighborFinset w₂ \ Finset.univ.image φ) ⊆
      G.neighborFinset w₂ \ Finset.univ.image φ' := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_sdiff] at hz
    rw [Finset.mem_sdiff]
    rcases hz with rfl | ⟨hz_nb, hz_notMem⟩
    · exact ⟨(G.mem_neighborFinset _ _).mpr hx_w₂, notMem_image_replaceVertexCopy φ x hw₁_range hx_w₁⟩
    · refine ⟨hz_nb, fun hz' => ?_⟩
      have hins := image_replaceVertexCopy_subset φ x hw₁_range hx_w₁ hz'
      rw [Finset.mem_insert, Finset.mem_erase] at hins
      rcases hins with rfl | ⟨_, hz_img⟩
      · exact hw₂_w₁ ((G.mem_neighborFinset _ _).mp hz_nb)
      · exact hz_notMem hz_img
  have hφx_notMem_sdiff : φ x ∉ G.neighborFinset w₂ \ Finset.univ.image φ := by
    rw [Finset.mem_sdiff]
    exact fun h => h.2 (Finset.mem_image_of_mem φ (Finset.mem_univ x))
  have hcard' : L₁.card ≤ (G.neighborFinset w₂ \ Finset.univ.image φ').card := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hφx_notMem_sdiff] at hle
    omega
  exact ⟨extendCopyOfBranchStar L₁ hv₁_notMem hr₀_ne hr₀_notMem hL₁ hv₁ φ' hw₂_notMem' hadj' hcard'⟩

/-- In any tree `T` with `(internalSet T).Nonempty`, there are at least two distinct leaves outside
`internalSet T`, so `(internalSet T).card + 2 ≤ Fintype.card V`. -/
theorem internalSet_card_add_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (hne : (internalSet T).Nonempty) :
    (internalSet T).card + 2 ≤ Fintype.card V := by
  obtain ⟨r, hr⟩ := hne
  by_cases hcard1 : (internalSet T).card ≤ 1
  · obtain ⟨y₁, y₂, hy_ne, hadj₁, hadj₂⟩ := mem_internalSet_iff.mp hr
    have hr_y₁ : r ≠ y₁ := T.ne_of_adj hadj₁
    have hr_y₂ : r ≠ y₂ := T.ne_of_adj hadj₂
    have hcard_triple : ({r, y₁, y₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hy_ne]
      · simp [hr_y₁, hr_y₂]
    have hle := Finset.card_le_univ ({r, y₁, y₂} : Finset V)
    omega
  · have hne_erase₀ : ((internalSet T).erase r).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.pred_card_le_card_erase (s := internalSet T) (a := r)
      omega
    obtain ⟨u₁, hu₁_mem, _, hu₁_no_child⟩ := exists_max_depth_internalSet hT hne_erase₀
    have hu₁_ne : u₁ ≠ r := (Finset.mem_erase.mp hu₁_mem).1
    have hu₁_int : u₁ ∈ internalSet T := (Finset.mem_erase.mp hu₁_mem).2
    have hcore₁ := isCoreLeaf_of_no_internal_child hT hr hu₁_int hu₁_ne hu₁_no_child
    have hne_erase₁ : ((internalSet T).erase u₁).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := Finset.pred_card_le_card_erase (s := internalSet T) (a := u₁)
      omega
    obtain ⟨u₂, hu₂_mem, _, hu₂_no_child⟩ := exists_max_depth_internalSet hT hne_erase₁
    have hu₂_ne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂_mem).1
    have hu₂_int : u₂ ∈ internalSet T := (Finset.mem_erase.mp hu₂_mem).2
    have hcore₂ := isCoreLeaf_of_no_internal_child hT hu₁_int hu₂_int hu₂_ne hu₂_no_child
    obtain ⟨l₁, hl₁⟩ := hcore₁.nonempty
    obtain ⟨l₂, hl₂⟩ := hcore₂.nonempty
    have hl₁_not_int : l₁ ∉ internalSet T :=
      Finset.disjoint_left.mp hcore₁.disjoint_internal hl₁
    have hl₂_not_int : l₂ ∉ internalSet T :=
      Finset.disjoint_left.mp hcore₂.disjoint_internal hl₂
    have hl_ne : l₁ ≠ l₂ := by
      intro h_eq
      subst h_eq
      exact Finset.disjoint_left.mp (hcore₁.disjoint_of_ne hcore₂ hu₂_ne.symm) hl₁ hl₂
    have hle := Finset.card_le_univ (insert l₁ (insert l₂ (internalSet T)))
    rw [Finset.card_insert_of_notMem (by simp [hl_ne, hl₁_not_int]),
      Finset.card_insert_of_notMem hl₂_not_int] at hle
    omega

/-- Any tree `T` on `k + 1` vertices with `k ≤ 4` has `(internalSet T).card ≤ 3`. -/
theorem internalSet_card_le_three_of_le_four {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1) (hk4 : k ≤ 4) :
    (internalSet T).card ≤ 3 := by
  by_cases hne : (internalSet T).Nonempty
  · have h := internalSet_card_add_two_le hT hne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- In a minimal counterexample `G` at `(n, k)` with `k ≤ 4`, every tree `T` on `k + 1` vertices
is contained in `G`. -/
theorem isContained_of_le_four {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hT : T.IsTree) (hcardV : Fintype.card V = k + 1) (hk4 : k ≤ 4) :
    T.IsContained G :=
  isContained_of_internalSet_card_le_three hG hT hcardV
    (internalSet_card_le_three_of_le_four hT hcardV hk4)

/-- General vertex-minimal counterexample elimination: if a tree `T : SimpleGraph (Fin (k + 1))`
is contained in every minimal counterexample `G'` at parameter `k`, then `T` is contained in every
graph `G : SimpleGraph (Fin n)` with `k + 1 ≤ n` and `((k : ℚ) - 1) / 2 * n + 1 ≤ G.edgeSet.ncard`. -/
theorem isContained_of_minimalCounterexample_elim {n k : ℕ} (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1)))
    (h_elim : ∀ (m : ℕ) (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj],
      IsMinimalCounterexample m k G' → T.IsContained G') :
    T.IsContained G := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    exact erdos_548_zero hk G T
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    suffices h_nat : ∀ (m : ℕ), k + 1 ≤ m → ∀ (G' : SimpleGraph (Fin m)) [DecidableRel G'.Adj],
        (k - 1) * m + 2 ≤ 2 * G'.edgeFinset.card → T.IsContained G' from
      h_nat n hk G (edge_bound_nat hk1 G H)
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm G' _ he'
      by_contra hnot
      exact hnot (h_elim m G' (isMinimalCounterexample_of_minimal hm he' hnot
        (fun m' hm1 hm2 G'' _ he'' => ih m' hm2 hm1 G'' he'')))

/-- Every graph `G` on `n ≥ k + 1` vertices with at least `(k - 1) / 2 * n + 1` edges contains
every tree `T` on `k + 1` vertices with `(internalSet T).card ≤ 3` (including all trees of
diameter `≤ 4`). -/
theorem erdos_548_of_internalSet_card_le_three (n k : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hcard_int : (internalSet T).card ≤ 3) :
    T.IsContained G :=
  isContained_of_minimalCounterexample_elim hk G H T (fun _ _G' _ hG' =>
    isContained_of_internalSet_card_le_three hG' hT (Fintype.card_fin (k + 1)) hcard_int)

/-- Every graph `G` on `n ≥ k + 1` vertices with at least `(k - 1) / 2 * n + 1` edges contains
every tree `T` on `k + 1` vertices whenever `k ≤ 4`. -/
theorem erdos_548_of_le_four (n k : ℕ) (hk : k + 1 ≤ n) (hk4 : k ≤ 4)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) :
    T.IsContained G :=
  erdos_548_of_internalSet_card_le_three n k hk G H T hT
    (internalSet_card_le_three_of_le_four hT (Fintype.card_fin (k + 1)) hk4)

/-- Every graph `G` on `n ≥ k + 1` vertices with at least `(k - 1) / 2 * n + 1` edges contains
every double broom `T` on `k + 1` vertices of arbitrary diameter `d + 2`. -/
theorem erdos_548_of_double_broom (n k d : ℕ) (hk : k + 1 ≤ n)
    (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (L₁ L₂ : Finset (Fin (k + 1))) (hdisj : Disjoint L₁ L₂)
    (p : Fin (d + 1) ↪ Fin (k + 1))
    (hp_notMem : ∀ a : Fin (d + 1), p a ∉ L₁ ∪ L₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : Fin (k + 1), T.Adj l w ↔ w = p 0)
    (hL₂ : ∀ l ∈ L₂, ∀ w : Fin (k + 1), T.Adj l w ↔ w = p (Fin.last d))
    (h_path_adj : ∀ a b : Fin (d + 1),
      T.Adj (p a) (p b) ↔ (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ))
    (hcov : ∀ x : Fin (k + 1), x ∉ L₁ ∪ L₂ → x ∈ Finset.univ.image p) :
    T.IsContained G :=
  isContained_of_minimalCounterexample_elim hk G H T (fun _ _G' _ hG' =>
    isContained_of_double_broom hG' hT (Fintype.card_fin (k + 1)) L₁ L₂ hdisj p hp_notMem
      hL₁ hL₂ h_path_adj hcov)

/-- Removing two disjoint leaf-stars `L₁` (at `v₁`) and `L₂` (at `v₂`) from a tree `T` yields a tree. -/
theorem isTree_induce_notMem_of_two_stars {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    {v₁ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂) :
    (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree := by
  have hv₁_L₁ : v₁ ∉ L₁ := fun h => hv₁ (Finset.mem_union_left L₂ h)
  have hv₂_L₁ : v₂ ∉ L₁ := fun h => hv₂ (Finset.mem_union_left L₂ h)
  have hT' : (moveLeaves T L₁ v₂ hv₂_L₁).IsTree := isTree_moveLeaves hT L₁ hv₁_L₁ hv₂_L₁ hL₁
  have hL₁₂ : ∀ l ∈ L₁ ∪ L₂, ∀ w : V, (moveLeaves T L₁ v₂ hv₂_L₁).Adj l w ↔ w = v₂ := by
    intro l hl w
    rcases Finset.mem_union.mp hl with hl₁ | hl₂
    · exact moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hl₁ w
    · have hl_not_L₁ : l ∉ L₁ := Finset.disjoint_right.mp hdisj hl₂
      by_cases hw : w ∈ L₁
      · rw [(moveLeaves T L₁ v₂ hv₂_L₁).adj_comm, moveLeaves_adj_of_mem T L₁ v₂ hv₂_L₁ hw]
        exact ⟨fun h => False.elim (hv₂ (Finset.mem_union_right L₁ (h ▸ hl₂))),
          fun h => False.elim (hv₂_L₁ (h ▸ hw))⟩
      · rw [moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁ hl_not_L₁ hw]
        exact hL₂ l hl₂ w
  have heq : (moveLeaves T L₁ v₂ hv₂_L₁).induce {x : V | x ∉ L₁ ∪ L₂} =
      T.induce {x : V | x ∉ L₁ ∪ L₂} := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    exact moveLeaves_adj_of_notMem T L₁ v₂ hv₂_L₁
      (fun h => hx (Finset.mem_union_left L₂ h))
      (fun h => hy (Finset.mem_union_left L₂ h))
  rw [← heq]
  exact isTree_induce_notMem_of_leaves hT' (L₁ ∪ L₂) hv₂ hL₁₂

/-- **Root-Target Depth-One Collapse Theorem (`★★★_ROOT-TARGET-COLLAPSE`):**
When moving a core-leaf star `L₁` from `v₁` directly to its parent `r₀` (`v₂ = r₀`, `L₂ = ∅`),
the root `r₀` is itself the target vertex and is eliminated at depth `0` by `copyCompSwapParent` and
`isContained_of_target_hit`, while all depth-`1` vertices are eliminated by `mem_shadow_of_treeParent_root_or_child`.
Thus if `E'` covers all vertices at depth `≥ 2` from `r₀` and `E'.card + L₁.card ≤ 1`, then `T.IsContained G`. -/
theorem isContained_of_root_target_depth_one {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1)
    {v₁ r₀ : V} (L₁ : Finset V)
    (hv₁ : v₁ ∉ L₁ ∪ (∅ : Finset V)) (hr₀ : r₀ ∉ L₁ ∪ (∅ : Finset V))
    (hv_ne : v₁ ≠ r₀)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hT₁₀ : (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}).IsTree)
    (hv₁_core : ∀ w : V, w ∉ L₁ ∪ (∅ : Finset V) → (T.Adj v₁ w ↔ w = r₀))
    (E' : Finset {x : V | x ∉ L₁ ∪ (∅ : Finset V)})
    (hE_card : E'.card + L₁.card ≤ 1)
    (hE_cover : ∀ x : {x : V | x ∉ L₁ ∪ (∅ : Finset V)}, x ≠ ⟨v₁, hv₁⟩ → x ∉ E' →
      x = ⟨r₀, hr₀⟩ ∨ treeParent hT₁₀ ⟨r₀, hr₀⟩ x = ⟨r₀, hr₀⟩)
    (hmove : (moveLeaves T L₁ r₀ (fun h => hr₀ (Finset.mem_union_left ∅ h))).IsContained G) :
    T.IsContained G := by
  have hdisj : Disjoint L₁ (∅ : Finset V) := Finset.disjoint_empty_right L₁
  have hL₂ : ∀ l ∈ (∅ : Finset V), ∀ w : V, T.Adj l w ↔ w = r₀ := by
    intro l hl
    exact False.elim (Finset.notMem_empty l hl)
  have hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ (∅ : Finset V)},
      (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}).Adj ⟨v₁, hv₁⟩ w ↔ w = ⟨r₀, hr₀⟩ := by
    intro w
    exact (hv₁_core w.1 w.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  apply isContained_of_parent_map_moveLeaves hG hcardV L₁ ∅ hdisj hv₁ hr₀ hv_ne hL₁ hL₂
    E' (by simpa using hE_card) (treeParent hT₁₀ ⟨r₀, hr₀⟩) _ hmove
  intro S φ hS_mem hcard_r₀ x hx_ne hx_E _ hall
  by_cases hxr : x = ⟨r₀, hr₀⟩
  · subst hxr
    right
    have hnb : ∀ y : {x : V | x ∉ L₁ ∪ (∅ : Finset V)},
        (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}).Adj ⟨r₀, hr₀⟩ y → y ≠ ⟨v₁, hv₁⟩ →
        G.Adj (φ ⟨v₁, hv₁⟩) (φ y) := by
      intro y hadj hy_ne
      rcases (adj_iff_treeParent hT₁₀ ⟨r₀, hr₀⟩ ⟨r₀, hr₀⟩ y).mp hadj with ⟨_, hpy⟩ | ⟨hne, _⟩
      · exact hall y hy_ne hpy
      · exact False.elim (hne rfl)
    let φ' := copyCompSwapParent φ hv₁_adj hnb
    have himg : Finset.univ.image φ' = Finset.univ.image φ :=
      image_univ_comp_equiv φ (Equiv.swap ⟨v₁, hv₁⟩ ⟨r₀, hr₀⟩)
    have h_apply : φ' ⟨v₁, hv₁⟩ = φ ⟨r₀, hr₀⟩ := by
      change φ (Equiv.swap ⟨v₁, hv₁⟩ ⟨r₀, hr₀⟩ ⟨v₁, hv₁⟩) = φ ⟨r₀, hr₀⟩
      rw [Equiv.swap_apply_left]
    exact isContained_of_target_hit L₁ ∅ hv₁ hr₀ hL₁ hL₂ φ'
      (by rw [himg, h_apply]; exact hcard_r₀) (Nat.zero_le _)
  · left
    have hxr₀ : r₀ ≠ x.val := fun h => hxr (Subtype.ext h.symm)
    exact mem_shadow_of_treeParent_root_or_child hT₁₀ hS_mem φ hcard_r₀ hv_ne.symm hxr₀
      hv₁_adj (hE_cover x hx_ne hx_E) hall

/-- Restrict a copy `φ : Copy (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}) G` by dropping `v₁`
to obtain a copy of `T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}` in `G`. -/
def restrictCopyDropCoreLeaf {V W : Type*} [DecidableEq V] {T : SimpleGraph V} {G : SimpleGraph W}
    (v₁ : V) {L₁ : Finset V}
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}) G) :
    Copy (T.induce {x : V | x ≠ v₁ ∧ x ∉ L₁}) G where
  toHom :=
    { toFun := fun u => φ ⟨u.val, Finset.notMem_union.mpr ⟨u.property.2, Finset.notMem_empty _⟩⟩
      map_rel' := fun hab => φ.toHom.map_adj hab }
  injective' := by
    intro a b h
    exact Subtype.ext
      (congrArg (Subtype.val : {x : V | x ∉ L₁ ∪ (∅ : Finset V)} → V) (φ.injective h))

@[simp]
theorem restrictCopyDropCoreLeaf_apply {V W : Type*} [DecidableEq V] {T : SimpleGraph V} {G : SimpleGraph W}
    (v₁ : V) {L₁ : Finset V}
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}) G)
    (u : {x : V | x ≠ v₁ ∧ x ∉ L₁}) :
    restrictCopyDropCoreLeaf v₁ φ u =
      φ ⟨u.val, Finset.notMem_union.mpr ⟨u.property.2, Finset.notMem_empty _⟩⟩ :=
  rfl

theorem image_restrictCopyDropCoreLeaf {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {T : SimpleGraph V} {G : SimpleGraph W}
    {v₁ : V} {L₁ : Finset V} (hv₁ : v₁ ∉ L₁ ∪ (∅ : Finset V))
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}) G) :
    Finset.univ.image (restrictCopyDropCoreLeaf v₁ φ) =
      (Finset.univ.image φ).erase (φ ⟨v₁, hv₁⟩) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
    restrictCopyDropCoreLeaf_apply]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun h => u.property.1
      (congrArg (Subtype.val : {x : V | x ∉ L₁ ∪ (∅ : Finset V)} → V) (φ.injective h)), ?_⟩
    exact ⟨⟨u.val, Finset.notMem_union.mpr ⟨u.property.2, Finset.notMem_empty _⟩⟩, rfl⟩
  · rintro ⟨hz_ne, ⟨x, rfl⟩⟩
    have hx_ne : x.val ≠ v₁ := fun h => hz_ne (congrArg φ (Subtype.ext h))
    have hx_L₁ : x.val ∉ L₁ := fun h => x.property (Finset.mem_union_left _ h)
    exact ⟨⟨x.val, ⟨hx_ne, hx_L₁⟩⟩, rfl⟩

/-- **Cross-Swap Theorem on `T \ L₁` (`★★★_T10-CROSS-SWAP`):**
Given a copy `φ : Copy (T.induce {x : V | x ∉ L₁ ∪ ∅}) G`, an external neighbor `w₂ ∉ Finset.univ.image φ`
of `φ ⟨r₀, hr₀⟩`, and a vertex `x ≠ ⟨v₁, hv₁⟩, ⟨r₀, hr₀⟩` such that `φ ⟨v₁, hv₁⟩` is adjacent in `G` to
`φ u` for every neighbor `u` of `x` in `T \ ({v₁} ∪ L₁)`, `G.Adj w₂ (φ x)`, `¬ G.Adj w₂ (φ ⟨v₁, hv₁⟩)`,
and `L₁.card ≤ (G.neighborFinset w₂ \ Finset.univ.image φ).card + 1`, we have `T.IsContained G`. -/
theorem isContained_of_t10_cross_swap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ r₀ : V} (L₁ : Finset V) (hv₁_notMem : v₁ ∉ L₁)
    (hr₀_ne : r₀ ≠ v₁) (hr₀_notMem : r₀ ∉ L₁)
    (hL₁ : ∀ l ∈ L₁, ∀ u : V, T.Adj l u ↔ u = v₁)
    (hv₁_adj : ∀ u : V, T.Adj v₁ u ↔ u = r₀ ∨ u ∈ L₁)
    (hv₁ : v₁ ∉ L₁ ∪ (∅ : Finset V)) (hr₀ : r₀ ∉ L₁ ∪ (∅ : Finset V))
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}) G)
    {w₂ : Fin n} (hw₂_notMem : w₂ ∉ Finset.univ.image φ)
    (hr₀_w₂ : G.Adj (φ ⟨r₀, hr₀⟩) w₂)
    (x : {x : V | x ∉ L₁ ∪ (∅ : Finset V)}) (hx_v₁ : x ≠ ⟨v₁, hv₁⟩) (hx_r₀ : x.val ≠ r₀)
    (hx_w₂ : G.Adj w₂ (φ x)) (hw₂_w₁ : ¬ G.Adj w₂ (φ ⟨v₁, hv₁⟩))
    (hx_w₁ : ∀ u : {x : V | x ≠ v₁ ∧ x ∉ L₁}, T.Adj x.val u.val →
      G.Adj (φ ⟨v₁, hv₁⟩) (restrictCopyDropCoreLeaf v₁ φ u))
    (hcard_ext : L₁.card ≤ (G.neighborFinset w₂ \ Finset.univ.image φ).card + 1) :
    T.IsContained G := by
  let φ_sub := restrictCopyDropCoreLeaf v₁ φ
  have himg : Finset.univ.image φ_sub = (Finset.univ.image φ).erase (φ ⟨v₁, hv₁⟩) :=
    image_restrictCopyDropCoreLeaf hv₁ φ
  have hw₁_notMem : φ ⟨v₁, hv₁⟩ ∉ Finset.univ.image φ_sub := by
    rw [himg]
    exact Finset.notMem_erase _ _
  have hw₂_notMem' : w₂ ∉ Finset.univ.image φ_sub := by
    rw [himg]
    exact fun h => hw₂_notMem (Finset.mem_of_mem_erase h)
  have hw_ne : φ ⟨v₁, hv₁⟩ ≠ w₂ := fun h =>
    hw₂_notMem (h ▸ Finset.mem_image_of_mem φ (Finset.mem_univ _))
  let x' : {x : V | x ≠ v₁ ∧ x ∉ L₁} :=
    ⟨x.val, ⟨fun h => hx_v₁ (Subtype.ext h), fun h => x.property (Finset.mem_union_left _ h)⟩⟩
  have hsub : G.neighborFinset w₂ \ Finset.univ.image φ ⊆
      G.neighborFinset w₂ \ Finset.univ.image φ_sub := by
    rw [himg]
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.erase_subset _ _)
  have hcard_ext' : L₁.card ≤ (G.neighborFinset w₂ \ Finset.univ.image φ_sub).card + 1 := by
    have hle := Finset.card_le_card hsub
    omega
  exact isContained_of_multi_universal_cross_swap L₁ hv₁_notMem hr₀_ne hr₀_notMem hL₁ hv₁_adj φ_sub
    hw_ne hw₁_notMem hw₂_notMem' hr₀_w₂ x' hx_r₀ hx_w₂ hw₂_w₁ hx_w₁ hcard_ext'

/-- **`treeParent` Form of Cross-Swap on `T \ L₁` (`★★★_T10-TREEPARENT-CROSS-SWAP`):**
In `T₁₀ = T.induce {x : V | x ∉ L₁ ∪ ∅}` rooted at `⟨r₀, hr₀⟩`, if `x ≠ ⟨v₁, hv₁⟩, ⟨r₀, hr₀⟩`
has all its `treeParent`-children `y ≠ ⟨v₁, hv₁⟩` AND its `treeParent` adjacent to `φ ⟨v₁, hv₁⟩` in `G`,
and `w₂ ∉ Finset.univ.image φ` is an external neighbor of `φ ⟨r₀, hr₀⟩` with `G.Adj w₂ (φ x)`,
`¬ G.Adj w₂ (φ ⟨v₁, hv₁⟩)`, and `L₁.card ≤ (G.neighborFinset w₂ \ Finset.univ.image φ).card + 1`,
then `T.IsContained G`. -/
theorem isContained_of_t10_treeParent_cross_swap {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ r₀ : V} (L₁ : Finset V) (hv₁_notMem : v₁ ∉ L₁)
    (hr₀_ne : r₀ ≠ v₁) (hr₀_notMem : r₀ ∉ L₁)
    (hL₁ : ∀ l ∈ L₁, ∀ u : V, T.Adj l u ↔ u = v₁)
    (hv₁_adj : ∀ u : V, T.Adj v₁ u ↔ u = r₀ ∨ u ∈ L₁)
    (hv₁ : v₁ ∉ L₁ ∪ (∅ : Finset V)) (hr₀ : r₀ ∉ L₁ ∪ (∅ : Finset V))
    (hT₁₀ : (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}).IsTree)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}) G)
    {w₂ : Fin n} (hw₂_notMem : w₂ ∉ Finset.univ.image φ)
    (hr₀_w₂ : G.Adj (φ ⟨r₀, hr₀⟩) w₂)
    (x : {x : V | x ∉ L₁ ∪ (∅ : Finset V)}) (hx_v₁ : x ≠ ⟨v₁, hv₁⟩) (hx_r₀ : x.val ≠ r₀)
    (hx_w₂ : G.Adj w₂ (φ x)) (hw₂_w₁ : ¬ G.Adj w₂ (φ ⟨v₁, hv₁⟩))
    (hall : ∀ y : {x : V | x ∉ L₁ ∪ (∅ : Finset V)}, y ≠ ⟨v₁, hv₁⟩ →
      treeParent hT₁₀ ⟨r₀, hr₀⟩ y = x → G.Adj (φ ⟨v₁, hv₁⟩) (φ y))
    (hpar : G.Adj (φ ⟨v₁, hv₁⟩) (φ (treeParent hT₁₀ ⟨r₀, hr₀⟩ x)))
    (hcard_ext : L₁.card ≤ (G.neighborFinset w₂ \ Finset.univ.image φ).card + 1) :
    T.IsContained G := by
  apply isContained_of_t10_cross_swap L₁ hv₁_notMem hr₀_ne hr₀_notMem hL₁ hv₁_adj hv₁ hr₀ φ
    hw₂_notMem hr₀_w₂ x hx_v₁ hx_r₀ hx_w₂ hw₂_w₁ _ hcard_ext
  intro u hadj
  let u₀ : {x : V | x ∉ L₁ ∪ (∅ : Finset V)} :=
    ⟨u.val, Finset.notMem_union.mpr ⟨u.property.2, Finset.notMem_empty _⟩⟩
  have hu₀_ne : u₀ ≠ ⟨v₁, hv₁⟩ := fun h =>
    u.property.1 (congrArg (Subtype.val : {x : V | x ∉ L₁ ∪ (∅ : Finset V)} → V) h)
  have hadj₀ : (T.induce {x : V | x ∉ L₁ ∪ (∅ : Finset V)}).Adj x u₀ := hadj
  rcases (adj_iff_treeParent hT₁₀ ⟨r₀, hr₀⟩ x u₀).mp hadj₀ with ⟨_, hpu⟩ | ⟨_, hpx⟩
  · exact hall u₀ hu₀_ne hpu
  · rw [restrictCopyDropCoreLeaf_apply]
    change G.Adj (φ ⟨v₁, hv₁⟩) (φ u₀)
    rw [← hpx]
    exact hpar

/-- **Parent-Fallback Shift Bound (`★★★_PARENT-FALLBACK-SHIFT`):**
Suppose `r₀' ∈ E'`, and `F : Finset V'` is a set of depth-`2` vertices (`∀ z ∈ F, parent (parent z) = r₀'`
and `parent z ≠ v₁'`) on which `parent` is injective (`Set.InjOn parent F`).
Then sending `x` to a non-neighbor child `y` (`parent y = x`) if one exists, and falling back to
`c x = parent x` when all children of `x` are in `N_G(φ v₁')`, is injective on `(A' \ E')` (since
`parent (c x) = x ≠ r₀'` in the `then` branch and `parent (c z) = r₀'` for `z ∈ F` in the `else` branch)
and supplies BOTH `hall` and `G.Adj (φ v₁') (φ (parent z))` for `z ∈ F`! -/
theorem card_sdiff_le_of_parent_fallback {V' : Type*} [Fintype V'] [DecidableEq V'] {n : ℕ}
    {T' : SimpleGraph V'} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (φ : Copy T' G) (v₁' r₀' : V') (S : Finset (Fin n)) (E' F : Finset V')
    (parent : V' → V')
    (hr₀_E : r₀' ∈ E')
    (hF_inj : Set.InjOn parent F)
    (hF_depth : ∀ z ∈ F, parent (parent z) = r₀' ∧ parent z ≠ v₁')
    (h_conj₁ : ∀ x : V', x ≠ v₁' → x ∉ E' → x ∉ F → G.Adj (φ v₁') (φ x) →
      (∀ y : V', y ≠ v₁' → parent y = x → G.Adj (φ v₁') (φ y)) → φ x ∈ S)
    (h_conj₂ : ∀ z ∈ F, z ≠ v₁' → z ∉ E' → G.Adj (φ v₁') (φ z) →
      (∀ y : V', y ≠ v₁' → parent y = z → G.Adj (φ v₁') (φ y)) →
      G.Adj (φ v₁') (φ (parent z)) → φ z ∈ S) :
    ((G.neighborFinset (φ v₁') ∩ (Finset.univ.image φ).erase (φ v₁')) \ S).card ≤
      ((Finset.univ.image φ).erase (φ v₁') \ G.neighborFinset (φ v₁')).card + E'.card := by
  classical
  let P (x y : V') : Prop := y ≠ v₁' ∧ parent y = x ∧ ¬ G.Adj (φ v₁') (φ y)
  let c (x : V') : V' := if h : ∃ y : V', P x y then Classical.choose h else parent x
  have h_mem_F : ∀ x ∈ ((Finset.univ.erase v₁').filter (fun x => G.Adj (φ v₁') (φ x) ∧ φ x ∉ S)) \ E',
      ¬ (∃ y : V', P x y) → x ∈ F := by
    intro x hx hno
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase] at hx
    by_contra hxF
    have hall : ∀ y : V', y ≠ v₁' → parent y = x → G.Adj (φ v₁') (φ y) := by
      intro y hy_ne hpy
      by_contra hnotAdj
      exact hno ⟨y, hy_ne, hpy, hnotAdj⟩
    exact hx.1.2.2 (h_conj₁ x hx.1.1.1 hx.2 hxF hx.1.2.1 hall)
  apply card_sdiff_le_of_tree_shift φ v₁' S E' c
  · intro x₁ hx₁ x₂ hx₂ h_eq
    rw [Finset.mem_coe] at hx₁ hx₂
    have hx₁_ne_r₀ : x₁ ≠ r₀' := fun h => (Finset.mem_sdiff.mp hx₁).2 (h ▸ hr₀_E)
    have hx₂_ne_r₀ : x₂ ≠ r₀' := fun h => (Finset.mem_sdiff.mp hx₂).2 (h ▸ hr₀_E)
    by_cases h₁ : ∃ y : V', P x₁ y <;> by_cases h₂ : ∃ y : V', P x₂ y
    · have hc₁ : c x₁ = Classical.choose h₁ := dif_pos h₁
      have hc₂ : c x₂ = Classical.choose h₂ := dif_pos h₂
      have hp₁ : parent (c x₁) = x₁ := hc₁ ▸ (Classical.choose_spec h₁).2.1
      have hp₂ : parent (c x₂) = x₂ := hc₂ ▸ (Classical.choose_spec h₂).2.1
      exact hp₁.symm.trans ((congrArg parent h_eq).trans hp₂)
    · have hc₁ : c x₁ = Classical.choose h₁ := dif_pos h₁
      have hc₂ : c x₂ = parent x₂ := dif_neg h₂
      have hp₁ : parent (c x₁) = x₁ := hc₁ ▸ (Classical.choose_spec h₁).2.1
      have hp₂ : parent (c x₂) = r₀' := hc₂ ▸ (hF_depth x₂ (h_mem_F x₂ hx₂ h₂)).1
      exact False.elim (hx₁_ne_r₀ (hp₁.symm.trans ((congrArg parent h_eq).trans hp₂)))
    · have hc₁ : c x₁ = parent x₁ := dif_neg h₁
      have hc₂ : c x₂ = Classical.choose h₂ := dif_pos h₂
      have hp₁ : parent (c x₁) = r₀' := hc₁ ▸ (hF_depth x₁ (h_mem_F x₁ hx₁ h₁)).1
      have hp₂ : parent (c x₂) = x₂ := hc₂ ▸ (Classical.choose_spec h₂).2.1
      exact False.elim (hx₂_ne_r₀ (hp₂.symm.trans ((congrArg parent h_eq.symm).trans hp₁)))
    · have hc₁ : c x₁ = parent x₁ := dif_neg h₁
      have hc₂ : c x₂ = parent x₂ := dif_neg h₂
      exact hF_inj (h_mem_F x₁ hx₁ h₁) (h_mem_F x₂ hx₂ h₂) (hc₁.symm.trans (h_eq.trans hc₂))
  · intro x hx
    by_cases h : ∃ y : V', P x y
    · have hc : c x = Classical.choose h := dif_pos h
      exact hc ▸ (Classical.choose_spec h).1
    · have hc : c x = parent x := dif_neg h
      exact hc ▸ (hF_depth x (h_mem_F x hx h)).2
  · intro x hx hadj
    by_cases h : ∃ y : V', P x y
    · have hc : c x = Classical.choose h := dif_pos h
      exact False.elim ((Classical.choose_spec h).2.2 (hc ▸ hadj))
    · have hc : c x = parent x := dif_neg h
      have hxF : x ∈ F := h_mem_F x hx h
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase] at hx
      have hall : ∀ y : V', y ≠ v₁' → parent y = x → G.Adj (φ v₁') (φ y) := by
        intro y hy_ne hpy
        by_contra hnotAdj
        exact h ⟨y, hy_ne, hpy, hnotAdj⟩
      exact h_conj₂ x hxF hx.1.1.1 hx.2 hx.1.2.1 hall (hc ▸ hadj)

/-- **Parent-Fallback Move-Leaves Collapse Theorem (`★★★_PARENT-FALLBACK-COLLAPSE`):**
Combines `two_star_moveLeaves_witness` with `card_sdiff_le_of_parent_fallback`: when `r₀' ∈ E'` and
`E'.card + L₁.card ≤ L₂.card + 1`, any set `F` of depth-`2` vertices on which `parent` is injective
receives BOTH `hall` (`∀ y ≠ v₁', parent y = z → G.Adj (φ v₁') (φ y)`) AND `G.Adj (φ v₁') (φ (parent z))`! -/
theorem isContained_of_parent_fallback_moveLeaves {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1)
    {v₁ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂) (hv_ne : v₁ ≠ v₂)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (r₀' : {x : V | x ∉ L₁ ∪ L₂})
    (E' F : Finset {x : V | x ∉ L₁ ∪ L₂})
    (hE_card : E'.card + L₁.card ≤ L₂.card + 1)
    (hr₀_E : r₀' ∈ E')
    (parent : {x : V | x ∉ L₁ ∪ L₂} → {x : V | x ∉ L₁ ∪ L₂})
    (hF_inj : Set.InjOn parent F)
    (hF_depth : ∀ z ∈ F, parent (parent z) = r₀' ∧ parent z ≠ ⟨v₁, hv₁⟩)
    (h_conj₁ : ∀ (S : Finset (Fin n)) (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G),
      (∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
        L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
        φ' ⟨v₁, hv₁⟩ ∈ S) →
      L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card →
      ∀ x : {x : V | x ∉ L₁ ∪ L₂}, x ≠ ⟨v₁, hv₁⟩ → x ∉ E' → x ∉ F →
        G.Adj (φ ⟨v₁, hv₁⟩) (φ x) →
        (∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ≠ ⟨v₁, hv₁⟩ → parent y = x →
          G.Adj (φ ⟨v₁, hv₁⟩) (φ y)) →
        φ x ∈ S ∨ T.IsContained G)
    (h_conj₂ : ∀ (S : Finset (Fin n)) (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G),
      (∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
        L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
        φ' ⟨v₁, hv₁⟩ ∈ S) →
      L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card →
      ∀ z ∈ F, z ≠ ⟨v₁, hv₁⟩ → z ∉ E' →
        G.Adj (φ ⟨v₁, hv₁⟩) (φ z) →
        (∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ≠ ⟨v₁, hv₁⟩ → parent y = z →
          G.Adj (φ ⟨v₁, hv₁⟩) (φ y)) →
        G.Adj (φ ⟨v₁, hv₁⟩) (φ (parent z)) →
        φ z ∈ S ∨ T.IsContained G)
    (hmove : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G) :
    T.IsContained G := by
  classical
  by_contra hnot
  rcases two_star_moveLeaves_witness hG hcardV hnot L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂ hmove
    with ⟨S, φ, hS_mem, _, hcard_v₂, _, hineq⟩
  have hbound := card_sdiff_le_of_parent_fallback φ ⟨v₁, hv₁⟩ r₀' S E' F parent hr₀_E hF_inj hF_depth
    (fun x hx_ne hx_E hx_F hadj_x hall =>
      (h_conj₁ S φ hS_mem hcard_v₂ x hx_ne hx_E hx_F hadj_x hall).resolve_right hnot)
    (fun z hzF hz_ne hz_E hadj_z hall hpar =>
      (h_conj₂ S φ hS_mem hcard_v₂ z hzF hz_ne hz_E hadj_z hall hpar).resolve_right hnot)
  omega

/-- **Universal Any-Depth Leaf-Vertex Transposition (`★★★_SWAP-ANY-DEPTH`):**
If `v₁'` has unique neighbor `r₀'` in `T'`, `z ≠ r₀'`, `G.Adj (ψ r₀') (ψ z)`, and `ψ v₁'` is adjacent
in `G` to `ψ u` for every `T'`-neighbor `u` of `z`, then `ψ ∘ Equiv.swap v₁' z` is a valid copy of `T'`
in `G` mapping `v₁'` to `ψ z`. -/
def copyCompSwapAnyDepth {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) {v₁' z r₀' : V'}
    (hv₁ : ∀ w : V', T'.Adj v₁' w ↔ w = r₀')
    (hz_r₀ : z ≠ r₀')
    (hrz : G.Adj (ψ r₀') (ψ z))
    (hnb : ∀ u : V', T'.Adj z u → G.Adj (ψ v₁') (ψ u)) : Copy T' G :=
  copyCompEquivOfAdj ψ (Equiv.swap v₁' z) (by
    intro a b hab
    by_cases hvz : v₁' = z
    · subst hvz
      simp only [Equiv.swap_self]
      exact ψ.toHom.map_adj hab
    · have hr₀_v₁ : r₀' ≠ v₁' := T'.ne_of_adj ((hv₁ r₀').mpr rfl).symm
      have hr₀_z : r₀' ≠ z := hz_r₀.symm
      have hab_ne : a ≠ b := T'.ne_of_adj hab
      by_cases ha1 : a = v₁'
      · subst ha1
        have hb : b = r₀' := (hv₁ b).mp hab
        subst hb
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_z]
        exact hrz.symm
      · by_cases haz : a = z
        · subst haz
          have hb1 : b ≠ v₁' := fun h => hz_r₀ ((hv₁ a).mp (h ▸ hab.symm))
          have hbz : b ≠ a := hab_ne.symm
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb1 hbz]
          exact hnb b hab
        · by_cases hb1 : b = v₁'
          · subst hb1
            have ha : a = r₀' := (hv₁ a).mp hab.symm
            subst ha
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hr₀_z]
            exact hrz
          · by_cases hbz : b = z
            · subst hbz
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha1 haz]
              exact (hnb a hab.symm).symm
            · rw [Equiv.swap_apply_of_ne_of_ne ha1 haz, Equiv.swap_apply_of_ne_of_ne hb1 hbz]
              exact ψ.toHom.map_adj hab)

/-- In `T₁₂ = T.induce {x : V | x ∉ L₁ ∪ L₂}` rooted at `r₀'`, any vertex `z ≠ v₁', r₀', v₂'` at
arbitrary depth whose `treeParent`-children `y ≠ v₁'` AND `treeParent` are adjacent to `φ v₁'` in `G`,
and which satisfies `G.Adj (φ r₀') (φ z)`, belongs to `S`. -/
theorem mem_shadow_of_treeParent_any_depth {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {r₀ z : {x : V | x ∉ L₁ ∪ L₂}} (hv₂_v₁ : v₂ ≠ v₁) (hv₂_z : v₂ ≠ z.val)
    (hz_r₀ : z ≠ r₀)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hrz : G.Adj (φ r₀) (φ z))
    (hall : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ≠ ⟨v₁, hv₁⟩ → treeParent hT₁₂ r₀ y = z →
      G.Adj (φ ⟨v₁, hv₁⟩) (φ y))
    (hpar : G.Adj (φ ⟨v₁, hv₁⟩) (φ (treeParent hT₁₂ r₀ z))) :
    φ z ∈ S := by
  have hnb : ∀ u : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj z u → G.Adj (φ ⟨v₁, hv₁⟩) (φ u) := by
    intro u hadj
    have hu_ne : u ≠ ⟨v₁, hv₁⟩ := fun h => hz_r₀ ((hv₁_adj z).mp (h ▸ hadj.symm))
    rcases (adj_iff_treeParent hT₁₂ r₀ z u).mp hadj with ⟨_, hpu⟩ | ⟨_, hpz⟩
    · exact hall u hu_ne hpu
    · exact hpz ▸ hpar
  let φ' := copyCompSwapAnyDepth φ hv₁_adj hz_r₀ hrz hnb
  have himg : Finset.univ.image φ' = Finset.univ.image φ :=
    image_univ_comp_equiv φ (Equiv.swap ⟨v₁, hv₁⟩ z)
  have hne1 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ ⟨v₁, hv₁⟩ :=
    fun h => hv₂_v₁ (congrArg Subtype.val h)
  have hne2 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ z :=
    fun h => hv₂_z (congrArg Subtype.val h)
  have hv₂_eq : φ' ⟨v₂, hv₂⟩ = φ ⟨v₂, hv₂⟩ := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ z ⟨v₂, hv₂⟩) = φ ⟨v₂, hv₂⟩
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h_apply : φ' ⟨v₁, hv₁⟩ = φ z := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ z ⟨v₁, hv₁⟩) = φ z
    rw [Equiv.swap_apply_left]
  rw [← h_apply]
  apply hS φ'
  rw [himg, hv₂_eq]
  exact hcard

/-- **Depth-Two 3-Cycle Permutation (`★★★_DEPTH-TWO-3-CYCLE`):**
For any depth-`2` vertex `z` in `T'` with parent `p` (`T'.Adj r₀' p` and `T'.Adj p z`), the 3-cycle
`(v₁' ↦ z, z ↦ r₀', r₀' ↦ v₁')` fixes `p` (and all other children of `p`!) and maps `(p, z)` to `(p, r₀')`
(which is automatically an edge of `T'`) and `(v₁', r₀')` to `(z, v₁')` (which holds whenever `G.Adj (ψ v₁') (ψ z)`). -/
def copyCompThreeCycleDepthTwo {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) {v₁' r₀' z : V'}
    (hv₁ : ∀ w : V', T'.Adj v₁' w ↔ w = r₀')
    (hz_v₁ : z ≠ v₁') (hz_r₀ : z ≠ r₀')
    (hadj_z : G.Adj (ψ v₁') (ψ z))
    (hr₀_nb : ∀ q : V', T'.Adj r₀' q → q ≠ v₁' → G.Adj (ψ v₁') (ψ q))
    (hz_nb : ∀ u : V', T'.Adj z u → T'.Adj r₀' u ∨ G.Adj (ψ r₀') (ψ u)) : Copy T' G :=
  let σ : V' ≃ V' := (Equiv.swap v₁' z).trans (Equiv.swap v₁' r₀')
  have hr₀_v₁ : r₀' ≠ v₁' := T'.ne_of_adj ((hv₁ r₀').mpr rfl).symm
  have hσ_v₁ : σ v₁' = z := by
    change Equiv.swap v₁' r₀' (Equiv.swap v₁' z v₁') = z
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz_v₁ hz_r₀]
  have hσ_z : σ z = r₀' := by
    change Equiv.swap v₁' r₀' (Equiv.swap v₁' z z) = r₀'
    rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hσ_r₀ : σ r₀' = v₁' := by
    change Equiv.swap v₁' r₀' (Equiv.swap v₁' z r₀') = v₁'
    rw [Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hz_r₀.symm, Equiv.swap_apply_right]
  have hσ_other : ∀ u : V', u ≠ v₁' → u ≠ r₀' → u ≠ z → σ u = u := by
    intro u hu1 hur huz
    change Equiv.swap v₁' r₀' (Equiv.swap v₁' z u) = u
    rw [Equiv.swap_apply_of_ne_of_ne hu1 huz, Equiv.swap_apply_of_ne_of_ne hu1 hur]
  have hmain : ∀ a b : V', T'.Adj a b → (a = v₁' ∨ a = r₀' ∨ a = z) → G.Adj (ψ (σ a)) (ψ (σ b)) := by
    intro a b hab ha
    have hab_ne : a ≠ b := T'.ne_of_adj hab
    rcases ha with rfl | rfl | rfl
    · have hb : b = r₀' := (hv₁ b).mp hab
      subst hb
      rw [hσ_v₁, hσ_r₀]
      exact hadj_z.symm
    · rw [hσ_r₀]
      by_cases hb1 : b = v₁'
      · subst hb1
        rw [hσ_v₁]
        exact hadj_z
      · by_cases hbz : b = z
        · subst hbz
          rw [hσ_z]
          exact ψ.toHom.map_adj ((hv₁ a).mpr rfl)
        · rw [hσ_other b hb1 hab_ne.symm hbz]
          exact hr₀_nb b hab hb1
    · rw [hσ_z]
      have hb1 : b ≠ v₁' := fun h => hz_r₀ ((hv₁ a).mp (h ▸ hab.symm))
      by_cases hbr : b = r₀'
      · subst hbr
        rw [hσ_r₀]
        exact (ψ.toHom.map_adj ((hv₁ b).mpr rfl)).symm
      · rw [hσ_other b hb1 hbr hab_ne.symm]
        rcases hz_nb b hab with hadj_r₀ | hadj_G
        · exact ψ.toHom.map_adj hadj_r₀
        · exact hadj_G
  copyCompEquivOfAdj ψ σ (by
    intro a b hab
    by_cases ha : a = v₁' ∨ a = r₀' ∨ a = z
    · exact hmain a b hab ha
    · by_cases hb : b = v₁' ∨ b = r₀' ∨ b = z
      · exact (hmain b a hab.symm hb).symm
      · simp only [not_or] at ha hb
        rw [hσ_other a ha.1 ha.2.1 ha.2.2, hσ_other b hb.1 hb.2.1 hb.2.2]
        exact ψ.toHom.map_adj hab)

/-- Shadow membership from the depth-two 3-cycle `(v₁' ↦ z, z ↦ r₀', r₀' ↦ v₁')`:
for any depth-`2` vertex `z` (`treeParent (treeParent z) = r₀'`), if `G.Adj (φ v₁') (φ z)`,
all depth-`1` children `q ≠ v₁'` of `r₀'` are in `N_G(φ v₁')`, and all children `y` of `z`
are in `N_G(φ r₀')` (automatic when `z` is a leaf of `T₁₂`!), then `φ z ∈ S`. -/
theorem mem_shadow_of_threeCycle_depth_two {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {r₀ z : {x : V | x ∉ L₁ ∪ L₂}} (hv₂_v₁ : v₂ ≠ v₁) (hv₂_r₀ : v₂ ≠ r₀.val) (hv₂_z : v₂ ≠ z.val)
    (hz_v₁ : z ≠ ⟨v₁, hv₁⟩) (hz_r₀ : z ≠ r₀)
    (hpr : treeParent hT₁₂ r₀ z ≠ r₀)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hpz_depth : treeParent hT₁₂ r₀ (treeParent hT₁₂ r₀ z) = r₀)
    (hadj_z : G.Adj (φ ⟨v₁, hv₁⟩) (φ z))
    (hr₀_nb : ∀ q : {x : V | x ∉ L₁ ∪ L₂}, q ≠ ⟨v₁, hv₁⟩ → treeParent hT₁₂ r₀ q = r₀ →
      G.Adj (φ ⟨v₁, hv₁⟩) (φ q))
    (hz_child : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, treeParent hT₁₂ r₀ y = z →
      G.Adj (φ r₀) (φ y)) :
    φ z ∈ S := by
  have hr₀_nb' : ∀ q : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj r₀ q → q ≠ ⟨v₁, hv₁⟩ →
      G.Adj (φ ⟨v₁, hv₁⟩) (φ q) := by
    intro q hadj hq_ne
    rcases (adj_iff_treeParent hT₁₂ r₀ r₀ q).mp hadj with ⟨_, hpq⟩ | ⟨hne, _⟩
    · exact hr₀_nb q hq_ne hpq
    · exact False.elim (hne rfl)
  have hz_nb : ∀ u : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj z u →
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj r₀ u ∨ G.Adj (φ r₀) (φ u) := by
    intro u hadj
    rcases (adj_iff_treeParent hT₁₂ r₀ z u).mp hadj with ⟨_, hpu⟩ | ⟨_, hpz⟩
    · exact Or.inr (hz_child u hpu)
    · left
      rw [← hpz]
      have hadj_pr := (treeParent_adj_and_length hT₁₂ hpr).1
      rw [hpz_depth] at hadj_pr
      exact hadj_pr
  let φ' := copyCompThreeCycleDepthTwo φ hv₁_adj hz_v₁ hz_r₀ hadj_z hr₀_nb' hz_nb
  let σ := (Equiv.swap (⟨v₁, hv₁⟩ : {x : V | x ∉ L₁ ∪ L₂}) z).trans (Equiv.swap ⟨v₁, hv₁⟩ r₀)
  have himg : Finset.univ.image φ' = Finset.univ.image φ :=
    image_univ_comp_equiv φ σ
  have hne1 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ ⟨v₁, hv₁⟩ :=
    fun h => hv₂_v₁ (congrArg Subtype.val h)
  have hne2 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ r₀ :=
    fun h => hv₂_r₀ (congrArg Subtype.val h)
  have hne3 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ z :=
    fun h => hv₂_z (congrArg Subtype.val h)
  have hv₂_eq : φ' ⟨v₂, hv₂⟩ = φ ⟨v₂, hv₂⟩ := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ r₀ (Equiv.swap ⟨v₁, hv₁⟩ z ⟨v₂, hv₂⟩)) = φ ⟨v₂, hv₂⟩
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne3, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h_apply : φ' ⟨v₁, hv₁⟩ = φ z := by
    change φ (Equiv.swap ⟨v₁, hv₁⟩ r₀ (Equiv.swap ⟨v₁, hv₁⟩ z ⟨v₁, hv₁⟩)) = φ z
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hz_v₁ hz_r₀]
  rw [← h_apply]
  apply hS φ'
  rw [himg, hv₂_eq]
  exact hcard

/-- Specialization of `mem_shadow_of_threeCycle_depth_two` to a depth-`2` leaf `z` of `T₁₂`
(`∀ y, treeParent hT₁₂ r₀ y ≠ z`): if `G.Adj (φ v₁') (φ z)` and all depth-`1` children `q ≠ v₁'`
of `r₀` lie in `N_G(φ v₁')`, then `φ z ∈ S` immediately. -/
theorem mem_shadow_of_depth_two_leaf_of_root_children {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {r₀ z : {x : V | x ∉ L₁ ∪ L₂}} (hv₂_v₁ : v₂ ≠ v₁) (hv₂_r₀ : v₂ ≠ r₀.val) (hv₂_z : v₂ ≠ z.val)
    (hz_v₁ : z ≠ ⟨v₁, hv₁⟩) (hz_r₀ : z ≠ r₀)
    (hpr : treeParent hT₁₂ r₀ z ≠ r₀)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hpz_depth : treeParent hT₁₂ r₀ (treeParent hT₁₂ r₀ z) = r₀)
    (hz_leaf : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, treeParent hT₁₂ r₀ y ≠ z)
    (hadj_z : G.Adj (φ ⟨v₁, hv₁⟩) (φ z))
    (hr₀_nb : ∀ q : {x : V | x ∉ L₁ ∪ L₂}, q ≠ ⟨v₁, hv₁⟩ → treeParent hT₁₂ r₀ q = r₀ →
      G.Adj (φ ⟨v₁, hv₁⟩) (φ q)) :
    φ z ∈ S :=
  mem_shadow_of_threeCycle_depth_two hT₁₂ hS φ hcard hv₂_v₁ hv₂_r₀ hv₂_z hz_v₁ hz_r₀ hpr
    hv₁_adj hpz_depth hadj_z hr₀_nb (fun y hpy => False.elim (hz_leaf y hpy))

/-- **Depth-Two Leaf Collapse Theorem (`★★★_DEPTH-TWO-LEAF-COLLAPSE`):**
In `T₁₂ = T.induce {x : V | x ∉ L₁ ∪ L₂}` rooted at `r₀' = ⟨r₀, hr₀⟩`, if every vertex `x ∉ {v₁'} ∪ E'`
is either at depth `≤ 1` (`x = r₀' ∨ treeParent x = r₀'`) or is a depth-`2` leaf (`treeParent (treeParent x) = r₀'`
and `∀ y, treeParent y ≠ x`) for which all depth-`1` children `q ≠ v₁'` of `r₀'` lie in `N_G(φ v₁')`
(or `T.IsContained G`), and `E'.card + L₁.card ≤ L₂.card + 1`, then `T.IsContained G`. -/
theorem isContained_of_depth_two_leaves_parent_map {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1)
    {v₁ r₀ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hr₀ : r₀ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hv_ne : v₁ ≠ v₂) (hv₂_r₀ : v₂ ≠ r₀)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hv₁_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₁ w ↔ w = r₀))
    (E' : Finset {x : V | x ∉ L₁ ∪ L₂})
    (hE_card : E'.card + L₁.card ≤ L₂.card + 1)
    (hE_cover : ∀ x : {x : V | x ∉ L₁ ∪ L₂}, x ≠ ⟨v₁, hv₁⟩ → x ∉ E' →
      x.val ≠ v₂ ∧
      ((x = ⟨r₀, hr₀⟩ ∨ treeParent hT₁₂ ⟨r₀, hr₀⟩ x = ⟨r₀, hr₀⟩) ∨
        (treeParent hT₁₂ ⟨r₀, hr₀⟩ (treeParent hT₁₂ ⟨r₀, hr₀⟩ x) = ⟨r₀, hr₀⟩ ∧
          ∀ y : {x : V | x ∉ L₁ ∪ L₂}, treeParent hT₁₂ ⟨r₀, hr₀⟩ y ≠ x)))
    (h_root_children : ∀ (S : Finset (Fin n)) (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G),
      (∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
        L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
        φ' ⟨v₁, hv₁⟩ ∈ S) →
      L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card →
      ∀ z : {x : V | x ∉ L₁ ∪ L₂}, z ≠ ⟨v₁, hv₁⟩ → z ∉ E' →
        z ≠ ⟨r₀, hr₀⟩ → treeParent hT₁₂ ⟨r₀, hr₀⟩ z ≠ ⟨r₀, hr₀⟩ →
        treeParent hT₁₂ ⟨r₀, hr₀⟩ (treeParent hT₁₂ ⟨r₀, hr₀⟩ z) = ⟨r₀, hr₀⟩ →
        (∀ y : {x : V | x ∉ L₁ ∪ L₂}, treeParent hT₁₂ ⟨r₀, hr₀⟩ y ≠ z) →
        G.Adj (φ ⟨v₁, hv₁⟩) (φ z) →
        (∀ q : {x : V | x ∉ L₁ ∪ L₂}, q ≠ ⟨v₁, hv₁⟩ →
          treeParent hT₁₂ ⟨r₀, hr₀⟩ q = ⟨r₀, hr₀⟩ → G.Adj (φ ⟨v₁, hv₁⟩) (φ q)) ∨
        φ z ∈ S ∨ T.IsContained G)
    (hmove : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G) :
    T.IsContained G := by
  have hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = ⟨r₀, hr₀⟩ := by
    intro w
    exact (hv₁_core w.1 w.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  apply isContained_of_parent_map_moveLeaves hG hcardV L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂
    E' hE_card (treeParent hT₁₂ ⟨r₀, hr₀⟩) _ hmove
  intro S φ hS_mem hcard_v₂ x hx_ne hx_E hadj_x hall
  obtain ⟨hx_v₂, hx_cases⟩ := hE_cover x hx_ne hx_E
  by_cases hx_d1 : x = ⟨r₀, hr₀⟩ ∨ treeParent hT₁₂ ⟨r₀, hr₀⟩ x = ⟨r₀, hr₀⟩
  · exact Or.inl (mem_shadow_of_treeParent_root_or_child hT₁₂ hS_mem φ hcard_v₂
      hv_ne.symm hx_v₂.symm hv₁_adj hx_d1 hall)
  · rcases hx_cases with hx_d1' | ⟨hpz_depth, hx_leaf⟩
    · exact False.elim (hx_d1 hx_d1')
    · simp only [not_or] at hx_d1
      rcases h_root_children S φ hS_mem hcard_v₂ x hx_ne hx_E hx_d1.1 hx_d1.2 hpz_depth hx_leaf hadj_x
        with hr₀_nb | h_or
      · exact Or.inl (mem_shadow_of_depth_two_leaf_of_root_children hT₁₂ hS_mem φ hcard_v₂
          hv_ne.symm hv₂_r₀ hx_v₂.symm hx_ne hx_d1.1 hx_d1.2 hv₁_adj hpz_depth hx_leaf hadj_x hr₀_nb)
      · exact h_or

/-- **`treeParent` Form of Bare-Limb Path Reversal (`★★★_TREEPARENT-BARE-LIMB-REV`):**
If `p : Fin (d + 1) ↪ {x : V | x ∉ L₁ ∪ L₂}` is a bare path in `T₁₂` starting at `p 0 = ⟨v₁, hv₁⟩`
and ending at `x = p (Fin.last d)` (where `x` may have arbitrary degree and arbitrary subtrees of
children in `T₁₂`!), with `treeParent hT₁₂ r₀ x ∈ Finset.univ.image p` and `⟨v₂, hv₂⟩ ∉ Finset.univ.image p`,
then `hall` (`∀ y ≠ ⟨v₁, hv₁⟩, treeParent hT₁₂ r₀ y = x → G.Adj (φ ⟨v₁, hv₁⟩) (φ y)`) alone implies
`φ x ∈ S`! -/
theorem mem_shadow_of_treeParent_reverseBareLimb {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    (r₀ : {x : V | x ∉ L₁ ∪ L₂})
    {d : ℕ} (p : Fin (d + 1) ↪ {x : V | x ∉ L₁ ∪ L₂})
    (hp₀ : p 0 = ⟨v₁, hv₁⟩)
    (hv₂_notMem : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ∉ Finset.univ.image p)
    (h_int : ∀ (i : Fin (d + 1)), i ≠ Fin.last d → ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i) w → w ∈ Finset.univ.image p)
    (h_rev : ∀ i j : Fin (d + 1),
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i) (p j) →
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj (p i.rev) (p j.rev))
    (hpar_mem : treeParent hT₁₂ r₀ (p (Fin.last d)) ∈ Finset.univ.image p)
    (hall : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ≠ ⟨v₁, hv₁⟩ →
      treeParent hT₁₂ r₀ y = p (Fin.last d) → G.Adj (φ ⟨v₁, hv₁⟩) (φ y)) :
    φ (p (Fin.last d)) ∈ S := by
  apply mem_shadow_of_reverseBareLimb hS φ hcard p hp₀ hv₂_notMem h_int h_rev
  intro y hy_notMem hadj
  have hy_ne : y ≠ ⟨v₁, hv₁⟩ := fun h =>
    hy_notMem (h ▸ hp₀ ▸ Finset.mem_image_of_mem p (Finset.mem_univ 0))
  rcases (adj_iff_treeParent hT₁₂ r₀ (p (Fin.last d)) y).mp hadj with ⟨_, hpy⟩ | ⟨_, hpx⟩
  · rw [hp₀]
    exact hall y hy_ne hpy
  · exact False.elim (hy_notMem (hpx ▸ hpar_mem))

/-- **Depth-Two Double-Transposition (`★★★_DOUBLE-SWAP-DEPTH-TWO`):**
Let `v₁' - r₀' - q - x` be a 4-vertex path in `T'` where `v₁'` has unique neighbor `r₀'`.
The double transposition `σ = (Equiv.swap v₁' x).trans (Equiv.swap r₀' q)` reverses `v₁' - r₀' - q - x`
to `x - q - r₀' - v₁'` (preserving all three path edges and bipartition parity!) and gives a valid copy
of `T'` in `G` mapping `v₁'` to `ψ x` whenever:
- every neighbor `u ≠ q` of `x` satisfies `G.Adj (ψ v₁') (ψ u)`,
- every neighbor `w ≠ v₁', q` of `r₀'` satisfies `G.Adj (ψ q) (ψ w)`, and
- every neighbor `z ≠ r₀', x` of `q` satisfies `G.Adj (ψ r₀') (ψ z)`. -/
def copyCompDoubleSwapDepthTwo {V' W : Type*} [DecidableEq V'] {T' : SimpleGraph V'} {G : SimpleGraph W}
    (ψ : Copy T' G) {v₁' r₀' q x : V'}
    (hv₁ : ∀ w : V', T'.Adj v₁' w ↔ w = r₀')
    (hrq : T'.Adj r₀' q) (hqx : T'.Adj q x) (hrx_not : ¬ T'.Adj r₀' x)
    (hx_v₁ : x ≠ v₁') (hx_r₀ : x ≠ r₀') (hq_v₁ : q ≠ v₁')
    (hx_nb : ∀ u : V', T'.Adj x u → u ≠ q → G.Adj (ψ v₁') (ψ u))
    (hr₀_nb : ∀ w : V', T'.Adj r₀' w → w ≠ v₁' → w ≠ q → G.Adj (ψ q) (ψ w))
    (hq_nb : ∀ z : V', T'.Adj q z → z ≠ r₀' → z ≠ x → G.Adj (ψ r₀') (ψ z)) :
    Copy T' G :=
  let σ : V' ≃ V' := (Equiv.swap v₁' x).trans (Equiv.swap r₀' q)
  copyCompEquivOfAdj ψ σ (by
    have hr₀_v₁ : r₀' ≠ v₁' := T'.ne_of_adj ((hv₁ r₀').mpr rfl).symm
    have hq_r₀ : q ≠ r₀' := T'.ne_of_adj hrq.symm
    have hx_q : x ≠ q := T'.ne_of_adj hqx.symm
    have hσ_v₁ : σ v₁' = x := by
      change Equiv.swap r₀' q (Equiv.swap v₁' x v₁') = x
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx_r₀ hx_q]
    have hσ_x : σ x = v₁' := by
      change Equiv.swap r₀' q (Equiv.swap v₁' x x) = v₁'
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hr₀_v₁.symm hq_v₁.symm]
    have hσ_r₀ : σ r₀' = q := by
      change Equiv.swap r₀' q (Equiv.swap v₁' x r₀') = q
      rw [Equiv.swap_apply_of_ne_of_ne hr₀_v₁ hx_r₀.symm, Equiv.swap_apply_left]
    have hσ_q : σ q = r₀' := by
      change Equiv.swap r₀' q (Equiv.swap v₁' x q) = r₀'
      rw [Equiv.swap_apply_of_ne_of_ne hq_v₁ hx_q.symm, Equiv.swap_apply_right]
    have hσ_other : ∀ u : V', u ≠ v₁' → u ≠ r₀' → u ≠ q → u ≠ x → σ u = u := by
      intro u hu1 hur huq hux
      change Equiv.swap r₀' q (Equiv.swap v₁' x u) = u
      rw [Equiv.swap_apply_of_ne_of_ne hu1 hux, Equiv.swap_apply_of_ne_of_ne hur huq]
    have hmain : ∀ a b : V', T'.Adj a b → (a = v₁' ∨ a = r₀' ∨ a = q ∨ a = x) →
        G.Adj (ψ (σ a)) (ψ (σ b)) := by
      intro a b hab ha
      have hab_ne : a ≠ b := T'.ne_of_adj hab
      rcases ha with rfl | rfl | rfl | rfl
      · have hb : b = r₀' := (hv₁ b).mp hab
        subst hb
        rw [hσ_v₁, hσ_r₀]
        exact ψ.toHom.map_adj hqx.symm
      · by_cases hb1 : b = v₁'
        · subst hb1
          rw [hσ_r₀, hσ_v₁]
          exact ψ.toHom.map_adj hqx
        · by_cases hbq : b = q
          · subst hbq
            rw [hσ_r₀, hσ_q]
            exact ψ.toHom.map_adj hrq.symm
          · have hbx : b ≠ x := fun h => hrx_not (h ▸ hab)
            rw [hσ_r₀, hσ_other b hb1 hab_ne.symm hbq hbx]
            exact hr₀_nb b hab hb1 hbq
      · have hb1 : b ≠ v₁' := fun h => hq_r₀ ((hv₁ a).mp (h ▸ hab.symm))
        by_cases hbr : b = r₀'
        · subst hbr
          rw [hσ_q, hσ_r₀]
          exact ψ.toHom.map_adj hrq
        · by_cases hbx : b = x
          · subst hbx
            rw [hσ_q, hσ_x]
            exact ψ.toHom.map_adj ((hv₁ r₀').mpr rfl).symm
          · rw [hσ_q, hσ_other b hb1 hbr hab_ne.symm hbx]
            exact hq_nb b hab hbr hbx
      · have hb1 : b ≠ v₁' := fun h => hx_r₀ ((hv₁ a).mp (h ▸ hab.symm))
        have hbr : b ≠ r₀' := fun h => hrx_not (h ▸ hab.symm)
        by_cases hbq : b = q
        · subst hbq
          rw [hσ_x, hσ_q]
          exact ψ.toHom.map_adj ((hv₁ r₀').mpr rfl)
        · rw [hσ_x, hσ_other b hb1 hbr hbq hab_ne.symm]
          exact hx_nb b hab hbq
    intro a b hab
    by_cases ha : a = v₁' ∨ a = r₀' ∨ a = q ∨ a = x
    · exact hmain a b hab ha
    · by_cases hb : b = v₁' ∨ b = r₀' ∨ b = q ∨ b = x
      · exact (hmain b a hab.symm hb).symm
      · simp only [not_or] at ha hb
        rw [hσ_other a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2, hσ_other b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2]
        exact ψ.toHom.map_adj hab)

/-- Shadow membership from `copyCompDoubleSwapDepthTwo`: for any depth-`2` vertex `x` in `T₁₂`
with parent `q = treeParent hT₁₂ r₀ x` (`treeParent hT₁₂ r₀ q = r₀`), if `hall` holds at `x`
(`∀ y ≠ v₁', treeParent y = x → G.Adj (φ v₁') (φ y)`), every child `w ≠ v₁', q` of `r₀` satisfies
`G.Adj (φ q) (φ w)`, and every child `z ≠ x` of `q` satisfies `G.Adj (φ r₀) (φ z)`, then `φ x ∈ S`! -/
theorem mem_shadow_of_doubleSwap_depth_two {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {r₀ x : {x : V | x ∉ L₁ ∪ L₂}}
    (hv₂_v₁ : v₂ ≠ v₁) (hv₂_r₀ : v₂ ≠ r₀.val)
    (hv₂_q : v₂ ≠ (treeParent hT₁₂ r₀ x).val) (hv₂_x : v₂ ≠ x.val)
    (hx_v₁ : x ≠ ⟨v₁, hv₁⟩) (hx_r₀ : x ≠ r₀)
    (hqr : treeParent hT₁₂ r₀ x ≠ r₀)
    (hq_v₁ : treeParent hT₁₂ r₀ x ≠ ⟨v₁, hv₁⟩)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hq_depth : treeParent hT₁₂ r₀ (treeParent hT₁₂ r₀ x) = r₀)
    (hall : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ≠ ⟨v₁, hv₁⟩ →
      treeParent hT₁₂ r₀ y = x → G.Adj (φ ⟨v₁, hv₁⟩) (φ y))
    (hr₀_nb : ∀ w : {x : V | x ∉ L₁ ∪ L₂}, w ≠ ⟨v₁, hv₁⟩ → w ≠ treeParent hT₁₂ r₀ x →
      treeParent hT₁₂ r₀ w = r₀ → G.Adj (φ (treeParent hT₁₂ r₀ x)) (φ w))
    (hq_nb : ∀ z : {x : V | x ∉ L₁ ∪ L₂}, z ≠ x →
      treeParent hT₁₂ r₀ z = treeParent hT₁₂ r₀ x → G.Adj (φ r₀) (φ z)) :
    φ x ∈ S := by
  set q := treeParent hT₁₂ r₀ x
  have hqx : (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj q x := (treeParent_adj_and_length hT₁₂ hx_r₀).1
  have hrq : (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj r₀ q := by
    have h := (treeParent_adj_and_length hT₁₂ hqr).1
    rwa [hq_depth] at h
  have hrx_not : ¬ (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj r₀ x := by
    intro hadj
    rcases (adj_iff_treeParent hT₁₂ r₀ r₀ x).mp hadj with ⟨_, hpx⟩ | ⟨hne, _⟩
    · exact hqr hpx
    · exact hne rfl
  have hx_nb' : ∀ u : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj x u → u ≠ q → G.Adj (φ ⟨v₁, hv₁⟩) (φ u) := by
    intro u hadj huq
    have hu1 : u ≠ ⟨v₁, hv₁⟩ := fun h => hx_r₀ ((hv₁_adj x).mp (h ▸ hadj.symm))
    rcases (adj_iff_treeParent hT₁₂ r₀ x u).mp hadj with ⟨_, hpu⟩ | ⟨_, hpx⟩
    · exact hall u hu1 hpu
    · exact False.elim (huq hpx.symm)
  have hr₀_nb' : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj r₀ w → w ≠ ⟨v₁, hv₁⟩ → w ≠ q → G.Adj (φ q) (φ w) := by
    intro w hadj hw1 hwq
    rcases (adj_iff_treeParent hT₁₂ r₀ r₀ w).mp hadj with ⟨_, hpw⟩ | ⟨hne, _⟩
    · exact hr₀_nb w hw1 hwq hpw
    · exact False.elim (hne rfl)
  have hq_nb' : ∀ z : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj q z → z ≠ r₀ → z ≠ x → G.Adj (φ r₀) (φ z) := by
    intro z hadj hzr hzx
    rcases (adj_iff_treeParent hT₁₂ r₀ q z).mp hadj with ⟨_, hpz⟩ | ⟨_, hpq⟩
    · exact hq_nb z hzx hpz
    · exact False.elim (hzr (hpq.symm.trans hq_depth))
  let φ' := copyCompDoubleSwapDepthTwo φ hv₁_adj hrq hqx hrx_not hx_v₁ hx_r₀ hq_v₁ hx_nb' hr₀_nb' hq_nb'
  let σ := (Equiv.swap (⟨v₁, hv₁⟩ : {x : V | x ∉ L₁ ∪ L₂}) x).trans (Equiv.swap r₀ q)
  have himg : Finset.univ.image φ' = Finset.univ.image φ := image_univ_comp_equiv φ σ
  have hne1 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ ⟨v₁, hv₁⟩ := fun h => hv₂_v₁ (congrArg Subtype.val h)
  have hne2 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ r₀ := fun h => hv₂_r₀ (congrArg Subtype.val h)
  have hne3 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ q := fun h => hv₂_q (congrArg Subtype.val h)
  have hne4 : (⟨v₂, hv₂⟩ : {x : V | x ∉ L₁ ∪ L₂}) ≠ x := fun h => hv₂_x (congrArg Subtype.val h)
  have hv₂_eq : φ' ⟨v₂, hv₂⟩ = φ ⟨v₂, hv₂⟩ := by
    change φ (Equiv.swap r₀ q (Equiv.swap ⟨v₁, hv₁⟩ x ⟨v₂, hv₂⟩)) = φ ⟨v₂, hv₂⟩
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne4, Equiv.swap_apply_of_ne_of_ne hne2 hne3]
  have hx_q : x ≠ q := (T.induce {x : V | x ∉ L₁ ∪ L₂}).ne_of_adj hqx.symm
  have h_apply : φ' ⟨v₁, hv₁⟩ = φ x := by
    change φ (Equiv.swap r₀ q (Equiv.swap ⟨v₁, hv₁⟩ x ⟨v₁, hv₁⟩)) = φ x
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx_r₀ hx_q]
  rw [← h_apply]
  apply hS φ'
  rw [himg, hv₂_eq]
  exact hcard

/-- Specialization of `mem_shadow_of_doubleSwap_depth_two` when `r₀` has no children in `T₁₂`
other than `v₁'` and `q = treeParent x`, and `q` has no children in `T₁₂` other than `x`:
then `hall` at `x` ALONE implies `φ x ∈ S` (even when `x` is a branching vertex of arbitrary degree)! -/
theorem mem_shadow_of_depth_two_bare_connector {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    {T : SimpleGraph V} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {v₁ v₂ : V} {L₁ L₂ : Finset V} {hv₁ : v₁ ∉ L₁ ∪ L₂} {hv₂ : v₂ ∉ L₁ ∪ L₂}
    {S : Finset (Fin n)}
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hS : ∀ φ' : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G,
      L₁.card + L₂.card ≤ (G.neighborFinset (φ' ⟨v₂, hv₂⟩) \ Finset.univ.image φ').card →
      φ' ⟨v₁, hv₁⟩ ∈ S)
    (φ : Copy (T.induce {x : V | x ∉ L₁ ∪ L₂}) G)
    (hcard : L₁.card + L₂.card ≤ (G.neighborFinset (φ ⟨v₂, hv₂⟩) \ Finset.univ.image φ).card)
    {r₀ x : {x : V | x ∉ L₁ ∪ L₂}}
    (hv₂_v₁ : v₂ ≠ v₁) (hv₂_r₀ : v₂ ≠ r₀.val)
    (hv₂_q : v₂ ≠ (treeParent hT₁₂ r₀ x).val) (hv₂_x : v₂ ≠ x.val)
    (hx_v₁ : x ≠ ⟨v₁, hv₁⟩) (hx_r₀ : x ≠ r₀)
    (hqr : treeParent hT₁₂ r₀ x ≠ r₀)
    (hq_v₁ : treeParent hT₁₂ r₀ x ≠ ⟨v₁, hv₁⟩)
    (hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = r₀)
    (hq_depth : treeParent hT₁₂ r₀ (treeParent hT₁₂ r₀ x) = r₀)
    (hr₀_only : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      treeParent hT₁₂ r₀ w = r₀ → w = ⟨v₁, hv₁⟩ ∨ w = treeParent hT₁₂ r₀ x)
    (hq_only : ∀ z : {x : V | x ∉ L₁ ∪ L₂},
      treeParent hT₁₂ r₀ z = treeParent hT₁₂ r₀ x → z = x)
    (hall : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, y ≠ ⟨v₁, hv₁⟩ →
      treeParent hT₁₂ r₀ y = x → G.Adj (φ ⟨v₁, hv₁⟩) (φ y)) :
    φ x ∈ S :=
  mem_shadow_of_doubleSwap_depth_two hT₁₂ hS φ hcard hv₂_v₁ hv₂_r₀ hv₂_q hv₂_x hx_v₁ hx_r₀
    hqr hq_v₁ hv₁_adj hq_depth hall
    (fun w hw1 hwq hpw => False.elim ((hr₀_only w hpw).elim hw1 hwq))
    (fun z hzx hpz => False.elim (hzx (hq_only z hpz)))

/-- **Root-Child Fallback Shift Bound (`★★★_ROOT-CHILD-FALLBACK-SHIFT`):**
When `r₀' ∈ E'`, no vertex `x ∈ A' \ E'` has `parent (c x) = r₀'` in the standard child-shift branch.
Hence a distinguished vertex `z₀` (such as a depth-`2` leaf) whose children all lie in `N_G(φ v₁')` can fall
back to ANY non-neighbor child `q ≠ v₁'` of `r₀'` (`parent q = r₀'`), supplying BOTH `hall` at `z₀` AND
`∀ q ≠ v₁', parent q = r₀' → G.Adj (φ v₁') (φ q)` (`hr₀_nb`) unconditionally! -/
theorem card_sdiff_le_of_root_child_fallback {V' : Type*} [Fintype V'] [DecidableEq V'] {n : ℕ}
    {T' : SimpleGraph V'} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (φ : Copy T' G) (v₁' r₀' z₀ : V') (S : Finset (Fin n)) (E' : Finset V')
    (parent : V' → V')
    (hr₀_E : r₀' ∈ E')
    (h_conj₁ : ∀ x : V', x ≠ v₁' → x ∉ E' → x ≠ z₀ → G.Adj (φ v₁') (φ x) →
      (∀ y : V', y ≠ v₁' → parent y = x → G.Adj (φ v₁') (φ y)) → φ x ∈ S)
    (h_conj₂ : z₀ ≠ v₁' → z₀ ∉ E' → G.Adj (φ v₁') (φ z₀) →
      (∀ y : V', y ≠ v₁' → parent y = z₀ → G.Adj (φ v₁') (φ y)) →
      (∀ q : V', q ≠ v₁' → parent q = r₀' → G.Adj (φ v₁') (φ q)) → φ z₀ ∈ S) :
    ((G.neighborFinset (φ v₁') ∩ (Finset.univ.image φ).erase (φ v₁')) \ S).card ≤
      ((Finset.univ.image φ).erase (φ v₁') \ G.neighborFinset (φ v₁')).card + E'.card := by
  classical
  let P (x y : V') : Prop := y ≠ v₁' ∧ parent y = x ∧ ¬ G.Adj (φ v₁') (φ y)
  let c (x : V') : V' :=
    if h : ∃ y : V', P x y then Classical.choose h
    else if h₀ : ∃ q : V', P r₀' q then Classical.choose h₀
    else x
  have h_not_P : ∀ x ∈ ((Finset.univ.erase v₁').filter (fun x => G.Adj (φ v₁') (φ x) ∧ φ x ∉ S)) \ E',
      ¬ (∃ y : V', P x y) → x = z₀ ∧ ∃ q : V', P r₀' q := by
    intro x hx hno
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase] at hx
    have hall : ∀ y : V', y ≠ v₁' → parent y = x → G.Adj (φ v₁') (φ y) := by
      intro y hy_ne hpy
      by_contra hnotAdj
      exact hno ⟨y, hy_ne, hpy, hnotAdj⟩
    have hxz₀ : x = z₀ := by
      by_contra hne
      exact hx.1.2.2 (h_conj₁ x hx.1.1.1 hx.2 hne hx.1.2.1 hall)
    subst hxz₀
    refine ⟨rfl, ?_⟩
    by_contra hno₀
    have hr₀_nb : ∀ q : V', q ≠ v₁' → parent q = r₀' → G.Adj (φ v₁') (φ q) := by
      intro q hq_ne hpq
      by_contra hnotAdj
      exact hno₀ ⟨q, hq_ne, hpq, hnotAdj⟩
    exact hx.1.2.2 (h_conj₂ hx.1.1.1 hx.2 hx.1.2.1 hall hr₀_nb)
  apply card_sdiff_le_of_tree_shift φ v₁' S E' c
  · intro x₁ hx₁ x₂ hx₂ h_eq
    rw [Finset.mem_coe] at hx₁ hx₂
    have hx₁_ne_r₀ : x₁ ≠ r₀' := fun h => (Finset.mem_sdiff.mp hx₁).2 (h ▸ hr₀_E)
    have hx₂_ne_r₀ : x₂ ≠ r₀' := fun h => (Finset.mem_sdiff.mp hx₂).2 (h ▸ hr₀_E)
    by_cases h₁ : ∃ y : V', P x₁ y <;> by_cases h₂ : ∃ y : V', P x₂ y
    · have hc₁ : c x₁ = Classical.choose h₁ := dif_pos h₁
      have hc₂ : c x₂ = Classical.choose h₂ := dif_pos h₂
      have hp₁ : parent (c x₁) = x₁ := hc₁ ▸ (Classical.choose_spec h₁).2.1
      have hp₂ : parent (c x₂) = x₂ := hc₂ ▸ (Classical.choose_spec h₂).2.1
      exact hp₁.symm.trans ((congrArg parent h_eq).trans hp₂)
    · obtain ⟨_, h₀⟩ := h_not_P x₂ hx₂ h₂
      have hc₁ : c x₁ = Classical.choose h₁ := dif_pos h₁
      have hc₂ : c x₂ = Classical.choose h₀ := by simp [c, h₂, h₀]
      have hp₁ : parent (c x₁) = x₁ := hc₁ ▸ (Classical.choose_spec h₁).2.1
      have hp₂ : parent (c x₂) = r₀' := hc₂ ▸ (Classical.choose_spec h₀).2.1
      exact False.elim (hx₁_ne_r₀ (hp₁.symm.trans ((congrArg parent h_eq).trans hp₂)))
    · obtain ⟨_, h₀⟩ := h_not_P x₁ hx₁ h₁
      have hc₁ : c x₁ = Classical.choose h₀ := by simp [c, h₁, h₀]
      have hc₂ : c x₂ = Classical.choose h₂ := dif_pos h₂
      have hp₁ : parent (c x₁) = r₀' := hc₁ ▸ (Classical.choose_spec h₀).2.1
      have hp₂ : parent (c x₂) = x₂ := hc₂ ▸ (Classical.choose_spec h₂).2.1
      exact False.elim (hx₂_ne_r₀ (hp₂.symm.trans ((congrArg parent h_eq.symm).trans hp₁)))
    · exact (h_not_P x₁ hx₁ h₁).1.trans (h_not_P x₂ hx₂ h₂).1.symm
  · intro x hx
    by_cases h : ∃ y : V', P x y
    · have hc : c x = Classical.choose h := dif_pos h
      exact hc ▸ (Classical.choose_spec h).1
    · obtain ⟨_, h₀⟩ := h_not_P x hx h
      have hc : c x = Classical.choose h₀ := by simp [c, h, h₀]
      exact hc ▸ (Classical.choose_spec h₀).1
  · intro x hx hadj
    by_cases h : ∃ y : V', P x y
    · have hc : c x = Classical.choose h := dif_pos h
      exact False.elim ((Classical.choose_spec h).2.2 (hc ▸ hadj))
    · obtain ⟨_, h₀⟩ := h_not_P x hx h
      have hc : c x = Classical.choose h₀ := by simp [c, h, h₀]
      exact False.elim ((Classical.choose_spec h₀).2.2 (hc ▸ hadj))

/-- **Unconditional Depth-Two Leaf Collapse Theorem (`★★★_UNCONDITIONAL-DEPTH-TWO-LEAF`):**
When `⟨r₀, hr₀⟩ ∈ E'` and `E'.card + L₁.card ≤ L₂.card + 1`, a depth-`2` leaf `z₀` of `T₁₂` is
eliminated UNCONDITIONALLY (by combining `card_sdiff_le_of_root_child_fallback` with
`mem_shadow_of_depth_two_leaf_of_root_children`), while all depth-`1` vertices outside `E'` are
eliminated by `mem_shadow_of_treeParent_root_or_child`! -/
theorem isContained_of_depth_two_leaf_unconditional {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1)
    {v₁ r₀ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hr₀ : r₀ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hv_ne : v₁ ≠ v₂) (hv₂_r₀ : v₂ ≠ r₀)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hv₁_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₁ w ↔ w = r₀))
    (z₀ : {x : V | x ∉ L₁ ∪ L₂})
    (hz₀_r₀ : z₀ ≠ ⟨r₀, hr₀⟩)
    (hz₀_p : treeParent hT₁₂ ⟨r₀, hr₀⟩ z₀ ≠ ⟨r₀, hr₀⟩)
    (hz₀_depth : treeParent hT₁₂ ⟨r₀, hr₀⟩ (treeParent hT₁₂ ⟨r₀, hr₀⟩ z₀) = ⟨r₀, hr₀⟩)
    (hz₀_leaf : ∀ y : {x : V | x ∉ L₁ ∪ L₂}, treeParent hT₁₂ ⟨r₀, hr₀⟩ y ≠ z₀)
    (E' : Finset {x : V | x ∉ L₁ ∪ L₂})
    (hr₀_E : ⟨r₀, hr₀⟩ ∈ E')
    (hE_card : E'.card + L₁.card ≤ L₂.card + 1)
    (hE_cover : ∀ x : {x : V | x ∉ L₁ ∪ L₂}, x ≠ ⟨v₁, hv₁⟩ → x ∉ E' →
      x.val ≠ v₂ ∧ (treeParent hT₁₂ ⟨r₀, hr₀⟩ x = ⟨r₀, hr₀⟩ ∨ x = z₀))
    (hmove : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G) :
    T.IsContained G := by
  classical
  by_contra hnot
  rcases two_star_moveLeaves_witness hG hcardV hnot L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂ hmove
    with ⟨S, φ, hS_mem, _, hcard_v₂, _, hineq⟩
  have hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = ⟨r₀, hr₀⟩ := by
    intro w
    exact (hv₁_core w.1 w.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hbound := card_sdiff_le_of_root_child_fallback φ ⟨v₁, hv₁⟩ ⟨r₀, hr₀⟩ z₀ S E'
    (treeParent hT₁₂ ⟨r₀, hr₀⟩) hr₀_E
    (fun x hx_ne hx_E hx_z₀ _ hall => by
      obtain ⟨hx_v₂, hx_or⟩ := hE_cover x hx_ne hx_E
      rcases hx_or with hx_d1 | rfl
      · exact mem_shadow_of_treeParent_root_or_child hT₁₂ hS_mem φ hcard_v₂
          hv_ne.symm hx_v₂.symm hv₁_adj (Or.inr hx_d1) hall
      · exact False.elim (hx_z₀ rfl))
    (fun hz₀_ne hz₀_E hadj_z₀ _ hr₀_nb => by
      obtain ⟨hz₀_v₂, _⟩ := hE_cover z₀ hz₀_ne hz₀_E
      exact mem_shadow_of_depth_two_leaf_of_root_children hT₁₂ hS_mem φ hcard_v₂
        hv_ne.symm hv₂_r₀ hz₀_v₂.symm hz₀_ne hz₀_r₀ hz₀_p hv₁_adj hz₀_depth hz₀_leaf hadj_z₀ hr₀_nb)
  omega

/-- **Bare-Connector Depth-Two Collapse Theorem (`★★★_BARE-CONNECTOR-DEPTH-TWO-COLLAPSE`):**
In `T₁₂` rooted at `⟨r₀, hr₀⟩`, if every vertex `x ∉ {⟨v₁, hv₁⟩} ∪ E'` either lies at depth `≤ 1`
or lies at depth `2` via a degree-`2` connector `r₀ - q - x` (`r₀` has no children other than `v₁, q`
and `q = treeParent x` has no children other than `x`, while `x` itself may branch arbitrarily!),
and `E'.card + L₁.card ≤ L₂.card + 1`, then `T.IsContained G`! -/
theorem isContained_of_bare_connector_depth_two_parent_map {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : IsMinimalCounterexample n k G)
    {T : SimpleGraph V} (hcardV : Fintype.card V = k + 1)
    {v₁ r₀ v₂ : V} (L₁ L₂ : Finset V) (hdisj : Disjoint L₁ L₂)
    (hv₁ : v₁ ∉ L₁ ∪ L₂) (hr₀ : r₀ ∉ L₁ ∪ L₂) (hv₂ : v₂ ∉ L₁ ∪ L₂)
    (hv_ne : v₁ ≠ v₂) (hv₂_r₀ : v₂ ≠ r₀)
    (hL₁ : ∀ l ∈ L₁, ∀ w : V, T.Adj l w ↔ w = v₁)
    (hL₂ : ∀ l ∈ L₂, ∀ w : V, T.Adj l w ↔ w = v₂)
    (hT₁₂ : (T.induce {x : V | x ∉ L₁ ∪ L₂}).IsTree)
    (hv₁_core : ∀ w : V, w ∉ L₁ ∪ L₂ → (T.Adj v₁ w ↔ w = r₀))
    (E' : Finset {x : V | x ∉ L₁ ∪ L₂})
    (hE_card : E'.card + L₁.card ≤ L₂.card + 1)
    (hE_cover : ∀ x : {x : V | x ∉ L₁ ∪ L₂}, x ≠ ⟨v₁, hv₁⟩ → x ∉ E' →
      x.val ≠ v₂ ∧
      ((x = ⟨r₀, hr₀⟩ ∨ treeParent hT₁₂ ⟨r₀, hr₀⟩ x = ⟨r₀, hr₀⟩) ∨
        ((treeParent hT₁₂ ⟨r₀, hr₀⟩ x).val ≠ v₂ ∧
          treeParent hT₁₂ ⟨r₀, hr₀⟩ x ≠ ⟨v₁, hv₁⟩ ∧
          treeParent hT₁₂ ⟨r₀, hr₀⟩ (treeParent hT₁₂ ⟨r₀, hr₀⟩ x) = ⟨r₀, hr₀⟩ ∧
          (∀ w : {x : V | x ∉ L₁ ∪ L₂},
            treeParent hT₁₂ ⟨r₀, hr₀⟩ w = ⟨r₀, hr₀⟩ →
            w = ⟨v₁, hv₁⟩ ∨ w = treeParent hT₁₂ ⟨r₀, hr₀⟩ x) ∧
          (∀ z : {x : V | x ∉ L₁ ∪ L₂},
            treeParent hT₁₂ ⟨r₀, hr₀⟩ z = treeParent hT₁₂ ⟨r₀, hr₀⟩ x → z = x))))
    (hmove : (moveLeaves T L₁ v₂ (fun h => hv₂ (Finset.mem_union_left L₂ h))).IsContained G) :
    T.IsContained G := by
  have hv₁_adj : ∀ w : {x : V | x ∉ L₁ ∪ L₂},
      (T.induce {x : V | x ∉ L₁ ∪ L₂}).Adj ⟨v₁, hv₁⟩ w ↔ w = ⟨r₀, hr₀⟩ := by
    intro w
    exact (hv₁_core w.1 w.2).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  apply isContained_of_parent_map_moveLeaves hG hcardV L₁ L₂ hdisj hv₁ hv₂ hv_ne hL₁ hL₂
    E' hE_card (treeParent hT₁₂ ⟨r₀, hr₀⟩) _ hmove
  intro S φ hS_mem hcard_v₂ x hx_ne hx_E _ hall
  obtain ⟨hx_v₂, hx_cases⟩ := hE_cover x hx_ne hx_E
  by_cases hx_d1 : x = ⟨r₀, hr₀⟩ ∨ treeParent hT₁₂ ⟨r₀, hr₀⟩ x = ⟨r₀, hr₀⟩
  · exact Or.inl (mem_shadow_of_treeParent_root_or_child hT₁₂ hS_mem φ hcard_v₂
      hv_ne.symm hx_v₂.symm hv₁_adj hx_d1 hall)
  · rcases hx_cases with hx_d1' | ⟨hq_v₂, hq_v₁, hq_depth, hr₀_only, hq_only⟩
    · exact False.elim (hx_d1 hx_d1')
    · simp only [not_or] at hx_d1
      exact Or.inl (mem_shadow_of_depth_two_bare_connector hT₁₂ hS_mem φ hcard_v₂
        hv_ne.symm hv₂_r₀ hq_v₂.symm hx_v₂.symm hx_ne hx_d1.1 hx_d1.2 hq_v₁
        hv₁_adj hq_depth hr₀_only hq_only hall)

end Erdos548
