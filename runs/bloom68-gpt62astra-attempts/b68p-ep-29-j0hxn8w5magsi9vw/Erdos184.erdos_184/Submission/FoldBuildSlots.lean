import Submission.FoldContract

/-!
# Folding private vertices into globally reused slots

The adjacency hypothesis at a port refers only to the sparse graph `S`: an
ordinary port edge goes to a private, non-port vertex in that graph. The rest
of the payload `J` need not be covered by the sparse bags.
-/
namespace EG184
open Finset SimpleGraph

universe u v
variable {V : Type u}

namespace FoldBuild

/-- Genuine vertices and a *single* list of fresh slots, not one list per bag. -/
abbrev Vertex (D : Finset V) (m : ℕ) := {x : V // x ∉ D} ⊕ Fin m

theorem card_vertex [Fintype V] (D : Finset V) (m : ℕ) [Fintype (Vertex D m)] :
    Fintype.card (Vertex D m) = Fintype.card V - D.card + m := by
  classical
  have h : Fintype.card (Vertex D m) = Fintype.card {x : V // x ∉ D} + Fintype.card (Fin m) := by
    convert! Fintype.card_sum (α := {x : V // x ∉ D}) (β := Fin m) using 2
  rw [h, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe]

/-- The fold contract, together with the meaning of each kind of child vertex
and injectivity on *each* sparse bag (not global injectivity on ports). -/
structure PieceFold [Fintype V] {b : ℕ} (Q : Fin b → Finset V) (J : SimpleGraph V)
    (D : Finset V) (m : ℕ) (f : V → Vertex D m) : Prop extends FoldModel J D f m where
  genuine : ∀ x (hx : x ∉ D), f x = Sum.inl ⟨x, hx⟩
  port_slot : ∀ x ∈ D, ∃ j : Fin m, f x = Sum.inr j
  piece_inj : ∀ i, Set.InjOn f (Q i)

variable [Fintype V] {S J : SimpleGraph V} {b m : ℕ} {Q : Fin b → Finset V}

/-- Every sparse neighbor of a private vertex is in that vertex's bag. -/
theorem private_neighbor (cover : IsPieceCover S univ Q) {x y : V} {i : Fin b}
    (hp : x ∉ sharedPieceVertices univ Q) (hx : x ∈ Q i) (hxy : S.Adj x y) : y ∈ Q i := by
  obtain ⟨j, hj, hy⟩ := cover.edge x (mem_univ x) y (mem_univ y) hxy
  exact (cover.unique_of_not_shared (mem_univ x) hp |>.unique hj hx) ▸ hy

/-- This also applies to the combined ordinary and exceptional loads at a port. -/
theorem private_degree (cover : IsPieceCover S univ Q) (size : ∀ i, (Q i).card ≤ m)
    {x : V} (hp : x ∉ sharedPieceVertices univ Q) (hs : ∀ {y}, J.Adj x y → S.Adj x y)
    [Fintype (J.neighborSet x)] : J.degree x ≤ m := by
  obtain ⟨i, hi⟩ := cover.vertex x (mem_univ _)
  apply (card_le_card (s := J.neighborFinset x) (t := Q i) ?_).trans (size i)
  intro y hy
  exact private_neighbor cover hp hi (hs ((J.mem_neighborFinset x y).mp hy))

/-- Locally enumerate each bag into `Fin m`; at a port use its unique bag's
number. Edge collisions cannot occur: at a genuine end of a port edge all its
incident sparse edges have their other ends in the same bag. -/
theorem exists_pieceFold (cover : IsPieceCover S univ Q) (size : ∀ i, (Q i).card ≤ m)
    (D : Finset V) (privateD : ∀ x ∈ D, x ∉ sharedPieceVertices univ Q)
    (port : ∀ {x y}, x ∈ D → J.Adj x y → S.Adj x y ∧ y ∉ sharedPieceVertices univ Q ∧ y ∉ D) :
    ∃ f : V → Vertex D m, PieceFold Q J D m f := by
  classical
  choose owner home using fun x => cover.vertex x (mem_univ x)
  let label (i : Fin b) : Q i ↪ Fin m := (Q i).equivFin.toEmbedding.trans (Fin.castLEEmb (size i))
  let f (x : V) : Vertex D m := if hx : x ∈ D then Sum.inr (label (owner x) ⟨x, home x⟩)
    else Sum.inl ⟨x, hx⟩
  have local_label {x i} (hd : x ∈ D) (hi : x ∈ Q i) : f x = Sum.inr (label i ⟨x, hi⟩) := by
    obtain rfl : owner x = i := (cover.unique_of_not_shared (mem_univ _) (privateD _ hd)).unique
      (home x) hi
    exact dif_pos hd
  have fiber {x y} (he : f x = f y) (hne : x ≠ y) : x ∈ D ∧ y ∈ D := by
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · exact ⟨hx, hy⟩
    · simp [f, hx, hy] at he
    · simp [f, hx, hy] at he
    · simp [f, hx, hy] at he
      exact False.elim (hne he)
  have pinj (i) : Set.InjOn f (Q i) := by
    intro x hx y hy he
    by_contra hne
    obtain ⟨hd, hd'⟩ := fiber he hne
    rw [local_label hd hx, local_label hd' hy] at he
    exact hne (congrArg Subtype.val ((label i).injective (Sum.inr.inj he)))
  -- Ordered endpoint uniqueness. Apply in either orientation for unordered edges.
  have endpoint {x y x' y'} (h : J.Adj x y) (h' : J.Adj x' y')
      (he : f x = f x') (he' : f y = f y') : x = x' := by
    by_contra hne
    obtain ⟨hd, hd'⟩ := fiber he hne
    obtain ⟨hs, hp, ho⟩ := port hd h
    obtain rfl : y = y' := by by_contra hn; exact ho (fiber he' hn).1
    let i := owner y
    exact hne (pinj i (private_neighbor cover hp (home y) hs.symm)
      (private_neighbor cover hp (home y) (port hd' h').1.symm) he)
  refine ⟨f, { fiber := fun he hn => fiber he hn, slots := ?_, degree := ?_,
               independent := fun h hd => (port hd h).2.2, loopless := ?_, edge_inj := ?_,
               genuine := fun _ hx => dif_neg hx, port_slot := fun x hx => ⟨_, dif_pos hx⟩,
               piece_inj := pinj }⟩
  · intro inst
    calc
      (D.image f).card ≤ ((univ : Finset (Fin m)).image (Sum.inr : Fin m → Vertex D m)).card := by
        apply card_le_card
        intro w hw
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
        exact mem_image.mpr ⟨_, mem_univ _, (local_label hx (home x)).symm⟩
      _ ≤ (univ : Finset (Fin m)).card := card_image_le
      _ = m := by simp
  · intro x hx inst
    exact private_degree cover size (privateD _ hx) (fun h => (port hx h).1)
  · intro x y h he
    obtain ⟨hx, hy⟩ := fiber he h.ne
    exact (port hx h).2.2 hy
  · intro e h e' h' he
    induction e using Sym2.inductionOn with | _ x y =>
    induction e' using Sym2.inductionOn with | _ a b =>
    have hxy := J.mem_edgeSet.mp h
    have hab := J.mem_edgeSet.mp h'
    rcases Sym2.eq_iff.mp (show s(f x,f y) = s(f a,f b) from he) with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact Sym2.eq_iff.mpr (.inl ⟨endpoint hxy hab ha hb, endpoint hxy.symm hab.symm hb ha⟩)
    · exact Sym2.eq_iff.mpr (.inr ⟨endpoint hxy hab.symm hb ha, endpoint hxy.symm hab ha hb⟩)

end FoldBuild

/-- Even for a non-injective `f`, graph pushforward loses no payload edge to a
loop. This identifies a packing on the actual child with the input to the lift. -/
theorem FoldModel.map_edgeFinset {W : Type v} [Fintype V] {J : SimpleGraph V} {D : Finset V}
    {f : V → W} {m : ℕ} (model : FoldModel J D f m) [Fintype J.edgeSet]
    [Fintype (J.map f).edgeSet] [DecidableEq (Sym2 W)] :
    (J.map f).edgeFinset = J.edgeFinset.image (Sym2.map f) := by
  ext e
  constructor
  · induction e using Sym2.inductionOn with | _ x y =>
    intro he
    obtain ⟨_, a, b, h, rfl, rfl⟩ := (map_adj' f J x y).mp ((J.map f).mem_edgeSet.mp
      (mem_edgeFinset.mp he))
    exact mem_image.mpr ⟨s(a,b), mem_edgeFinset.mpr (J.mem_edgeSet.mpr h), rfl⟩
  · intro he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    induction a using Sym2.inductionOn with | _ x y =>
    have h := J.mem_edgeSet.mp (mem_edgeFinset.mp ha)
    exact mem_edgeFinset.mpr ((J.map f).mem_edgeSet.mpr (map_adj_apply' h (model.loopless h)))

end EG184
