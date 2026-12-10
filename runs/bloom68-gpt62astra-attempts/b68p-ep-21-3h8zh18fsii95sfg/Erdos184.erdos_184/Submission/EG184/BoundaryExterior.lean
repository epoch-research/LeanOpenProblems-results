import Submission.EG184.Jobs

/-! # Partition before pairing

The fibers over different exterior vertices have disjoint unordered edges: an edge
in a fiber has exactly one light endpoint. Restrict the remaining original edges
to the complement of the light set, retaining the heavy vertices.
-/

open SimpleGraph

namespace EG184.Boundary

variable {V : Type*}

open Classical in
noncomputable def fiber (G : SimpleGraph V) (L P : Finset V) (y : V) : Finset V :=
  if y ∈ P then ∅ else nb G y L

@[simp] theorem mem_fiber {G : SimpleGraph V} {L P : Finset V} {x y : V} :
    x ∈ fiber G L P y ↔ y ∉ P ∧ x ∈ L ∧ G.Adj y x := by
  classical
  by_cases hy : y ∈ P <;> simp [fiber, nb, hy]

/-- The original edges retained by the exterior, before restricting its type. -/
def exterior (G : SimpleGraph V) (S P D : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∉ S ∧ y ∉ S) ∨ (x ∈ D ∧ y ∉ P) ∨ (y ∈ D ∧ x ∉ P))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with h|h|h; exact .inl h.symm;
                                      exact .inr (.inr h); exact .inr (.inl h)⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

private def edgeAt (y : V) : V ↪ Sym2 V where
  toFun x := s(x,y)
  inj' := by intro x z h; rcases Sym2.eq_iff.mp h with h | h; exact h.1; exact h.1.trans h.2

variable [Fintype V]

open Classical in
/-- The disjoint union in the last summand is oriented only for indexing:
all edges in the equation have type `Sym2 V`. -/
theorem exterior_partition (G : SimpleGraph V) (S P D : Finset V) (hSP : S ⊆ P) (hDS : D ⊆ S) :
    let L := S \ D
    let X := ↥Lᶜ
    let H := (exterior G S P D).induce (Lᶜ : Finset V)
    G.edgeFinset.val = (box G S P).edgeFinset.val +
      H.edgeFinset.val.map (Sym2.map (Subtype.val : X → V)) +
      ∑ y : X, (fiber G L P y.val).val.map (fun x ↦ s(x,y.val)) := by
  classical
  let L := S \ D
  let X := ↥Lᶜ
  let K := exterior G S P D
  let C (y : X) := (fiber G L P y.val).map (edgeAt y.val)
  have notL (y : X) : y.val ∉ L := Finset.mem_compl.mp y.property
  have hd : (↑(Finset.univ : Finset X) : Set X).PairwiseDisjoint C := by
    intro y _ z _ hyz
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp he'
    rcases Sym2.eq_iff.mp heq with hh|hh
    · exact hyz (Subtype.ext hh.2.symm)
    · exact notL y (hh.1 ▸ (mem_fiber.mp hv).2.1)
  let B := Finset.univ.disjiUnion C hd
  have valB : B.val = ∑ y : X, (fiber G L P y.val).val.map (fun x ↦ s(x,y.val)) := rfl
  have memB (u v : V) : s(u,v) ∈ B ↔ G.Adj u v ∧ ((u ∈ L ∧ v ∉ P) ∨ (v ∈ L ∧ u ∉ P)) := by
    constructor
    · intro h
      obtain ⟨y, _, hy⟩ := Finset.mem_disjiUnion.mp h
      obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hy
      obtain ⟨hyP,hxL,hyx⟩ := mem_fiber.mp hx
      rcases Sym2.eq_iff.mp he with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · subst v; exact ⟨hyx.symm,.inl ⟨hxL,hyP⟩⟩
      · subst u; exact ⟨hyx,.inr ⟨hxL,hyP⟩⟩
    · rintro ⟨he, hu | hv⟩
      · let y : X := ⟨v, Finset.mem_compl.mpr (fun h ↦ hu.2 (hSP (Finset.mem_sdiff.mp h).1))⟩
        exact Finset.mem_disjiUnion.mpr ⟨y, Finset.mem_univ _, Finset.mem_map.mpr
          ⟨u, mem_fiber.mpr ⟨hu.2,hu.1,he.symm⟩,rfl⟩⟩
      · let y : X := ⟨u, Finset.mem_compl.mpr (fun h ↦ hv.2 (hSP (Finset.mem_sdiff.mp h).1))⟩
        exact Finset.mem_disjiUnion.mpr ⟨y, Finset.mem_univ _, Finset.mem_map.mpr
          ⟨v, mem_fiber.mpr ⟨hv.2,hv.1,he⟩,Sym2.eq_swap⟩⟩
  have sub : K.edgeFinset ⊆ Lᶜ.sym2 := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      intro h
      obtain ⟨_, hh⟩ := (mem_edgeFinset.mp h : K.Adj u v)
      simp only [Finset.mk_mem_sym2_iff, Finset.mem_compl, L, Finset.mem_sdiff]
      change (u ∉ S ∧ v ∉ S) ∨ (u ∈ D ∧ v ∉ P) ∨ (v ∈ D ∧ u ∉ P) at hh
      have := @hSP u; have := @hSP v; tauto
  change _ = _ + (shoreLeft K Lᶜ).edgeFinset.val.map _ + _
  rw [edgeFinset_induce_lift, Finset.inter_eq_left.mpr sub, ← valB]
  apply Multiset.ext.mpr; intro e
  induction e using Sym2.ind with
  | h u v =>
    simp only [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val,
      mem_edgeFinset, mem_edgeSet, memB]
    simp only [box, K, exterior, L, Finset.mem_sdiff]
    have := @hSP u; have := @hSP v; have := @hDS u; have := @hDS v
    grind only

end EG184.Boundary
