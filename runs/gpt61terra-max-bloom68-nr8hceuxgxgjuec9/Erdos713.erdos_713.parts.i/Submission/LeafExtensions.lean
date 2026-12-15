import Submission.ForestExtremal
import Submission.C4Complete

/-!
# Extremal numbers of leaf extensions

A leaf extension is specified by a finite deletion order: repeatedly delete a
vertex of degree at most one until the original graph remains.  Degree zero
is permitted, so the ordering can also include isolated vertices and whole
disconnected forest components.  Copies are not required to be induced.

For a base graph `F` and fixed extension `H`, `extremal_ge` and `extremal_le`
prove the explicit sandwich

    ex(n,F) ≤ ex(n,H) ≤ ex(n,F) + (|V(H)| - 2) n.

In particular, the linear constant depends on the entire fixed extension,
not just the base independently of the number of leaves.  The proof handles
isolated vertices in `F` without assuming the false small-order monotonicity
of `ex(n,F)`.  `LeafExtension.exists_extending_copy` preserves the vertices of
each prescribed base copy.  Both an explicit attachment order and the usual
canonical greatest 2-core imply the leaf-deletion hypothesis.

`c4_equivalent_of_canonical_twoCore` gives `(1/2)n^(3/2)` for every finite
graph whose 2-core is isomorphic to C₄, and `c4_core_erdos713_instance`
states the exact `Fin q` conclusion of Erdős 713.  `forestAttach` is a
concrete family with arbitrary finite rooted or detached forest attachments.
-/

open Filter SimpleGraph
open scoped Topology

namespace LeafExtensions

universe u v w

open scoped Classical in
/-- `LeafExtension F H` records a finite sequence of leaf (or isolated
    vertex) deletions from `H` down to a graph isomorphic to `F`. -/
inductive LeafExtension {U : Type u} [Fintype U] (F : SimpleGraph U) :
    ∀ (W : Type v), [Fintype W] → SimpleGraph W → Prop where
  | base {W : Type v} [Fintype W] {H : SimpleGraph W} (e : H ≃g F) :
      LeafExtension F W H
  | leaf {W : Type v} [Fintype W] {H : SimpleGraph W} (x : W)
      (hx : H.degree x ≤ 1)
      (h : LeafExtension F ({x}ᶜ : Set W) (H.induce ({x}ᶜ : Set W))) :
      LeafExtension F W H

open scoped Classical in
/-- The original graph is contained in every leaf extension. -/
theorem LeafExtension.contains {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (h : LeafExtension F W H) : F ⊑ H := by
  induction h with
  | base e => exact ⟨e.symm.toCopy⟩
  | leaf x hx h ih => exact ih.trans ⟨Copy.induce _ _⟩

/-- If `S ⊆ T`, inducing on `S` in one step or in two gives the same graph. -/
def induceSubsetIso {X : Type u} (G : SimpleGraph X) (S T : Set X) (h : S ⊆ T) :
    G.induce S ≃g (G.induce T).induce {x : T | x.val ∈ S} where
  toFun := fun a => ⟨⟨a.val, h a.property⟩, a.property⟩
  invFun := fun b => ⟨b.val.val, b.property⟩
  left_inv := by intro a; apply Subtype.ext; rfl
  right_inv := by intro b; apply Subtype.ext; apply Subtype.ext; rfl
  map_rel_iff' := by intro a b; rfl

/-- Every vertex of `S` has two distinct neighbors inside `S`. -/
def HasTwoNeighborsIn {X : Type u} (G : SimpleGraph X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ G.Adj x y ∧ G.Adj x z

open scoped Classical in
/-- The two-neighbor formulation is exactly minimum induced degree at least
    two for finite graphs. -/
theorem hasTwoNeighborsIn_iff_degree {X : Type u} [Fintype X]
    (G : SimpleGraph X) (S : Set X) :
    HasTwoNeighborsIn G S ↔ ∀ x : S, 2 ≤ (G.induce S).degree x := by
  classical
  constructor
  · intro h a
    obtain ⟨y, hy, z, hz, hyz, hay, haz⟩ := h a.val a.property
    let b : S := ⟨y, hy⟩
    let c : S := ⟨z, hz⟩
    have hb : b ∈ (G.induce S).neighborFinset a :=
      ((G.induce S).mem_neighborFinset a b).mpr hay
    have hc : c ∈ (G.induce S).neighborFinset a :=
      ((G.induce S).mem_neighborFinset a c).mpr haz
    have hbc : b ≠ c := fun h => hyz (congrArg Subtype.val h)
    have hh : 1 < ((G.induce S).neighborFinset a).card :=
      Finset.one_lt_card_iff.mpr ⟨b, c, hb, hc, hbc⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hh
    omega
  · intro h x hx
    let a : S := ⟨x, hx⟩
    have hh : 1 < ((G.induce S).neighborFinset a).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      have h' := h a
      omega
    obtain ⟨b, c, hb, hc, hbc⟩ := Finset.one_lt_card_iff.mp hh
    refine ⟨b.val, b.property, c.val, c.property, ?_,
      ((G.induce S).mem_neighborFinset a b).mp hb,
      ((G.induce S).mem_neighborFinset a c).mp hc⟩
    intro hbc'
    exact hbc (Subtype.ext hbc')

/-- The usual intrinsic 2-core: its induced graph has minimum degree at
    least two, and it contains every other such vertex set. -/
def IsTwoCore {X : Type u} (G : SimpleGraph X) (S : Set X) : Prop :=
  HasTwoNeighborsIn G S ∧ ∀ T : Set X, HasTwoNeighborsIn G T → T ⊆ S

/-- If a 2-core exists, its vertex set is unique. -/
theorem IsTwoCore.unique {X : Type u} {G : SimpleGraph X} {S T : Set X}
    (hS : IsTwoCore G S) (hT : IsTwoCore G T) : S = T :=
  Set.Subset.antisymm (hT.2 S hS.1) (hS.2 T hT.1)

/-- The canonical 2-core is the union of all sets having two neighbors at
    each of their vertices.  This construction also works for infinite graphs. -/
def twoCoreVertices {X : Type u} (G : SimpleGraph X) : Set X :=
  {x | ∃ S : Set X, HasTwoNeighborsIn G S ∧ x ∈ S}

/-- The canonical vertex set is indeed the greatest 2-core. -/
theorem twoCoreVertices_isTwoCore {X : Type u} (G : SimpleGraph X) :
    IsTwoCore G (twoCoreVertices G) := by
  constructor
  · intro x hx
    obtain ⟨S, hS, hx⟩ := hx
    obtain ⟨y, hy, z, hz, hyz, hxy, hxz⟩ := hS x hx
    exact ⟨y, ⟨S, hS, hy⟩, z, ⟨S, hS, hz⟩, hyz, hxy, hxz⟩
  · intro S hS x hx
    exact ⟨S, hS, hx⟩

/-- The intrinsic 2-core is unique and is given by `twoCoreVertices`. -/
theorem IsTwoCore.eq_twoCoreVertices {X : Type u} {G : SimpleGraph X} {S : Set X}
    (hS : IsTwoCore G S) : S = twoCoreVertices G :=
  hS.unique (twoCoreVertices_isTwoCore G)

/-- Restricting a graph to any vertex set containing its 2-core leaves the
    2-core unchanged (up to the canonical subtype identification). -/
theorem IsTwoCore.induce_of_superset {X : Type u} {G : SimpleGraph X}
    {S Y : Set X} (hS : IsTwoCore G S) (hSY : S ⊆ Y) :
    IsTwoCore (G.induce Y) {y : Y | y.val ∈ S} := by
  constructor
  · intro a ha
    obtain ⟨b, hb, c, hc, hbc, hab, hac⟩ := hS.1 a.val ha
    refine ⟨⟨b, hSY hb⟩, hb, ⟨c, hSY hc⟩, hc, ?_, hab, hac⟩
    intro h
    exact hbc (congrArg Subtype.val h)
  · intro T hT a ha
    let image : Set X := Subtype.val '' T
    have hmin : HasTwoNeighborsIn G image := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, c, hc, hbc, hab, hac⟩ := hT a ha
      refine ⟨b.val, ⟨b, hb, rfl⟩, c.val, ⟨c, hc, rfl⟩, ?_, hab, hac⟩
      intro h
      exact hbc (Subtype.ext h)
    have hsubset := hS.2 image hmin
    exact hsubset ⟨a, ha, rfl⟩

open scoped Classical in
/-- If a finite graph has vertices outside its 2-core, one of those vertices
    has degree at most one. -/
theorem IsTwoCore.exists_degree_le_one_outside {X : Type u} [Fintype X]
    {G : SimpleGraph X} {S : Set X} (hS : IsTwoCore G S)
    (hex : ∃ x : X, x ∉ S) : ∃ x : X, x ∉ S ∧ G.degree x ≤ 1 := by
  classical
  by_contra hsmall
  have hlarge (x : X) (hx : x ∉ S) : 2 ≤ G.degree x := by
    by_contra hbad
    apply hsmall
    exact ⟨x, hx, by omega⟩
  have huniv : HasTwoNeighborsIn G Set.univ := by
    intro x _
    by_cases hx : x ∈ S
    · obtain ⟨y, hy, z, hz, hyz, hxy, hxz⟩ := hS.1 x hx
      exact ⟨y, Set.mem_univ _, z, Set.mem_univ _, hyz, hxy, hxz⟩
    · have hcard : 1 < (G.neighborFinset x).card := by
        rw [G.card_neighborFinset_eq_degree]
        have hh := hlarge x hx
        omega
      obtain ⟨y, z, hy, hz, hyz⟩ := Finset.one_lt_card_iff.mp hcard
      exact ⟨y, Set.mem_univ _, z, Set.mem_univ _, hyz,
        (G.mem_neighborFinset x y).mp hy, (G.mem_neighborFinset x z).mp hz⟩
  have hsubset := hS.2 Set.univ huniv
  obtain ⟨x, hx⟩ := hex
  exact hx (hsubset (Set.mem_univ x))

open scoped Classical in
/-- The intrinsic 2-core can be reached by finitely many degree-at-most-one
    deletions.  Thus the reduction applies to an ordinary 2-core, without
    taking an attachment order as an extra assumption. -/
theorem LeafExtension.of_twoCore {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (H : SimpleGraph W) (S : Set W)
    (e : H.induce S ≃g F) (hcore : IsTwoCore H S) : LeafExtension F W H := by
  classical
  have aux : ∀ n : ℕ, ∀ (X : Type v) [Fintype X] (G : SimpleGraph X)
      (S : Set X), Fintype.card X = n → (G.induce S ≃g F) →
      IsTwoCore G S → LeafExtension F X G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X _ G S hn e hcore
      by_cases hall : ∀ x : X, x ∈ S
      · let iso : G ≃g G.induce S := {
          toFun := fun a => ⟨a, hall a⟩
          invFun := fun b => b.val
          left_inv := fun _ => rfl
          right_inv := by intro b; apply Subtype.ext; rfl
          map_rel_iff' := by intro a b; rfl }
        exact LeafExtension.base (e.comp iso)
      · have hex : ∃ x : X, x ∉ S := by simpa only [not_forall] using hall
        obtain ⟨x, hxS, hx⟩ := hcore.exists_degree_le_one_outside hex
        let Y := ({x}ᶜ : Set X)
        let S' : Set Y := {y | y.val ∈ S}
        have hsub : S ⊆ Y := by
          intro a ha
          change a ∉ ({x} : Set X)
          intro hax
          have : a = x := by simpa only [Set.mem_singleton_iff] using hax
          subst a
          exact hxS ha
        let coreIso := induceSubsetIso G S Y hsub
        have hsize : Fintype.card Y + 1 = Fintype.card X :=
          Indep713Forest.card_compl_singleton_add_one x
        have hlt : Fintype.card Y < n := by omega
        have hcore' : IsTwoCore (G.induce Y) S' := hcore.induce_of_superset hsub
        exact LeafExtension.leaf x hx
          (ih (Fintype.card Y) hlt Y (G.induce Y) S' rfl (e.comp coreIso.symm) hcore')
  exact aux (Fintype.card W) W H S rfl e hcore

/-- An attachment order for `H` relative to a fixed core `S`.

    All core vertices are regarded as already present.  For each vertex
    outside the core, at most one neighbor lies in the core or has smaller
    rank.  Thus adding the outside vertices in increasing rank attaches each
    as a leaf or an isolated vertex. -/
def AttachmentOrder {W : Type u} (H : SimpleGraph W) (S : Set W) (rank : W → ℕ) : Prop :=
  Function.Injective rank ∧ ∀ x, x ∉ S → ∀ y z,
    H.Adj x y → H.Adj x z →
    (y ∈ S ∨ rank y < rank x) → (z ∈ S ∨ rank z < rank x) → y = z

open scoped Classical in
/-- If the base already has minimum degree at least two, an attachment
    order proves that it is precisely the 2-core of the whole graph. -/
theorem AttachmentOrder.isTwoCore {W : Type u} [Fintype W]
    {H : SimpleGraph W} {S : Set W} {rank : W → ℕ}
    (horder : AttachmentOrder H S rank) (hS : HasTwoNeighborsIn H S) :
    IsTwoCore H S := by
  classical
  refine ⟨hS, ?_⟩
  intro T hT x hx
  by_contra hxS
  let outside : Finset W := Finset.univ.filter (fun z => z ∈ T ∧ z ∉ S)
  have hnempty : outside.Nonempty := ⟨x, by simp [outside, hx, hxS]⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image outside rank hnempty
  have hwT : w ∈ T := (by simpa [outside] using hw : w ∈ T ∧ w ∉ S).1
  have hwS : w ∉ S := (by simpa [outside] using hw : w ∈ T ∧ w ∉ S).2
  obtain ⟨y, hyT, z, hzT, hyz, hwy, hwz⟩ := hT w hwT
  have hbefore (a : W) (haT : a ∈ T) (hwa : H.Adj w a) :
      a ∈ S ∨ rank a < rank w := by
    by_cases haS : a ∈ S
    · exact Or.inl haS
    · right
      have haout : a ∈ outside := by simp [outside, haT, haS]
      have hle := hmax a haout
      have hne : rank a ≠ rank w := by
        intro heq
        exact hwa.ne.symm (horder.1 heq)
      omega
  exact hyz (horder.2 w hwS y z hwy hwz (hbefore y hyT hwy) (hbefore z hzT hwz))

open scoped Classical in
/-- An explicit increasing attachment order implies the inductive finite
    leaf-deletion hypothesis.  Vertices of degree zero are allowed. -/
theorem LeafExtension.of_attachment_order {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (H : SimpleGraph W) (S : Set W)
    (e : H.induce S ≃g F) (rank : W → ℕ) (horder : AttachmentOrder H S rank) :
    LeafExtension F W H := by
  classical
  have aux : ∀ n : ℕ, ∀ (X : Type v) [Fintype X] (G : SimpleGraph X)
      (S : Set X) (rank : X → ℕ), Fintype.card X = n →
      (G.induce S ≃g F) → AttachmentOrder G S rank → LeafExtension F X G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X _ G S rank hn e horder
      obtain ⟨hinj, hlocal⟩ := horder
      by_cases hall : ∀ x : X, x ∈ S
      · let iso : G ≃g G.induce S := {
          toFun := fun a => ⟨a, hall a⟩
          invFun := fun b => b.val
          left_inv := fun _ => rfl
          right_inv := by intro b; apply Subtype.ext; rfl
          map_rel_iff' := by intro a b; rfl }
        exact LeafExtension.base (e.comp iso)
      · have hex : ∃ x : X, x ∉ S := by simpa only [not_forall] using hall
        let outside : Finset X := Finset.univ.filter (fun x => x ∉ S)
        have hnempty : outside.Nonempty := by
          obtain ⟨x, hx⟩ := hex
          exact ⟨x, by simp [outside, hx]⟩
        obtain ⟨x, hxt, hmax⟩ := Finset.exists_max_image outside rank hnempty
        have hx : x ∉ S := by simpa [outside] using hxt
        have hbefore (y : X) (hxy : G.Adj x y) : y ∈ S ∨ rank y < rank x := by
          by_cases hy : y ∈ S
          · exact Or.inl hy
          · right
            have hyout : y ∈ outside := by simp [outside, hy]
            have hle := hmax y hyout
            have hne : rank y ≠ rank x := by
              intro heq
              exact hxy.ne.symm (hinj heq)
            omega
        have hsmall : G.degree x ≤ 1 := by
          rw [← G.card_neighborFinset_eq_degree]
          apply Finset.card_le_one_iff.mpr
          intro y z hy hz
          have hy' : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          have hz' : G.Adj x z := (G.mem_neighborFinset x z).mp hz
          exact hlocal x hx y z hy' hz' (hbefore y hy') (hbefore z hz')
        let Y := ({x}ᶜ : Set X)
        let S' : Set Y := {y | y.val ∈ S}
        let rank' : Y → ℕ := fun y => rank y.val
        have hsub : S ⊆ Y := by
          intro a ha
          change a ∉ ({x} : Set X)
          intro hax
          have : a = x := by simpa only [Set.mem_singleton_iff] using hax
          subst a
          exact hx ha
        let coreIso : G.induce S ≃g (G.induce Y).induce S' := {
          toFun := fun a => ⟨⟨a.val, hsub a.property⟩, a.property⟩
          invFun := fun b => ⟨b.val.val, b.property⟩
          left_inv := by intro a; apply Subtype.ext; rfl
          right_inv := by intro b; apply Subtype.ext; apply Subtype.ext; rfl
          map_rel_iff' := by intro a b; rfl }
        have hsize : Fintype.card Y + 1 = Fintype.card X :=
          Indep713Forest.card_compl_singleton_add_one x
        have hlt : Fintype.card Y < n := by omega
        have horder' : AttachmentOrder (G.induce Y) S' rank' := by
          constructor
          · intro a b hab
            apply Subtype.ext
            exact hinj hab
          · intro a ha b c hab hac hb hc
            change a.val ∉ S at ha
            change G.Adj a.val b.val at hab
            change G.Adj a.val c.val at hac
            change b.val ∈ S ∨ rank b.val < rank a.val at hb
            change c.val ∈ S ∨ rank c.val < rank a.val at hc
            apply Subtype.ext
            exact hlocal a.val ha b.val c.val hab hac hb hc
        exact LeafExtension.leaf x hsmall
          (ih (Fintype.card Y) hlt Y (G.induce Y) S' rank' rfl (e.comp coreIso.symm) horder')
  exact aux (Fintype.card W) W H S rank rfl e horder

open scoped Classical in
/-- A degree-at-most-one vertex can be added to a copy without moving any
    of the previously embedded vertices.  This is the pointwise strengthening
    of `Indep713Forest.extend_copy_of_degree_le_one`. -/
theorem extend_copy_preserving {W : Type u} {V : Type v} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (x : W) (hx : H.degree x ≤ 1)
    (hcard : Fintype.card W ≤ Fintype.card V)
    (hdeg : ∀ v, Fintype.card W - 1 ≤ G.degree v)
    (f : (H.induce ({x}ᶜ : Set W)).Copy G) :
    ∃ g : H.Copy G, ∀ z : ({x}ᶜ : Set W), g z.val = f z := by
  classical
  let used : Finset V := Finset.univ.image (fun z : ({x}ᶜ : Set W) => f z)
  have hused : used.card + 1 = Fintype.card W := by
    dsimp [used]
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun z => f z) from f.injective),
      Finset.card_univ]
    exact Indep713Forest.card_compl_singleton_add_one x
  have hchoose : ∃ y : V, y ∉ used ∧
      ∀ z : ({x}ᶜ : Set W), H.Adj x z.val → G.Adj y (f z) := by
    by_cases hneighbor : ∃ p, H.Adj x p
    · have hpos : 0 < H.degree x := (H.degree_pos_iff_exists_adj x).2 hneighbor
      have hdegree : H.degree x = 1 := by omega
      obtain ⟨p, hp, hp_unique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdegree
      let p' : ({x}ᶜ : Set W) := ⟨p, by simpa using hp.ne.symm⟩
      have hpused : f p' ∈ used := Finset.mem_image.mpr ⟨p', Finset.mem_univ _, rfl⟩
      let avoid := used.erase (f p')
      have havoid : avoid.card + 2 = Fintype.card W := by
        dsimp [avoid]
        rw [Finset.card_erase_of_mem hpused]
        have hpusedpos : 0 < used.card := Finset.card_pos.mpr ⟨f p', hpused⟩
        omega
      have hlt : avoid.card < (G.neighborFinset (f p')).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        have hh := hdeg (f p')
        omega
      obtain ⟨y, hy, hyavoid⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hadj : G.Adj (f p') y := (G.mem_neighborFinset (f p') y).mp hy
      have hyused : y ∉ used := by
        intro hyused
        apply hyavoid
        exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hyused⟩
      refine ⟨y, hyused, ?_⟩
      intro z hz
      have hzp : z = p' := Subtype.ext (hp_unique z.val hz)
      subst z
      exact hadj.symm
    · have hlt : used.card < (Finset.univ : Finset V).card := by
        rw [Finset.card_univ]
        omega
      obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨y, hy, fun z hz => (hneighbor ⟨z.val, hz⟩).elim⟩
  obtain ⟨y, hyused, hyadj⟩ := hchoose
  let f' (z : W) : V := if hz : z = x then y else f ⟨z, by simpa using hz⟩
  have f'_at : f' x = y := by simp [f']
  have f'_other (z : W) (hz : z ≠ x) : f' z = f ⟨z, by simpa using hz⟩ := by
    simp [f', hz]
  have hinj : Function.Injective f' := by
    intro a b hab
    by_cases ha : a = x
    · subst a
      by_cases hb : b = x
      · exact hb.symm
      · have hm : f ⟨b, by simpa using hb⟩ ∈ used :=
          Finset.mem_image.mpr ⟨⟨b, by simpa using hb⟩, Finset.mem_univ _, rfl⟩
        rw [f'_at, f'_other b hb] at hab
        exact (hyused (hab ▸ hm)).elim
    · by_cases hb : b = x
      · subst b
        have hm : f ⟨a, by simpa using ha⟩ ∈ used :=
          Finset.mem_image.mpr ⟨⟨a, by simpa using ha⟩, Finset.mem_univ _, rfl⟩
        rw [f'_other a ha, f'_at] at hab
        exact (hyused (hab ▸ hm)).elim
      · rw [f'_other a ha, f'_other b hb] at hab
        exact congrArg Subtype.val (f.injective hab)
  have hpres : ∀ a b, H.Adj a b → G.Adj (f' a) (f' b) := by
    intro a b hab
    by_cases ha : a = x
    · subst a
      have hb : b ≠ x := hab.ne.symm
      rw [f'_at, f'_other b hb]
      exact hyadj ⟨b, by simpa using hb⟩ hab
    · by_cases hb : b = x
      · subst b
        rw [f'_other a ha, f'_at]
        exact (hyadj ⟨a, by simpa using ha⟩ hab.symm).symm
      · rw [f'_other a ha, f'_other b hb]
        exact f.toHom.map_adj hab
  refine ⟨⟨⟨f', fun {_ _} h => hpres _ _ h⟩, hinj⟩, ?_⟩
  intro z
  have hz : z.val ≠ x := by
    intro heq
    exact z.property (by simpa only [Set.mem_singleton_iff] using heq)
  exact f'_other z.val hz


open scoped Classical in
/-- A leaf-deletion order determines a base copy in the extension such that
    every copy of the base in a sufficiently large high-minimum-degree host
    extends *without moving its vertices*. -/
theorem LeafExtension.exists_extending_copy {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (h : LeafExtension F W H) :
    ∃ e : F.Copy H,
      ∀ {V : Type w} [Fintype V] (G : SimpleGraph V),
        Fintype.card W ≤ Fintype.card V →
        (∀ v, Fintype.card W - 1 ≤ G.degree v) →
        ∀ f : F.Copy G, ∃ g : H.Copy G, ∀ u, g (e u) = f u := by
  induction h with
  | base e =>
    refine ⟨e.symm.toCopy, ?_⟩
    intro V _ G hc hd f
    refine ⟨f.comp e.toCopy, ?_⟩
    intro u
    change f (e (e.symm u)) = f u
    rw [e.apply_symm_apply]
  | @leaf W _ H x hx h ih =>
    obtain ⟨e, ih⟩ := ih
    refine ⟨(Copy.induce H ({x}ᶜ : Set W)).comp e, ?_⟩
    intro V _ G hcard hdeg f
    have hsize : Fintype.card ({x}ᶜ : Set W) + 1 = Fintype.card W :=
      Indep713Forest.card_compl_singleton_add_one x
    have hc : Fintype.card ({x}ᶜ : Set W) ≤ Fintype.card V := by omega
    have hd : ∀ v, Fintype.card ({x}ᶜ : Set W) - 1 ≤ G.degree v := by
      intro v
      have := hdeg v
      omega
    obtain ⟨g, hg⟩ := ih G hc hd f
    obtain ⟨g', hg'⟩ := extend_copy_preserving H G x hx hcard hdeg g
    refine ⟨g', ?_⟩
    intro u
    change g' (e u).val = f u
    rw [hg' (e u), hg u]

open scoped Classical in
/-- In a sufficiently large host of minimum degree at least `|H|-1`, any
    base copy yields a copy of the whole leaf extension. -/
theorem LeafExtension.copy_of_min_degree {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (h : LeafExtension F W H)
    {V : Type w} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card W ≤ Fintype.card V)
    (hdeg : ∀ v, Fintype.card W - 1 ≤ G.degree v)
    (hcopy : F ⊑ G) : H ⊑ G := by
  obtain ⟨e, he⟩ := LeafExtension.exists_extending_copy.{u, v, w} h
  obtain ⟨f⟩ := hcopy
  obtain ⟨g, _⟩ := he G hcard hdeg f
  exact ⟨g⟩

open scoped Classical in
/-- Padding a sufficiently large `F`-free graph with isolated vertices is
    still `F`-free.  Isolated vertices of `F` can be relocated into the
    original graph; non-isolated vertices of any copy must already lie there. -/
theorem free_map_of_card_le {U V X : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph U) (G : SimpleGraph V) (hfree : F.Free G)
    (hcard : Fintype.card U ≤ Fintype.card V) (f : V ↪ X) : F.Free (G.map f) := by
  classical
  intro hc
  obtain ⟨c⟩ := hc
  by_cases hV : Nonempty V
  · let : Nonempty V := hV
    let active : Finset U := Finset.univ.filter (fun w => ∃ z, F.Adj w z)
    let g : U → V := fun w => Function.invFun f (c w)
    have hactive : ∀ w ∈ active, f (g w) = c w := by
      intro w hw
      have hw' : ∃ z, F.Adj w z := by simpa [active] using hw
      obtain ⟨z, hz⟩ := hw'
      have hadj : (G.map f).Adj (c w) (c z) := c.toHom.map_adj hz
      obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj f G _ _).mp hadj
      dsimp [g]
      rw [← ha]
      exact Function.apply_invFun_apply
    have hgi : Set.InjOn g (↑active : Set U) := by
      intro a ha b hb hab
      apply c.injective
      change c a = c b
      rw [← hactive a ha, ← hactive b hb, hab]
    let used : Finset V := active.image g
    have hused : used.card ≤ Fintype.card U := by
      calc
        used.card ≤ active.card := Finset.card_image_le
        _ ≤ Fintype.card U := Finset.card_le_univ _
    obtain ⟨t, hsub, _, ht⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ used) hused (by simpa using hcard)
    have hmap : active.image g ⊆ t := hsub
    obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (by rw [ht]) hmap hgi
    apply hfree
    refine ⟨⟨⟨fun w => (e w : V), ?_⟩, ?_⟩⟩
    · intro a b hab
      have ha : a ∈ active := by
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b, hab⟩
      have hb : b ∈ active := by
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, hab.symm⟩
      rw [he a ha, he b hb]
      have h' : (G.map f).Adj (c a) (c b) := c.toHom.map_adj hab
      rw [← hactive a ha, ← hactive b hb] at h'
      exact SimpleGraph.map_adj_apply.mp h'
    · exact Subtype.val_injective.comp e.injective
  · let : IsEmpty V := not_nonempty_iff.mp hV
    have hu : Fintype.card U = 0 := by simp at hcard; omega
    let : IsEmpty U := Fintype.card_eq_zero_iff.mp hu
    apply hfree
    refine ⟨⟨⟨fun a => isEmptyElim a, ?_⟩, ?_⟩⟩
    · intro a
      exact isEmptyElim a
    · intro a
      exact isEmptyElim a

open scoped Classical in
/-- Extremal numbers are monotone once the smaller host has at least as
    many vertices as the forbidden graph.  This includes patterns with
    isolated vertices and does not assert the false small-order monotonicity. -/
theorem extremal_mono_of_card_le {U : Type*} [Fintype U] (F : SimpleGraph U)
    {m n : ℕ} (hF : Fintype.card U ≤ m) (hmn : m ≤ n) :
    extremalNumber m F ≤ extremalNumber n F := by
  classical
  have hb : extremalNumber (Fintype.card (Fin m)) F ≤ extremalNumber n F := by
    apply (extremalNumber_le_iff (V := Fin m) F _).2
    intro G _ hfree
    let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
    have hf := free_map_of_card_le F G hfree (by simpa using hF) f
    have hlower := card_edgeFinset_le_extremalNumber hf
    have hcard : (G.map f).edgeFinset.card = G.edgeFinset.card := by
      have hm := card_edgeFinset_map f G
      convert hm using 1
      congr 1
      ext e
      simp only [mem_edgeFinset]
    rw [hcard] at hlower
    simpa only [Fintype.card_fin] using hlower
  simpa only [Fintype.card_fin] using hb

open scoped Classical in
/-- A leaf-extension-free host has at most the base extremal number plus
    `(|H|-2)|V|` edges.  The base graph may have isolated vertices. -/
theorem card_edges_le_of_free {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H)
    {V : Type w} [Fintype V] (G : SimpleGraph V) (hfree : H.Free G) :
    G.edgeFinset.card ≤ extremalNumber (Fintype.card V) F +
      (Fintype.card W - 2) * Fintype.card V := by
  classical
  have hUW : Fintype.card U ≤ Fintype.card W := by
    obtain ⟨f⟩ := hExt.contains
    exact Fintype.card_le_of_injective f f.injective
  let N := Fintype.card V
  have aux : ∀ n : ℕ, ∀ (X : Type w) [Fintype X] (G' : SimpleGraph X),
      Fintype.card X = n → n ≤ N → H.Free G' →
      G'.edgeFinset.card ≤ extremalNumber N F + (Fintype.card W - 2) * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro X _ G' hn hnN hfree'
      by_cases hgood : F.Free G' ∧ Fintype.card U ≤ Fintype.card X
      · have hg := card_edgeFinset_le_extremalNumber hgood.1
        have hm : extremalNumber (Fintype.card X) F ≤ extremalNumber N F :=
          extremal_mono_of_card_le F hgood.2 (by omega)
        omega
      · by_cases hX : Nonempty X
        · obtain ⟨v₀⟩ := hX
          have hlow : ∃ x : X, G'.degree x < Fintype.card W - 1 := by
            by_contra h
            have hd : ∀ x, Fintype.card W - 1 ≤ G'.degree x := by
              simpa only [not_exists, not_lt] using h
            have hc : Fintype.card W ≤ Fintype.card X := by
              have hlt := G'.degree_lt_card_verts v₀
              have hd₀ := hd v₀
              omega
            have hf : F.Free G' := by
              intro hcopy
              exact hfree' (hExt.copy_of_min_degree G' hc hd hcopy)
            exact hgood ⟨hf, hUW.trans hc⟩
          obtain ⟨x, hx⟩ := hlow
          let Y := ({x}ᶜ : Set X)
          have hY : Fintype.card Y + 1 = Fintype.card X :=
            Indep713Forest.card_compl_singleton_add_one x
          have hlt : Fintype.card Y < n := by omega
          have hfreeY : H.Free (G'.induce Y) := by
            intro hcopy
            exact hfree' (hcopy.trans ⟨Copy.induce G' Y⟩)
          have hrec := ih (Fintype.card Y) hlt Y (G'.induce Y) rfl (by omega) hfreeY
          have hedge : (G'.induce Y).edgeFinset.card = G'.edgeFinset.card - G'.degree x := by
            rw [G'.card_edgeFinset_induce_compl_singleton, G'.card_edgeFinset_deleteIncidenceSet]
          have hrec' : (G'.induce Y).edgeFinset.card ≤
              extremalNumber N F + (Fintype.card W - 2) * Fintype.card Y := by
            convert hrec using 1
            congr 1
          rw [hedge] at hrec'
          have hdle := G'.degree_le_card_edgeFinset x
          have hx' : G'.degree x ≤ Fintype.card W - 2 := by omega
          have hproduct : (Fintype.card W - 2) * n =
              (Fintype.card W - 2) * Fintype.card Y + (Fintype.card W - 2) := by
            rw [← hn, ← hY, Nat.mul_add, Nat.mul_one]
          rw [hproduct]
          omega
        · let : IsEmpty X := not_nonempty_iff.mp hX
          have hedge : G'.edgeFinset.card = 0 := by
            apply Finset.card_eq_zero.mpr
            ext ⟨a, b⟩
            exact isEmptyElim a
          omega
  exact aux N V G rfl le_rfl hfree

open scoped Classical in
/-- Explicit upper bound for every `n`; the constant depends only on the
    fixed leaf-extended forbidden graph. -/
theorem extremal_le {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H) (n : ℕ) :
    extremalNumber n H ≤ extremalNumber n F + (Fintype.card W - 2) * n := by
  classical
  have hb : extremalNumber (Fintype.card (Fin n)) H ≤
      extremalNumber n F + (Fintype.card W - 2) * n := by
    apply (extremalNumber_le_iff (V := Fin n) H _).2
    intro G _ hfree
    have h := card_edges_le_of_free hExt G hfree
    simp only [Fintype.card_fin] at h
    convert h using 1
    congr 1
    ext e
    simp only [mem_edgeFinset]
  simpa only [Fintype.card_fin] using hb

open scoped Classical in
/-- The base graph is contained in the extension, so its extremal number
    is the lower end of the sandwich. -/
theorem extremal_ge {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H) (n : ℕ) :
    extremalNumber n F ≤ extremalNumber n H :=
  hExt.contains.extremalNumber_le

open scoped Classical in
/-- Adding leaves cannot decrease the number of edges in the forbidden
    graph itself. -/
theorem LeafExtension.edge_count_le {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H) :
    F.edgeFinset.card ≤ H.edgeFinset.card := by
  classical
  obtain ⟨f⟩ := hExt.contains
  rw [F.edgeFinset_card, H.edgeFinset_card]
  exact Fintype.card_le_of_embedding f.mapEdgeSet

open scoped Classical in
/-- The difference in extremal numbers is `O(n)` for every finite base
    graph and every fixed finite leaf extension. -/
theorem extremal_difference_bigO {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n H : ℝ) - (extremalNumber n F : ℝ))
      (fun n : ℕ => (n : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound ((Fintype.card W - 2 : ℕ) : ℝ)
  filter_upwards with n
  have hlo : (extremalNumber n F : ℝ) ≤ (extremalNumber n H : ℝ) := by
    exact_mod_cast extremal_ge hExt n
  have hup : (extremalNumber n H : ℝ) ≤ (extremalNumber n F : ℝ) +
      ((Fintype.card W - 2 : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast extremal_le hExt n
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo),
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
  linarith

open scoped Classical in
/-- A linear extremal bound for the base remains linear after any finite
    leaf extension. -/
theorem linear_bigO_of_base {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H)
    (hF : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n F : ℝ)) (fun n : ℕ => (n : ℝ))) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  have h := hF.add (extremal_difference_bigO hExt)
  have heq : (fun n : ℕ => (extremalNumber n F : ℝ) +
      ((extremalNumber n H : ℝ) - (extremalNumber n F : ℝ))) =
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    funext n
    ring
  rw [heq] at h
  exact h

open scoped Classical in
/-- At the linear boundary, the extension still has a positive linear
    equivalent; its coefficient need not equal the base coefficient. -/
theorem linear_equivalent_of_base_bigO {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H)
    (he : 2 ≤ H.edgeFinset.card)
    (hF : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n F : ℝ)) (fun n : ℕ => (n : ℝ))) :
    ∃ c : ℝ, (1 / 2 : ℝ) ≤ c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ)) := by
  obtain ⟨c, hc, _, hequiv⟩ :=
    Indep713All.linear_equivalent_of_bigO H he (linear_bigO_of_base hExt hF)
  exact ⟨c, hc, hequiv⟩

open scoped Classical in
/-- The extremal sandwich under the explicit vertex-order hypothesis. -/
theorem extremal_bounds_of_attachment_order {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (H : SimpleGraph W) (S : Set W)
    (e : H.induce S ≃g F) (rank : W → ℕ) (horder : AttachmentOrder H S rank) (n : ℕ) :
    extremalNumber n F ≤ extremalNumber n H ∧
      extremalNumber n H ≤ extremalNumber n F + (Fintype.card W - 2) * n := by
  have hext := LeafExtension.of_attachment_order F H S e rank horder
  exact ⟨extremal_ge hext n, extremal_le hext n⟩

open scoped Classical in
/-- The difference is `O(n)` directly from an attachment order. -/
theorem extremal_difference_bigO_of_attachment_order {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (H : SimpleGraph W) (S : Set W)
    (e : H.induce S ≃g F) (rank : W → ℕ) (horder : AttachmentOrder H S rank) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n H : ℝ) - (extremalNumber n F : ℝ))
      (fun n : ℕ => (n : ℝ)) :=
  extremal_difference_bigO (LeafExtension.of_attachment_order F H S e rank horder)

open scoped Classical in
/-- A linear error is negligible at any superlinear asymptotic scale. -/
theorem equivalent_of_superlinear_scale {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H)
    (scale : ℕ → ℝ)
    (hscale : Asymptotics.IsLittleO atTop (fun n : ℕ => (n : ℝ)) scale)
    (hF : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n F : ℝ)) scale) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n H : ℝ)) scale := by
  have herr := (extremal_difference_bigO hExt).trans_isLittleO hscale
  have h := hF.add_isLittleO herr
  have heq : (fun n : ℕ => (extremalNumber n F : ℝ)) +
      (fun n : ℕ => (extremalNumber n H : ℝ) - (extremalNumber n F : ℝ)) =
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    funext n
    dsimp
    ring
  rw [heq] at h
  exact h

/-- Any positive power greater than one dominates the linear scale. -/
theorem linear_isLittleO_rpow {α c : ℝ} (hα : 1 < α) (hc : c ≠ 0) :
    Asymptotics.IsLittleO atTop (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α) := by
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(α - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => c⁻¹ * (n : ℝ) ^ (-(α - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hp.const_mul c⁻¹
  have hratio : (fun n : ℕ => (n : ℝ) / (c * (n : ℝ) ^ α)) =ᶠ[atTop]
      (fun n : ℕ => c⁻¹ * (n : ℝ) ^ (-(α - 1))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hexp : -(α - 1) = 1 - α := by ring
    rw [hexp, Real.rpow_sub hnpos, Real.rpow_one]
    ring
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnz : c * (n : ℝ) ^ α ≠ 0 := mul_ne_zero hc (ne_of_gt (Real.rpow_pos_of_pos hnpos _))
    exact fun h => (hnz h).elim
  · exact hlim.congr' hratio.symm

open scoped Classical in
/-- Any superlinear power law transfers unchanged to a leaf extension. -/
theorem power_equivalent {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H)
    {α c : ℝ} (hα : 1 < α) (hc : c ≠ 0)
    (hF : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n F : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α) :=
  equivalent_of_superlinear_scale hExt _ (linear_isLittleO_rpow hα hc) hF

open scoped Classical in
/-- The full Erdős 713 power-law conclusion transfers from a finite graph to
    a finite leaf extension with at least two edges.  For exponent greater than
    one both parameters are unchanged; for exponent one the linear-limit
    theorem supplies a possibly different positive coefficient. -/
theorem power_law_transfer {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H)
    (he : 2 ≤ H.edgeFinset.card)
    (hF : ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n F : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) := by
  obtain ⟨α, c, hα, hc, hbase⟩ := hF
  by_cases hstrict : 1 < α
  · exact ⟨α, c, hα, hc, power_equivalent hExt hstrict (ne_of_gt hc) hbase⟩
  · have hαone : α = 1 := le_antisymm (le_of_not_gt hstrict) hα.1
    subst α
    have hbaseO : Asymptotics.IsBigO atTop
        (fun n : ℕ => (extremalNumber n F : ℝ)) (fun n : ℕ => (n : ℝ)) := by
      have hb := hbase.isBigO
      simp only [Real.rpow_one] at hb
      exact hb.trans (Asymptotics.isBigO_const_mul_self c (fun n : ℕ => (n : ℝ)) atTop)
    exact Indep713All.linear_power_valid_of_bigO H he (linear_bigO_of_base hExt hbaseO)

open scoped Classical in
/-- In particular it suffices that the original base graph have at least
    two edges, since the extension contains a copy of the base. -/
theorem power_law_transfer_of_base_edges {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    {F : SimpleGraph U} {H : SimpleGraph W} (hExt : LeafExtension F W H)
    (heF : 2 ≤ F.edgeFinset.card)
    (hF : ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n F : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  power_law_transfer hExt (heF.trans hExt.edge_count_le) hF

open scoped Classical in
/-- Every finite leaf extension of C₄ has the same sharp extremal
    equivalent, including arbitrary finite detached forests and isolated
    vertices admitted by the deletion order. -/
theorem c4_equivalent {W : Type u} [Fintype W] {H : SimpleGraph W}
    (hExt : LeafExtension (cycleGraph 4) W H) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  power_equivalent hExt (by norm_num) (by norm_num) C4Complete.cycleGraph_four_equivalent

open scoped Classical in
/-- The exact original existential power-law conclusion holds for every
    finite graph with a C₄ leaf-deletion core. -/
theorem c4_power_law {W : Type u} [Fintype W] {H : SimpleGraph W}
    (hExt : LeafExtension (cycleGraph 4) W H) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num, c4_equivalent hExt⟩

open scoped Classical in
/-- Sharp C₄ asymptotics with a concrete attachment-order hypothesis.  The
    outside vertices can be built in rank order, with at most one edge to the
    core and already-built vertices at each step. -/
theorem c4_equivalent_of_attachment_order {W : Type u} [Fintype W]
    (H : SimpleGraph W) (S : Set W) (e : H.induce S ≃g cycleGraph 4)
    (rank : W → ℕ) (horder : AttachmentOrder H S rank) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  c4_equivalent (LeafExtension.of_attachment_order (cycleGraph 4) H S e rank horder)

open scoped Classical in
/-- The original conclusion, using an explicit C₄ core and attachment order. -/
theorem c4_power_law_of_attachment_order {W : Type u} [Fintype W]
    (H : SimpleGraph W) (S : Set W) (e : H.induce S ≃g cycleGraph 4)
    (rank : W → ℕ) (horder : AttachmentOrder H S rank) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num,
    c4_equivalent_of_attachment_order H S e rank horder⟩

open scoped Classical in
/-- The precise linear sandwich for the usual greatest 2-core. -/
theorem extremal_bounds_of_twoCore {U : Type u} {W : Type v} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (H : SimpleGraph W) (S : Set W)
    (e : H.induce S ≃g F) (hcore : IsTwoCore H S) (n : ℕ) :
    extremalNumber n F ≤ extremalNumber n H ∧
      extremalNumber n H ≤ extremalNumber n F + (Fintype.card W - 2) * n := by
  have hext := LeafExtension.of_twoCore F H S e hcore
  exact ⟨extremal_ge hext n, extremal_le hext n⟩

open scoped Classical in
/-- If the 2-core of a finite graph is C₄, its extremal number is sharply
    asymptotic to `(1/2)n^(3/2)`.  This also permits isolated vertices and
    disconnected forest components. -/
theorem c4_equivalent_of_twoCore {W : Type u} [Fintype W]
    (H : SimpleGraph W) (S : Set W) (e : H.induce S ≃g cycleGraph 4)
    (hcore : IsTwoCore H S) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  c4_equivalent (LeafExtension.of_twoCore (cycleGraph 4) H S e hcore)

open scoped Classical in
/-- The original Erdős 713 conclusion for every finite graph with C₄ as
    its intrinsic 2-core. -/
theorem c4_power_law_of_twoCore {W : Type u} [Fintype W]
    (H : SimpleGraph W) (S : Set W) (e : H.induce S ≃g cycleGraph 4)
    (hcore : IsTwoCore H S) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num, c4_equivalent_of_twoCore H S e hcore⟩

open scoped Classical in
/-- Canonical 2-core formulation, with no separate core-set hypothesis. -/
theorem c4_equivalent_of_canonical_twoCore {W : Type u} [Fintype W]
    (H : SimpleGraph W) (e : H.induce (twoCoreVertices H) ≃g cycleGraph 4) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  c4_equivalent_of_twoCore H (twoCoreVertices H) e (twoCoreVertices_isTwoCore H)

open scoped Classical in
/-- Exact original power-law conclusion for a graph whose canonical 2-core
    is isomorphic to C₄. -/
theorem c4_power_law_of_canonical_twoCore {W : Type u} [Fintype W]
    (H : SimpleGraph W) (e : H.induce (twoCoreVertices H) ≃g cycleGraph 4) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num, c4_equivalent_of_canonical_twoCore H e⟩

open scoped Classical in
/-- The `Fin q` instance has exactly the hypotheses and existential
    conclusion of Erdős 713, plus the explicit C₄ 2-core condition. -/
theorem c4_core_erdos713_instance (q : ℕ) (H : SimpleGraph (Fin q))
    (hcore : Nonempty (H.induce (twoCoreVertices H) ≃g cycleGraph 4))
    (_hb : H.IsBipartite) (_he : 2 ≤ H.edgeFinset.card) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) := by
  obtain ⟨e⟩ := hcore
  exact c4_power_law_of_canonical_twoCore H e

/- ### A concrete family of finite attachments

The next definition supplies, for an arbitrary finite base graph, an explicit
family containing any number of attached trees, detached trees, and isolated
vertices.  An outside vertex `i` chooses at most one parent in the base or
among the earlier outside vertices.  A parent choice `none` makes it the root
of a detached tree; a choice pointing forward is ignored.
-/

/-- A graph built from `F` by attaching vertices in increasing `Fin k` order.
    At an outside vertex, `parent i` is either absent, a core vertex, or an
    earlier outside vertex; forward and self choices produce no edge. -/
def forestAttach {U : Type u} {k : ℕ} (F : SimpleGraph U)
    (parent : Fin k → Option (U ⊕ Fin k)) : SimpleGraph (U ⊕ Fin k) where
  Adj a b := match a, b with
    | .inl u, .inl v => F.Adj u v
    | .inl u, .inr j => parent j = some (.inl u)
    | .inr i, .inl v => parent i = some (.inl v)
    | .inr i, .inr j =>
        (parent i = some (.inr j) ∧ j.val < i.val) ∨
        (parent j = some (.inr i) ∧ i.val < j.val)
  symm := ⟨by
    intro a b h
    cases a with
    | inl u =>
      cases b with
      | inl v => exact h.symm
      | inr j => exact h
    | inr i =>
      cases b with
      | inl v => exact h
      | inr j => exact h.elim Or.inr Or.inl⟩
  loopless := ⟨by
    intro a
    cases a with
    | inl u => exact F.loopless.irrefl u
    | inr i => simp⟩

/-- Put the base vertices first and then the attached vertices in their
    `Fin k` order. -/
noncomputable def forestAttachRank {U : Type u} [Fintype U] {k : ℕ} :
    U ⊕ Fin k → ℕ
  | .inl u => (Fintype.equivFin U u).val
  | .inr i => Fintype.card U + i.val

/-- The displayed rank is an actual finite vertex ordering. -/
theorem forestAttachRank_injective {U : Type u} [Fintype U] {k : ℕ} :
    Function.Injective (@forestAttachRank U _ k) := by
  intro a b h
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      have heq : (Fintype.equivFin U u).val = (Fintype.equivFin U v).val := h
      exact congrArg Sum.inl ((Fintype.equivFin U).injective (Fin.ext heq))
    | inr j =>
      have hlt := (Fintype.equivFin U u).isLt
      change (Fintype.equivFin U u).val = Fintype.card U + j.val at h
      omega
  | inr i =>
    cases b with
    | inl v =>
      have hlt := (Fintype.equivFin U v).isLt
      change Fintype.card U + i.val = (Fintype.equivFin U v).val at h
      omega
    | inr j =>
      change Fintype.card U + i.val = Fintype.card U + j.val at h
      have heq : i.val = j.val := by omega
      exact congrArg Sum.inr (Fin.ext heq)

/-- The core of the explicit construction is isomorphic to the base graph. -/
noncomputable def forestAttachCoreIso {U : Type u} {k : ℕ} (F : SimpleGraph U)
    (parent : Fin k → Option (U ⊕ Fin k)) :
    (forestAttach F parent).induce (Set.range (Sum.inl : U → U ⊕ Fin k)) ≃g F :=
  (show F ≃g (forestAttach F parent).induce (Set.range (Sum.inl : U → U ⊕ Fin k)) from {
    toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective
    map_rel_iff' := by intro a b; rfl }).symm

open scoped Classical in
/-- Every member of the explicit family satisfies the attachment-order
    condition, including `none` choices and disconnected forest components. -/
theorem forestAttach_attachmentOrder {U : Type u} [Fintype U] {k : ℕ}
    (F : SimpleGraph U) (parent : Fin k → Option (U ⊕ Fin k)) :
    AttachmentOrder (forestAttach F parent) (Set.range (Sum.inl : U → U ⊕ Fin k))
      forestAttachRank := by
  classical
  constructor
  · exact forestAttachRank_injective
  · intro a ha b c hab hac hb hc
    cases a with
    | inl u => exact (ha ⟨u, rfl⟩).elim
    | inr i =>
      have hparent (z : U ⊕ Fin k) (hadj : (forestAttach F parent).Adj (.inr i) z)
          (hearly : z ∈ Set.range (Sum.inl : U → U ⊕ Fin k) ∨
            forestAttachRank z < forestAttachRank (Sum.inr i : U ⊕ Fin k)) : parent i = some z := by
        cases z with
        | inl u => exact hadj
        | inr j =>
          have hj : j.val < i.val := by
            rcases hearly with hcore | hlt
            · obtain ⟨u, hu⟩ := hcore
              cases hu
            · change Fintype.card U + j.val < Fintype.card U + i.val at hlt
              omega
          change (parent i = some (.inr j) ∧ j.val < i.val) ∨
            (parent j = some (.inr i) ∧ i.val < j.val) at hadj
          rcases hadj with h | h
          · exact h.1
          · omega
      have hp : some b = some c := (hparent b hab hb).symm.trans (hparent c hac hc)
      exact Option.some.inj hp

open scoped Classical in
/-- A whole finite forest with arbitrary root and parent choices is an actual
    leaf extension of the base graph. -/
theorem forestAttach_isLeafExtension {U : Type u} [Fintype U] {k : ℕ}
    (F : SimpleGraph U) (parent : Fin k → Option (U ⊕ Fin k)) :
    LeafExtension F (U ⊕ Fin k) (forestAttach F parent) :=
  LeafExtension.of_attachment_order F (forestAttach F parent)
    (Set.range (Sum.inl : U → U ⊕ Fin k)) (forestAttachCoreIso F parent)
    forestAttachRank (forestAttach_attachmentOrder F parent)

open scoped Classical in
/-- The explicit parent-list family satisfies the linear sandwich for every
    finite base graph, with constant `|U| + k - 2`. -/
theorem forestAttach_extremal_bounds {U : Type u} [Fintype U] {k : ℕ}
    (F : SimpleGraph U) (parent : Fin k → Option (U ⊕ Fin k)) (n : ℕ) :
    extremalNumber n F ≤ extremalNumber n (forestAttach F parent) ∧
      extremalNumber n (forestAttach F parent) ≤
        extremalNumber n F + (Fintype.card U + k - 2) * n := by
  have hext := forestAttach_isLeafExtension F parent
  constructor
  · exact extremal_ge hext n
  · simpa only [Fintype.card_sum, Fintype.card_fin] using extremal_le hext n

open scoped Classical in
/-- The difference for the concrete family is `O(n)`, uniformly in `n`
    for each fixed base and parent list. -/
theorem forestAttach_extremal_difference_bigO {U : Type u} [Fintype U] {k : ℕ}
    (F : SimpleGraph U) (parent : Fin k → Option (U ⊕ Fin k)) :
    Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n (forestAttach F parent) : ℝ) -
        (extremalNumber n F : ℝ)) (fun n : ℕ => (n : ℝ)) :=
  extremal_difference_bigO (forestAttach_isLeafExtension F parent)

/-- If the base has two neighbors at every vertex, the base part of the
    construction has two neighbors at every vertex as well. -/
theorem forestAttach_base_two_neighbors {U : Type u} {k : ℕ}
    (F : SimpleGraph U) (parent : Fin k → Option (U ⊕ Fin k))
    (hF : HasTwoNeighborsIn F Set.univ) :
    HasTwoNeighborsIn (forestAttach F parent) (Set.range (Sum.inl : U → U ⊕ Fin k)) := by
  intro x hx
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, _, w, _, hvw, huv, huw⟩ := hF u (Set.mem_univ u)
  refine ⟨Sum.inl v, ⟨v, rfl⟩, Sum.inl w, ⟨w, rfl⟩, ?_, huv, huw⟩
  intro h
  exact hvw (Sum.inl.inj h)

open scoped Classical in
/-- For any minimum-degree-two base, the explicit construction has that
    base as its actual greatest 2-core. -/
theorem forestAttach_isTwoCore {U : Type u} [Fintype U] {k : ℕ}
    (F : SimpleGraph U) (parent : Fin k → Option (U ⊕ Fin k))
    (hF : HasTwoNeighborsIn F Set.univ) :
    IsTwoCore (forestAttach F parent) (Set.range (Sum.inl : U → U ⊕ Fin k)) :=
  (forestAttach_attachmentOrder F parent).isTwoCore (forestAttach_base_two_neighbors F parent hF)

/-- Each vertex of the four-cycle has two distinct cycle neighbors. -/
theorem c4_hasTwoNeighbors : HasTwoNeighborsIn (cycleGraph 4) Set.univ := by
  intro x _
  refine ⟨x + 1, Set.mem_univ _, x + 3, Set.mem_univ _, ?_, ?_, ?_⟩ <;>
    fin_cases x <;> decide

open scoped Classical in
/-- The constructed graph's greatest 2-core is exactly its original C₄,
    even when the parent list specifies detached trees or isolated vertices. -/
theorem forestAttach_c4_twoCore {k : ℕ} (parent : Fin k → Option (Fin 4 ⊕ Fin k)) :
    IsTwoCore (forestAttach (cycleGraph 4) parent)
      (Set.range (Sum.inl : Fin 4 → Fin 4 ⊕ Fin k)) :=
  forestAttach_isTwoCore (cycleGraph 4) parent c4_hasTwoNeighbors

/-- The concrete C₄ core is the canonical 2-core, not just a designated
    subgraph of the construction. -/
theorem forestAttach_c4_twoCoreVertices {k : ℕ}
    (parent : Fin k → Option (Fin 4 ⊕ Fin k)) :
    twoCoreVertices (forestAttach (cycleGraph 4) parent) =
      Set.range (Sum.inl : Fin 4 → Fin 4 ⊕ Fin k) :=
  (forestAttach_c4_twoCore parent).eq_twoCoreVertices.symm

/-- The canonical 2-core of the concrete family is isomorphic to C₄. -/
noncomputable def forestAttach_c4_canonicalIso {k : ℕ}
    (parent : Fin k → Option (Fin 4 ⊕ Fin k)) :
    (forestAttach (cycleGraph 4) parent).induce
      (twoCoreVertices (forestAttach (cycleGraph 4) parent)) ≃g cycleGraph 4 := by
  rw [forestAttach_c4_twoCoreVertices parent]
  exact forestAttachCoreIso (cycleGraph 4) parent

open scoped Classical in
/-- C₄ with any finite parent-ordered forest (including isolated vertices and
    detached trees) has the sharp C₄ equivalent. -/
theorem forestAttach_c4_equivalent {k : ℕ}
    (parent : Fin k → Option (Fin 4 ⊕ Fin k)) :
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (forestAttach (cycleGraph 4) parent) : ℝ))
      (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  c4_equivalent (forestAttach_isLeafExtension (cycleGraph 4) parent)

open scoped Classical in
/-- The original existential conclusion for the entire concrete family. -/
theorem forestAttach_c4_power_law {k : ℕ}
    (parent : Fin k → Option (Fin 4 ⊕ Fin k)) :
    ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n (forestAttach (cycleGraph 4) parent) : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) :=
  ⟨3 / 2, 1 / 2, by norm_num, by norm_num, forestAttach_c4_equivalent parent⟩

/- A concrete sanity check: a two-edge tree and another leaf attached to
   C₄, a detached edge, and a detached isolated vertex. -/
private def exampleParents (i : Fin 6) : Option (Fin 4 ⊕ Fin 6) :=
  match i.val with
  | 0 => some (.inl 0)
  | 1 => some (.inr 0)
  | 2 => some (.inl 2)
  | 4 => some (.inr 3)
  | _ => none

example : (forestAttach (cycleGraph 4) exampleParents).Adj
    (.inl 0) (.inr 0) := by simp [forestAttach, exampleParents]
example : (forestAttach (cycleGraph 4) exampleParents).Adj
    (.inr 0) (.inr 1) := by simp [forestAttach, exampleParents]
example : (forestAttach (cycleGraph 4) exampleParents).Adj
    (.inl 2) (.inr 2) := by simp [forestAttach, exampleParents]
example : (forestAttach (cycleGraph 4) exampleParents).Adj
    (.inr 3) (.inr 4) := by simp [forestAttach, exampleParents]
example : (forestAttach (cycleGraph 4) exampleParents).IsIsolated (.inr 5) := by
  intro v
  cases v with
  | inl v => fin_cases v <;> simp [forestAttach, exampleParents]
  | inr v => fin_cases v <;> simp [forestAttach, exampleParents]
example : Nonempty ((forestAttach (cycleGraph 4) exampleParents).induce
    (twoCoreVertices (forestAttach (cycleGraph 4) exampleParents)) ≃g cycleGraph 4) :=
  ⟨forestAttach_c4_canonicalIso exampleParents⟩
example : Asymptotics.IsEquivalent atTop
    (fun n : ℕ => (extremalNumber n (forestAttach (cycleGraph 4) exampleParents) : ℝ))
    (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) :=
  forestAttach_c4_equivalent exampleParents

end LeafExtensions

#print axioms LeafExtensions.LeafExtension.of_attachment_order
#print axioms LeafExtensions.LeafExtension.exists_extending_copy
#print axioms LeafExtensions.free_map_of_card_le
#print axioms LeafExtensions.extremal_le
#print axioms LeafExtensions.extremal_difference_bigO
#print axioms LeafExtensions.LeafExtension.of_twoCore
#print axioms LeafExtensions.c4_equivalent_of_twoCore
#print axioms LeafExtensions.c4_power_law_of_twoCore
#print axioms LeafExtensions.twoCoreVertices_isTwoCore
#print axioms LeafExtensions.AttachmentOrder.isTwoCore
#print axioms LeafExtensions.extremal_bounds_of_attachment_order
#print axioms LeafExtensions.power_equivalent
#print axioms LeafExtensions.c4_core_erdos713_instance
#print axioms LeafExtensions.c4_equivalent_of_canonical_twoCore
#print axioms LeafExtensions.forestAttach_extremal_bounds
#print axioms LeafExtensions.forestAttach_c4_twoCore
#print axioms LeafExtensions.forestAttach_c4_equivalent
#print axioms LeafExtensions.linear_equivalent_of_base_bigO
#print axioms LeafExtensions.power_law_transfer
#print axioms LeafExtensions.power_law_transfer_of_base_edges
