import FormalConjecturesUtil

/-!
# Color-preserving tree copies under asymmetric bipartite degree bounds

Let `cT : T.Coloring Bool` and `cG : G.Coloring Bool` be proper colorings. If every
false-colored host vertex has degree at least the number of true-colored tree
vertices, and every true-colored host vertex has degree at least the number of
false-colored tree vertices, then a copy of the tree can send any chosen root to
any host vertex of the same color, preserving every vertex color.

The main API is `SimpleGraph.IsTree.exists_copy_root_of_bipartite_degree`.
`exists_copy_root_of_color_degree` gives the same result with a single
color-indexed degree hypothesis. A `SimpleGraph.Copy` is an injective graph
homomorphism, not an induced embedding. Both vertex types are arbitrary finite
types, possibly in different universes. The root and its image supply all needed
nonemptiness; the one-vertex tree is included.

The proof deletes a leaf other than the root and counts only already occupied
vertices of the leaf's color. No uniform minimum-degree hypothesis is used.
This is a supporting embedding result, not a proof of the full Erdős–Sós
conjecture from its edge-count hypothesis.
-/

set_option autoImplicit false

universe u v

namespace SimpleGraph

variable {V : Type u} {W : Type v}

/-- In a properly Bool-colored host, only occupied vertices of the opposite
color can block a neighbor of `w`. The function of occupied vertices need not be
injective, and its source need not carry a graph. -/
theorem Coloring.exists_fresh_neighbor_of_color_card_lt_degree
    [Fintype V] [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    (cG : G.Coloring Bool) (c : V → Bool) (f : V → W)
    (hf : ∀ x, cG (f x) = c x) (w : W)
    (hdeg : Fintype.card {x : V // c x = !(cG w)} < G.degree w) :
    ∃ z, G.Adj w z ∧ cG z = !(cG w) ∧ z ∉ Set.range f := by
  classical
  let s : Finset W := Finset.univ.image (fun x : {x : V // c x = !(cG w)} ↦ f x)
  have hcard : s.card < (G.neighborFinset w).card := by
    rw [card_neighborFinset_eq_degree]
    calc
      s.card ≤ Fintype.card {x : V // c x = !(cG w)} := by
        simpa [s] using Finset.card_image_le
          (s := Finset.univ) (f := fun x : {x : V // c x = !(cG w)} ↦ f x)
      _ < G.degree w := hdeg
  obtain ⟨z, hz, hznew⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hadj : G.Adj w z := by simpa using hz
  have hcolor : cG z = !(cG w) := Bool.eq_not_iff.mpr (cG.valid hadj.symm)
  refine ⟨z, hadj, hcolor, ?_⟩
  rintro ⟨x, hx⟩
  have hxc : c x = !(cG w) := by rw [← hf x, hx]; exact hcolor
  exact hznew (Finset.mem_image.mpr ⟨⟨x, hxc⟩, Finset.mem_univ _, hx⟩)

/-- Extend a color-preserving copy across a deleted leaf, keeping all old
images fixed. The degree bound is the size of the opposite color class in the
original graph, not its total order. No tree assumption is needed here. -/
theorem Copy.exists_extend_leaf_of_color_degree
    [Fintype V] [Fintype W] [DecidableEq V]
    {T : SimpleGraph V} {G : SimpleGraph W}
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (cT : T.Coloring Bool) (cG : G.Coloring Bool) {l : V}
    (hleaf : T.degree l = 1) (f : Copy (T.induce {l}ᶜ) G)
    (hf : ∀ x : ({l}ᶜ : Set V), cG (f x) = cT x)
    (hdeg : ∀ w, Fintype.card {x : V // cT x = !(cG w)} ≤ G.degree w) :
    ∃ g : Copy T G, (∀ x : ({l}ᶜ : Set V), g x = f x) ∧
      ∀ x, cG (g x) = cT x := by
  classical
  obtain ⟨p, hlp, hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
  let p' : ({l}ᶜ : Set V) := ⟨p, by simpa using hlp.ne.symm⟩
  have hlcolor : cT l = !(cG (f p')) := by
    apply Bool.eq_not_iff.mpr
    rw [hf p']
    exact cT.valid hlp
  let i : {x : ({l}ᶜ : Set V) // cT x = !(cG (f p'))} →
      {x : V // cT x = !(cG (f p'))} := fun x ↦ ⟨x.val.val, x.property⟩
  have hinj : Function.Injective i := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : {x : V // cT x = !(cG (f p'))} ↦ a.val) hxy
  have hmiss : (⟨l, hlcolor⟩ : {x : V // cT x = !(cG (f p'))}) ∉ Set.range i := by
    rintro ⟨x, hx⟩
    have hxl : (x.val : V) = l := congrArg Subtype.val hx
    have hxne : (x.val : V) ≠ l := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using x.val.property
    exact hxne hxl
  have hsmall : Fintype.card {x : ({l}ᶜ : Set V) // cT x = !(cG (f p'))} <
      Fintype.card {x : V // cT x = !(cG (f p'))} :=
    Fintype.card_lt_of_injective_of_notMem i hinj hmiss
  obtain ⟨z, hz, hzcolor, hznew⟩ := cG.exists_fresh_neighbor_of_color_card_lt_degree
    (fun x : ({l}ᶜ : Set V) ↦ cT x) f hf (f p') (hsmall.trans_le (hdeg _))
  have hzleaf : cG z = cT l := hzcolor.trans hlcolor.symm
  let g : V → W := fun x ↦ if hx : x = l then z else f ⟨x, by simpa using hx⟩
  have gl : g l = z := by simp [g]
  have gold (x : ({l}ᶜ : Set V)) : g x = f x := by
    have hx : (x : V) ≠ l := by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using x.property
    simp [g, hx]
  have gmap : ∀ {x y}, T.Adj x y → G.Adj (g x) (g y) := by
    intro x y hxy
    by_cases hx : x = l
    · subst x
      have hy : y = p := hp y hxy
      subst y
      rw [gl, show g p = f p' from gold p']
      exact hz.symm
    · by_cases hy : y = l
      · subst y
        have hx' : x = p := hp x hxy.symm
        subst x
        rw [gl, show g p = f p' from gold p']
        exact hz
      · let x' : ({l}ᶜ : Set V) := ⟨x, by simpa using hx⟩
        let y' : ({l}ᶜ : Set V) := ⟨y, by simpa using hy⟩
        rw [show g x = f x' from gold x', show g y = f y' from gold y']
        exact f.toHom.map_rel' (show (T.induce {l}ᶜ).Adj x' y' from hxy)
  have ginj : Function.Injective g := by
    intro x y hxy
    by_cases hx : x = l
    · subst x
      by_cases hy : y = l
      · exact hy.symm
      · let y' : ({l}ᶜ : Set V) := ⟨y, by simpa using hy⟩
        have hzf : z = f y' := by rwa [gl, show g y = f y' from gold y'] at hxy
        exact (hznew ⟨y', hzf.symm⟩).elim
    · by_cases hy : y = l
      · subst y
        let x' : ({l}ᶜ : Set V) := ⟨x, by simpa using hx⟩
        have hfz : f x' = z := by rwa [gl, show g x = f x' from gold x'] at hxy
        exact (hznew ⟨x', hfz⟩).elim
      · let x' : ({l}ᶜ : Set V) := ⟨x, by simpa using hx⟩
        let y' : ({l}ᶜ : Set V) := ⟨y, by simpa using hy⟩
        have hff : f x' = f y' := by
          rwa [show g x = f x' from gold x', show g y = f y' from gold y'] at hxy
        exact congrArg Subtype.val (f.injective hff)
  refine ⟨⟨⟨g, gmap⟩, ginj⟩, gold, ?_⟩
  intro x
  change cG (g x) = cT x
  by_cases hx : x = l
  · subst x
    rw [gl]
    exact hzleaf
  · let x' : ({l}ᶜ : Set V) := ⟨x, by simpa using hx⟩
    rw [show g x = f x' from gold x']
    exact hf x'

/-- A finite properly Bool-colored tree embeds color-preservingly in a properly
Bool-colored host when the degree of each host vertex is at least the size of
the opposite tree color class. Any prescribed root maps to any prescribed host
vertex of matching color. -/
theorem IsTree.exists_copy_root_of_color_degree [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (cT : T.Coloring Bool) (cG : G.Coloring Bool)
    (hdeg : ∀ w, Fintype.card {x : V // cT x = !(cG w)} ≤ G.degree w)
    (r : V) (w : W) (hroot : cT r = cG w) :
    ∃ f : Copy T G, f r = w ∧ ∀ x, cG (f x) = cT x := by
  classical
  suffices aux : ∀ (n : ℕ) (U : Type u) [Fintype U] (S : SimpleGraph U)
      (cS : S.Coloring Bool), Fintype.card U = n → S.IsTree →
      (∀ y, Fintype.card {x : U // cS x = !(cG y)} ≤ G.degree y) →
      ∀ r : U, cS r = cG w →
        ∃ f : Copy S G, f r = w ∧ ∀ x, cG (f x) = cS x by
    exact aux _ V T cT rfl hT hdeg r hroot
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ S cS hU hS hd r hr
    rcases subsingleton_or_nontrivial U with hsub | hnon
    · let := hsub
      refine ⟨⟨⟨fun _ ↦ w, ?_⟩, ?_⟩, rfl, ?_⟩
      · intro a b hab
        exact (hab.ne (Subsingleton.elim a b)).elim
      · intro a b _
        exact Subsingleton.elim a b
      · intro x
        exact hr.symm.trans (congrArg cS (Subsingleton.elim r x))
    · let := hnon
      obtain ⟨a, b, hab, ha, hb⟩ := hS.exists_ne_and_degree_eq_one
      have hex : ∃ l, l ≠ r ∧ S.degree l = 1 := by
        by_cases har : a = r
        · exact ⟨b, by simpa [har] using hab.symm, hb⟩
        · exact ⟨a, har, ha⟩
      obtain ⟨l, hlr, hleaf⟩ := hex
      have hS' : (S.induce {l}ᶜ).IsTree :=
        ⟨hS.connected.induce_compl_singleton_of_degree_eq_one hleaf,
          hS.isAcyclic.induce _⟩
      let cS' : (S.induce {l}ᶜ).Coloring Bool :=
        cS.comap (Copy.induce S {l}ᶜ).toHom
      have hsmall : Fintype.card ({l}ᶜ : Set U) < n := by
        rw [← hU]
        exact Fintype.card_subtype_lt (x := l) (by simp)
      have hd' : ∀ y, Fintype.card {x : ({l}ᶜ : Set U) // cS' x = !(cG y)} ≤
          G.degree y := by
        intro y
        calc
          _ ≤ Fintype.card {x : U // cS x = !(cG y)} := by
            apply Fintype.card_le_of_injective
              (fun x : {x : ({l}ᶜ : Set U) // cS' x = !(cG y)} ↦
                (⟨x.val.val, x.property⟩ : {x : U // cS x = !(cG y)}))
            intro x z hxz
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun a : {x : U // cS x = !(cG y)} ↦ a.val) hxz
          _ ≤ G.degree y := hd y
      have hroot' : r ∈ ({l}ᶜ : Set U) := by simpa using hlr.symm
      obtain ⟨f, hf, hfc⟩ :=
        ih _ hsmall _ (S.induce {l}ᶜ) cS' rfl hS' hd' ⟨r, hroot'⟩ hr
      obtain ⟨g, hg, hgc⟩ := f.exists_extend_leaf_of_color_degree cS cG hleaf hfc hd
      exact ⟨g, (hg ⟨r, hroot'⟩).trans hf, hgc⟩

/-- Asymmetric bipartite degree form: false host vertices need as many neighbors
as there are true tree vertices, and true host vertices need as many neighbors
as there are false tree vertices. The resulting copy preserves all colors and
the specified root. -/
theorem IsTree.exists_copy_root_of_bipartite_degree [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (cT : T.Coloring Bool) (cG : G.Coloring Bool)
    (hfalse : ∀ w, cG w = false → Fintype.card {x : V // cT x = true} ≤ G.degree w)
    (htrue : ∀ w, cG w = true → Fintype.card {x : V // cT x = false} ≤ G.degree w)
    (r : V) (w : W) (hroot : cT r = cG w) :
    ∃ f : Copy T G, f r = w ∧ ∀ x, cG (f x) = cT x := by
  apply hT.exists_copy_root_of_color_degree cT cG ?_ r w hroot
  intro y
  cases hy : cG y with
  | false => simpa [hy] using hfalse y hy
  | true => simpa [hy] using htrue y hy

/-- Unrooted color-preserving form, with host nonemptiness explicit. The degree
hypotheses ensure that some host vertex matches the chosen tree root: if an
initial vertex has the wrong color, it has a neighbor of the right color. -/
theorem IsTree.exists_copy_of_bipartite_degree [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (cT : T.Coloring Bool) (cG : G.Coloring Bool)
    (hfalse : ∀ w, cG w = false → Fintype.card {x : V // cT x = true} ≤ G.degree w)
    (htrue : ∀ w, cG w = true → Fintype.card {x : V // cT x = false} ≤ G.degree w) :
    ∃ f : Copy T G, ∀ x, cG (f x) = cT x := by
  have hdeg : ∀ y, Fintype.card {x : V // cT x = !(cG y)} ≤ G.degree y := by
    intro y
    cases hy : cG y with
    | false => simpa [hy] using hfalse y hy
    | true => simpa [hy] using htrue y hy
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨w⟩ := ‹Nonempty W›
  have hmatch : ∃ y, cT r = cG y := by
    by_cases hrw : cT r = cG w
    · exact ⟨w, hrw⟩
    · have hc : cT r = !(cG w) := Bool.eq_not_iff.mpr hrw
      have hpos : 0 < Fintype.card {x : V // cT x = !(cG w)} :=
        Fintype.card_pos_iff.mpr ⟨⟨r, hc⟩⟩
      obtain ⟨z, hz⟩ := (G.degree_pos_iff_exists_adj w).mp (hpos.trans_le (hdeg w))
      exact ⟨z, hc.trans (Bool.eq_not_iff.mpr (cG.valid hz.symm)).symm⟩
  obtain ⟨y, hry⟩ := hmatch
  obtain ⟨f, _, hfc⟩ := hT.exists_copy_root_of_color_degree cT cG hdeg r y hry
  exact ⟨f, hfc⟩

end SimpleGraph

