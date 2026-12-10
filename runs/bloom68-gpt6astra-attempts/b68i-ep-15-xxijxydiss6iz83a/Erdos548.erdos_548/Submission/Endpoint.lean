import Submission.MinDegree
import Submission.Critical

/-!
# The minimum-degree endpoint for finite tree containment

A tree of order at most `d + 2` embeds in a finite graph if every host degree
is at least `d` and some host degree is at least `d + 1`. The host need not be
connected. Delete a leaf, embed its parent at the high-degree vertex using
the rooted greedy theorem, and extend across the leaf.

This is a supporting lemma only, not the full Erdős–Sós theorem: no assertion
is made that an edge-count hypothesis implies these degree hypotheses.
-/

set_option autoImplicit false

universe u v

namespace SimpleGraph

variable {V : Type u} {W : Type v}

/-- Extend a copy across a leaf using a degree bound only at the image of its
unique parent, rather than at every host vertex. All old images are fixed. -/
theorem Copy.exists_extend_leaf_of_degree_at_parent
    [Fintype V] [Fintype W] [DecidableEq V]
    {T : SimpleGraph V} {G : SimpleGraph W}
    [DecidableRel T.Adj] [DecidableRel G.Adj] {l : V}
    (hleaf : T.degree l = 1) (f : Copy (T.induce {l}ᶜ) G)
    (hdeg : ∀ p : ({l}ᶜ : Set V), T.Adj l p →
      Fintype.card ({l}ᶜ : Set V) ≤ G.degree (f p)) :
    ∃ g : Copy T G, ∀ x : ({l}ᶜ : Set V), g x = f x := by
  classical
  obtain ⟨p, hlp, hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
  let p' : ({l}ᶜ : Set V) := ⟨p, by simpa using hlp.ne.symm⟩
  let s : Finset W := Finset.univ.image f
  have hmem : f p' ∈ s := Finset.mem_image.mpr ⟨p', Finset.mem_univ _, rfl⟩
  have hcard : s.card ≤ G.degree (f p') := by
    calc
      s.card ≤ Fintype.card ({l}ᶜ : Set V) := by
        simpa [s] using Finset.card_image_le (s := Finset.univ) (f := f)
      _ ≤ G.degree (f p') := hdeg p' hlp
  obtain ⟨z, hz, hznew⟩ := exists_adj_notMem_of_card_le_degree s (f p') hmem hcard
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
        exact (hznew (Finset.mem_image.mpr ⟨y', Finset.mem_univ _, hzf.symm⟩)).elim
    · by_cases hy : y = l
      · subst y
        let x' : ({l}ᶜ : Set V) := ⟨x, by simpa using hx⟩
        have hfz : f x' = z := by rwa [gl, show g x = f x' from gold x'] at hxy
        exact (hznew (Finset.mem_image.mpr ⟨x', Finset.mem_univ _, hfz⟩)).elim
      · let x' : ({l}ᶜ : Set V) := ⟨x, by simpa using hx⟩
        let y' : ({l}ᶜ : Set V) := ⟨y, by simpa using hy⟩
        have hff : f x' = f y' := by
          rwa [show g x = f x' from gold x', show g y = f y' from gold y'] at hxy
        exact congrArg Subtype.val (f.injective hff)
  exact ⟨⟨⟨g, gmap⟩, ginj⟩, gold⟩

/-- Endpoint of greedy tree containment: minimum degree `d` together with one
vertex of degree at least `d + 1` suffices for every tree of order at most
`d + 2`. No connectedness assumption on the host is required. -/
theorem IsTree.isContained_of_degree_endpoint [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) {d : ℕ} (hcard : Fintype.card V ≤ d + 2)
    (hdeg : ∀ x, d ≤ G.degree x) (hhigh : ∃ w, d + 1 ≤ G.degree w) :
    T.IsContained G := by
  classical
  obtain ⟨w, hw⟩ := hhigh
  by_cases hsmall : Fintype.card V ≤ d + 1
  · obtain ⟨r⟩ := hT.connected.nonempty
    obtain ⟨f, _⟩ := hT.exists_copy_root_of_degree hsmall hdeg r w
    exact ⟨f⟩
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l, _, _, hleaf, _⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨p, hlp, hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hleaf
    let p' : ({l}ᶜ : Set V) := ⟨p, by simpa using hlp.ne.symm⟩
    have hT' : (T.induce {l}ᶜ).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hleaf,
        hT.isAcyclic.induce _⟩
    have hlt : Fintype.card ({l}ᶜ : Set V) < Fintype.card V :=
      Fintype.card_subtype_lt (x := l) (by simp)
    have hsize : Fintype.card ({l}ᶜ : Set V) ≤ d + 1 := by omega
    obtain ⟨f, hf⟩ := hT'.exists_copy_root_of_degree hsize hdeg p' w
    obtain ⟨g, _⟩ := f.exists_extend_leaf_of_degree_at_parent hleaf (by
      intro q hq
      have hqp : q = p' := Subtype.ext (hp q hq)
      rw [hqp, hf]
      exact hsize.trans hw)
    exact ⟨g⟩

/-- Cardinal form of the endpoint: a finite nontrivial tree embeds when all
host degrees are at least its order minus two and some host degree is at
least its order minus one. -/
theorem IsTree.isContained_of_card_degree_endpoint
    [Fintype V] [Fintype W] [Nontrivial V]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hdeg : ∀ x, Fintype.card V - 2 ≤ G.degree x)
    (hhigh : ∃ w, Fintype.card V - 1 ≤ G.degree w) : T.IsContained G := by
  have htwo : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  apply hT.isContained_of_degree_endpoint (d := Fintype.card V - 2) (by omega) hdeg
  obtain ⟨w, hw⟩ := hhigh
  exact ⟨w, by omega⟩

end SimpleGraph
