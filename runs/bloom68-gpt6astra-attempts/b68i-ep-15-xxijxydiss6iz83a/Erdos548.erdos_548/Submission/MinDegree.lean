import FormalConjecturesUtil

/-!
# Tree copies under a minimum-degree hypothesis

A finite tree with at most `d + 1` vertices embeds as a (not necessarily induced)
copy into a graph whose degrees are all at least `d`. Any chosen tree vertex can
be sent to any chosen host vertex. This is a supporting result for Erdős–Sós,
not a proof of the conjecture from its edge-count hypothesis alone.
-/

set_option autoImplicit false

universe u v

namespace SimpleGraph

variable {V : Type u} {W : Type v}

/-- If a forbidden set contains `w` and has size at most the degree of `w`,
then `w` has a neighbor outside that set. The absence of loops is essential. -/
theorem exists_adj_notMem_of_card_le_degree [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (s : Finset W) (w : W) (hw : w ∈ s)
    (hcard : s.card ≤ G.degree w) : ∃ z, G.Adj w z ∧ z ∉ s := by
  classical
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨w, hw⟩
  have hlt : (s.erase w).card < (G.neighborFinset w).card := by
    rw [Finset.card_erase_of_mem hw, card_neighborFinset_eq_degree]
    omega
  obtain ⟨z, hz, hzs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hadj : G.Adj w z := by simpa using hz
  refine ⟨z, hadj, fun hs ↦ hzs ?_⟩
  exact Finset.mem_erase.mpr ⟨hadj.ne.symm, hs⟩

/-- Extend a copy across a deleted leaf, leaving every previously embedded
vertex fixed. The degree bound counts the vertices already embedded. -/
theorem Copy.exists_extend_leaf [Fintype V] [Fintype W] [DecidableEq V]
    {T : SimpleGraph V} {G : SimpleGraph W}
    [DecidableRel T.Adj] [DecidableRel G.Adj] {l : V}
    (hleaf : T.degree l = 1) (f : Copy (T.induce {l}ᶜ) G)
    (hdeg : ∀ w, Fintype.card ({l}ᶜ : Set V) ≤ G.degree w) :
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
      _ ≤ G.degree (f p') := hdeg _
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

/-- A finite tree of order at most `d + 1` has a copy in any graph of minimum
degree at least `d`, with any prescribed root sent to any prescribed vertex.
No separate nonemptiness assumptions are needed because `r` and `w` are given. -/
theorem IsTree.exists_copy_root_of_degree [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) {d : ℕ} (hcard : Fintype.card V ≤ d + 1)
    (hdeg : ∀ x, d ≤ G.degree x) (r : V) (w : W) :
    ∃ f : Copy T G, f r = w := by
  classical
  suffices aux : ∀ (n : ℕ) (U : Type u) [Fintype U] (S : SimpleGraph U),
      Fintype.card U = n → S.IsTree → Fintype.card U ≤ d + 1 →
      ∀ r : U, ∃ f : Copy S G, f r = w by
    exact aux _ V T rfl hT hcard r
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ S hU hS hc r
    rcases subsingleton_or_nontrivial U with hsub | hnon
    · let := hsub
      refine ⟨⟨⟨fun _ ↦ w, ?_⟩, ?_⟩, rfl⟩
      · intro a b hab
        exact (hab.ne (Subsingleton.elim a b)).elim
      · intro a b _
        exact Subsingleton.elim a b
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
      have hsmall : Fintype.card ({l}ᶜ : Set U) < n := by
        rw [← hU]
        exact Fintype.card_subtype_lt (x := l) (by simp)
      have hsize : Fintype.card ({l}ᶜ : Set U) ≤ d := by omega
      have hroot : r ∈ ({l}ᶜ : Set U) := by simpa using hlr.symm
      obtain ⟨f, hf⟩ := ih _ hsmall _ (S.induce {l}ᶜ) rfl hS' (by omega) ⟨r, hroot⟩
      obtain ⟨g, hg⟩ := f.exists_extend_leaf hleaf (fun x ↦ hsize.trans (hdeg x))
      exact ⟨g, (hg ⟨r, hroot⟩).trans hf⟩

/-- The same root-preserving theorem holds for a forest: extend it to a
spanning tree on the same vertex type, then restrict the resulting copy. -/
theorem IsAcyclic.exists_copy_root_of_degree [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsAcyclic) {d : ℕ} (hcard : Fintype.card V ≤ d + 1)
    (hdeg : ∀ x, d ≤ G.degree x) (r : V) (w : W) :
    ∃ f : Copy T G, f r = w := by
  let : Nonempty V := ⟨r⟩
  obtain ⟨S, hTS, _, hS⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
    (H := T) le_top hT
  obtain ⟨f, hf⟩ := hS.exists_copy_root_of_degree hcard hdeg r w
  exact ⟨f.comp (Copy.ofLE T S hTS), hf⟩

/-- An unrooted form, with host nonemptiness made explicit. -/
theorem IsTree.isContained_of_degree [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) {d : ℕ} (hcard : Fintype.card V ≤ d + 1)
    (hdeg : ∀ x, d ≤ G.degree x) : T.IsContained G := by
  obtain ⟨r⟩ := hT.connected.nonempty
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨f, _⟩ := hT.exists_copy_root_of_degree hcard hdeg r w
  exact ⟨f⟩

/-- The forest version also allows an empty target vertex type. -/
theorem IsAcyclic.isContained_of_degree [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsAcyclic) {d : ℕ} (hcard : Fintype.card V ≤ d + 1)
    (hdeg : ∀ x, d ≤ G.degree x) : T.IsContained G := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    let := h
    exact IsContained.of_isEmpty
  | inr h =>
    obtain ⟨r⟩ := h
    obtain ⟨w⟩ := ‹Nonempty W›
    obtain ⟨f, _⟩ := hT.exists_copy_root_of_degree hcard hdeg r w
    exact ⟨f⟩

/-- Root-preserving tree embedding, stated using `minDegree`. -/
theorem IsTree.exists_copy_root_of_minDegree [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) {d : ℕ} (hcard : Fintype.card V ≤ d + 1)
    (hmin : d ≤ G.minDegree) (r : V) (w : W) :
    ∃ f : Copy T G, f r = w :=
  hT.exists_copy_root_of_degree hcard (fun x ↦ hmin.trans (G.minDegree_le_degree x)) r w

/-- Root-preserving forest embedding, stated using `minDegree`. -/
theorem IsAcyclic.exists_copy_root_of_minDegree [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsAcyclic) {d : ℕ} (hcard : Fintype.card V ≤ d + 1)
    (hmin : d ≤ G.minDegree) (r : V) (w : W) :
    ∃ f : Copy T G, f r = w :=
  hT.exists_copy_root_of_degree hcard (fun x ↦ hmin.trans (G.minDegree_le_degree x)) r w

/-- Unrooted tree embedding, stated using `minDegree`. -/
theorem IsTree.isContained_of_minDegree [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) {d : ℕ} (hcard : Fintype.card V ≤ d + 1)
    (hmin : d ≤ G.minDegree) : T.IsContained G :=
  hT.isContained_of_degree hcard (fun x ↦ hmin.trans (G.minDegree_le_degree x))

/-- Unrooted forest embedding, stated using `minDegree`. -/
theorem IsAcyclic.isContained_of_minDegree [Fintype V] [Fintype W] [Nonempty W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsAcyclic) {d : ℕ} (hcard : Fintype.card V ≤ d + 1)
    (hmin : d ≤ G.minDegree) : T.IsContained G :=
  hT.isContained_of_degree hcard (fun x ↦ hmin.trans (G.minDegree_le_degree x))

end SimpleGraph

namespace Erdos548

open scoped Classical in
/-- The exact Erdős 548 containment conclusion with the additional hypothesis
that every degree is at least `k`. The original edge-count hypothesis is retained
for comparison, but is not needed in this stronger minimum-degree setting. -/
theorem erdos_548_of_degree (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (_H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hdeg : ∀ x, k ≤ G.degree x) : T.IsContained G := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact hT.isContained_of_degree (by simp) hdeg

open scoped Classical in
/-- The exact Erdős 548 containment conclusion with the additional hypothesis
`k ≤ G.minDegree`. This does not deduce a minimum-degree bound from the original
edge-count hypothesis and does not prove the full conjecture. -/
theorem erdos_548_of_minDegree (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (_H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hmin : k ≤ G.minDegree) : T.IsContained G := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact hT.isContained_of_minDegree (by simp) hmin

end Erdos548

