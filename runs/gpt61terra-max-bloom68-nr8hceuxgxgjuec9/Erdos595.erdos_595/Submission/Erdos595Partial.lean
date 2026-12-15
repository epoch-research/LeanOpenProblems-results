import Submission.Spec
import Submission.Erdos595Local

/-!
Partial, unconditional results for Erdős 595.

A graph whose vertices admit a coloring by binary sequences with triangle-free
fibres is a countable union of triangle-free spanning graphs.  In particular,
this holds if the graph admits a proper vertex coloring by binary sequences,
or if its vertex type embeds into binary sequences. Countably colorable
neighborhoods also suffice, by the construction in `Erdos595Local`.
-/

open SimpleGraph Set

namespace Erdos595.Partial

universe u
variable {V : Type u}

/-- Keep the edges with both endpoints in the same fibre of `f`. -/
def fiberEdges (G : SimpleGraph V) (f : V → ℕ → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x = f y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- Keep the edges separated by the `n`th coordinate of `f`. -/
def bitCut (G : SimpleGraph V) (f : V → ℕ → Bool) (n : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x n ≠ f y n
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- Every bit cut is bipartite, hence triangle-free. -/
theorem bitCut_cliqueFree (G : SimpleGraph V) (f : V → ℕ → Bool) (n : ℕ) :
    (bitCut G f n).CliqueFree 3 := by
  have C : (bitCut G f n).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x ↦ f x n) (fun h ↦ h.2)
  have hc : (bitCut G f n).Colorable 2 := by
    simpa using C.colorable
  exact hc.cliqueFree (by decide)

/-- If every fibre of `f` has a triangle-free induced subgraph, then `G` is a
countable union of triangle-free graphs. No clique-freeness of `G` is needed. -/
theorem countable_union_of_triangleFree_fibres
    (G : SimpleGraph V) (f : V → ℕ → Bool)
    (htri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      ¬ (f x = f y ∧ f x = f z)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  have hfiber : (fiberEdges G f).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact htri x y z hxy.1 hxz.1 hyz.1 ⟨hxy.2, hxz.2⟩
  let H : ℕ → SimpleGraph V
    | 0 => fiberEdges G f
    | n + 1 => bitCut G f n
  refine ⟨H, ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact hfiber
    | succ n => exact bitCut_cliqueFree G f n
  · apply le_antisymm
    · intro x y hxy
      rw [SimpleGraph.iSup_adj]
      by_cases h : f x = f y
      · exact ⟨0, hxy, h⟩
      · have hw : ∃ n, f x n ≠ f y n := by
          exact Function.ne_iff.mp h
        obtain ⟨n, hn⟩ := hw
        exact ⟨n + 1, hxy, hn⟩
    · apply iSup_le
      intro i
      cases i <;> intro x y hxy <;> exact hxy.1

/-- A proper coloring into the Cantor space is already enough. -/
theorem countable_union_of_cantor_coloring
    (G : SimpleGraph V) (C : G.Coloring (ℕ → Bool)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  apply countable_union_of_triangleFree_fibres G C
  intro x y z hxy _ _ heq
  exact C.valid hxy heq.1

/-- Every graph on a vertex set of cardinality at most continuum is a
countable union of triangle-free graphs. -/
theorem countable_union_of_injection
    (G : SimpleGraph V) (f : V → ℕ → Bool) (hf : Function.Injective f) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  exact countable_union_of_cantor_coloring G
    (SimpleGraph.Coloring.mk f (fun h ↦ fun e ↦ h.ne (hf e)))

/-- Cardinal formulation of the previous result, including arbitrary universes. -/
theorem countable_union_of_card_le_continuum (G : SimpleGraph V)
    (h : Cardinal.mk V ≤ Cardinal.continuum) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  have hc : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  have h' : Cardinal.lift.{0} (Cardinal.mk V) ≤
      Cardinal.lift.{u} (Cardinal.mk (ℕ → Bool)) := by
    simpa only [Cardinal.lift_uzero, hc, Cardinal.lift_continuum] using h
  obtain ⟨e⟩ := Cardinal.lift_mk_le.{0}.mp h'
  exact countable_union_of_injection G e e.injective

/-- Every counterexample has strictly more than continuum many vertices. -/
theorem continuum_lt_card_of_not_countable_union (G : SimpleGraph V)
    (h : ¬ Erdos595.IsCountableUnionOfTriangleFree G) :
    Cardinal.continuum < Cardinal.mk V := by
  exact lt_of_not_ge (fun hc ↦ h (countable_union_of_card_le_continuum G hc))


/-- The property is inherited by spanning subgraphs. -/
theorem countable_union_mono {G H : SimpleGraph V} (hHG : H ≤ G)
    (hG : Erdos595.IsCountableUnionOfTriangleFree G) :
    Erdos595.IsCountableUnionOfTriangleFree H := by
  obtain ⟨K, hfree, hcover⟩ := hG
  refine ⟨fun n ↦ H ⊓ K n, ?_, ?_⟩
  · intro n
    exact (hfree n).anti inf_le_right
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro hxy
      have hxy' : (⨆ n, K n).Adj x y := hcover ▸ hHG hxy
      obtain ⟨n, hn⟩ := SimpleGraph.iSup_adj.mp hxy'
      exact ⟨n, hxy, hn⟩
    · rintro ⟨n, hxy⟩
      exact hxy.1

/-- The graph induced on `S`, with all vertices outside `S` isolated. -/
def inducedEdges (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- A spanning-graph form of the locally countably colorable result: vertices
    outside each neighborhood are isolated. -/
theorem countable_union_of_countably_colorable_neighborhood_edges (G : SimpleGraph V)
    (hloc : ∀ v, Nonempty ((inducedEdges G (G.neighborSet v)).Coloring ℕ)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  apply countable_union_of_countably_colorable_neighborhoods G
  intro v
  obtain ⟨c⟩ := hloc v
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ c x.1) ?_⟩
  intro x y hxy
  exact c.valid ⟨hxy, x.2, y.2⟩

/-- In a `K₄`-free graph that is not a countable union of triangle-free graphs,
    some triangle-free neighborhood is not countably vertex-colorable. -/
theorem exists_triangleFree_neighborhood_not_countably_colorable (G : SimpleGraph V)
    (h4 : G.CliqueFree 4) (hbad : ¬ Erdos595.IsCountableUnionOfTriangleFree G) :
    ∃ v, (G.induce (G.neighborSet v)).CliqueFree 3 ∧
      ¬ Nonempty ((G.induce (G.neighborSet v)).Coloring ℕ) := by
  obtain ⟨v, hv⟩ := exists_neighborhood_not_countably_colorable G hbad
  refine ⟨v, ?_, hv⟩
  apply (G.cliqueFree_induce_iff (G.neighborSet v) 3).2
  have hon : G.CliqueFreeOn Set.univ (3 + 1) := h4.cliqueFreeOn
  simpa using SimpleGraph.CliqueFreeOn.of_succ G hon (Set.mem_univ v)


/-- The edges induced by a single binary-sequence fibre, as a graph on all of `V`. -/
def oneFiber (G : SimpleGraph V) (f : V → ℕ → Bool) (b : ℕ → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x = b ∧ f y = b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- The class of vertex sets inducing graphs with a countable triangle-free
edge cover is closed under a union of at most continuum many vertex sets.
This version uses a binary-sequence code for the members of a partition. -/
theorem countable_union_of_decomposable_fibres
    (G : SimpleGraph V) (f : V → ℕ → Bool)
    (h : ∀ b : ℕ → Bool, Erdos595.IsCountableUnionOfTriangleFree (oneFiber G f b)) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  have h' : ∀ b : ℕ → Bool, ∃ H : ℕ → SimpleGraph V,
      (∀ n, (H n).CliqueFree 3) ∧ oneFiber G f b = ⨆ n, H n := h
  choose H hfree hcover using h'
  have hle (b : ℕ → Bool) (n : ℕ) : H b n ≤ oneFiber G f b := by
    rw [hcover b]
    exact le_iSup (H b) n
  let K (n : ℕ) : SimpleGraph V := ⨆ b, H b n
  have hKfree (n : ℕ) : (K n).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨b, hxy⟩ := SimpleGraph.iSup_adj.mp hxy
    obtain ⟨b', hxz⟩ := SimpleGraph.iSup_adj.mp hxz
    obtain ⟨b'', hyz⟩ := SimpleGraph.iSup_adj.mp hyz
    have hfxy := hle b n hxy
    have hfxz := hle b' n hxz
    have hfyz := hle b'' n hyz
    have eq1 : b = b' := hfxy.2.1.symm.trans hfxz.2.1
    have eq2 : b = b'' := hfxy.2.2.symm.trans hfyz.2.1
    subst b'
    subst b''
    exact hfree b n _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  let J (i : ℕ) : SimpleGraph V :=
    if (Nat.unpair i).1 = 0 then K (Nat.unpair i).2 else bitCut G f (Nat.unpair i).2
  refine ⟨J, ?_, ?_⟩
  · intro i
    dsimp only [J]
    by_cases hi : (Nat.unpair i).1 = 0
    · simp only [hi, if_true]
      exact hKfree _
    · simp only [hi, if_false]
      exact bitCut_cliqueFree G f _
  · ext x y
    rw [SimpleGraph.iSup_adj]
    constructor
    · intro hxy
      by_cases hsame : f x = f y
      · let b := f x
        have hxy' : (oneFiber G f b).Adj x y := ⟨hxy, rfl, hsame.symm⟩
        rw [hcover b, SimpleGraph.iSup_adj] at hxy'
        obtain ⟨n, hn⟩ := hxy'
        refine ⟨Nat.pair 0 n, ?_⟩
        simp only [J, Nat.unpair_pair, if_true]
        exact SimpleGraph.iSup_adj.mpr ⟨b, hn⟩
      · obtain ⟨n, hn⟩ := Function.ne_iff.mp hsame
        refine ⟨Nat.pair 1 n, ?_⟩
        simp only [J, Nat.unpair_pair, one_ne_zero, if_false]
        exact ⟨hxy, hn⟩
    · rintro ⟨i, hi⟩
      dsimp only [J] at hi
      by_cases heq : (Nat.unpair i).1 = 0
      · simp only [heq, if_true] at hi
        obtain ⟨b, hb⟩ := SimpleGraph.iSup_adj.mp hi
        exact (hle b _ hb).1
      · simp only [heq, if_false] at hi
        exact hi.1


/-- A cover of the vertex set by at most continuum many decomposable induced
subgraphs makes the whole graph decomposable. The sets need not be disjoint. -/
theorem countable_union_of_small_vertex_cover {ι : Type*}
    (G : SimpleGraph V) (S : ι → Set V) (encode : ι → ℕ → Bool)
    (hencode : Function.Injective encode)
    (hcover : ∀ x, ∃ i, x ∈ S i)
    (hS : ∀ i, Erdos595.IsCountableUnionOfTriangleFree (inducedEdges G (S i))) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  let select (x : V) : ι := Classical.choose (hcover x)
  have hselect (x : V) : x ∈ S (select x) := Classical.choose_spec (hcover x)
  let f (x : V) := encode (select x)
  apply countable_union_of_decomposable_fibres G f
  intro b
  by_cases hb : ∃ i, encode i = b
  · obtain ⟨i, rfl⟩ := hb
    apply countable_union_mono ?_ (hS i)
    intro x y hxy
    have hx : select x = i := hencode hxy.2.1
    have hy : select y = i := hencode hxy.2.2
    exact ⟨hxy.1, by simpa [hx] using hselect x, by simpa [hy] using hselect y⟩
  · have hbot : oneFiber G f b = ⊥ := by
      ext x y
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hxy
      exact hb ⟨select x, hxy.2.1⟩
    rw [hbot]
    refine ⟨fun _ ↦ ⊥, (fun _ ↦ SimpleGraph.cliqueFree_bot (by decide)), ?_⟩
    simp

/-- If a graph is a counterexample, every binary-sequence partition has a
fibre that is itself a counterexample (with isolated outside vertices). -/
theorem exists_nondecomposable_fibre (G : SimpleGraph V)
    (h : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (f : V → ℕ → Bool) :
    ∃ b, ¬ Erdos595.IsCountableUnionOfTriangleFree (oneFiber G f b) := by
  classical
  by_contra hn
  apply h
  apply countable_union_of_decomposable_fibres G f
  intro b
  by_contra hb
  exact hn ⟨b, hb⟩


/-- For a `K₄`-free graph, a dominating set which embeds into Cantor space is
sufficient: the graph is a countable union of triangle-free subgraphs, even
when its vertex set has arbitrarily large cardinality. -/
theorem countable_union_of_small_dominating_set
    (G : SimpleGraph V) (h4 : G.CliqueFree 4) (D : Set V)
    (code : D → ℕ → Bool) (hcode : Function.Injective code)
    (hdom : ∀ x, x ∈ D ∨ ∃ d : D, G.Adj d x) :
    Erdos595.IsCountableUnionOfTriangleFree G := by
  classical
  have hnei (x : V) (hx : x ∉ D) : ∃ d : D, G.Adj d x := (hdom x).resolve_left hx
  let anchor (x : V) : D :=
    if hx : x ∈ D then ⟨x, hx⟩ else Classical.choose (hnei x hx)
  have ha_mem (x : V) (hx : x ∈ D) : (anchor x : V) = x := by
    simp [anchor, hx]
  have ha_nmem (x : V) (hx : x ∉ D) : G.Adj (anchor x) x := by
    simpa [anchor, hx] using Classical.choose_spec (hnei x hx)
  let f (x : V) : ℕ → Bool
    | 0 => decide (x ∈ D)
    | n + 1 => code (anchor x) n
  apply countable_union_of_triangleFree_fibres G f
  intro x y z hxy hxz hyz ⟨heqxy, heqxz⟩
  have haxy : anchor x = anchor y := hcode (by
    funext n
    exact congrFun heqxy (n + 1))
  have haxz : anchor x = anchor z := hcode (by
    funext n
    exact congrFun heqxz (n + 1))
  by_cases hx : x ∈ D
  · have hy : y ∈ D := by
      have h := congrFun heqxy 0
      simpa [f, hx] using h.symm
    apply hxy.ne
    calc
      x = (anchor x : V) := (ha_mem x hx).symm
      _ = (anchor y : V) := congrArg Subtype.val haxy
      _ = y := ha_mem y hy
  · have hy : y ∉ D := by
      have h := congrFun heqxy 0
      simpa [f, hx] using h.symm
    have hz : z ∉ D := by
      have h := congrFun heqxz 0
      simpa [f, hx] using h.symm
    have hadjx : G.Adj (anchor x) x := ha_nmem x hx
    have hadjy : G.Adj (anchor x) y := by
      rw [haxy]
      exact ha_nmem y hy
    have hadjz : G.Adj (anchor x) z := by
      rw [haxz]
      exact ha_nmem z hz
    have htri' : G.IsNClique 3 {x, y, z} :=
      SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩
    have hfour := htri'.insert (a := (anchor x : V)) (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption)
    exact h4 _ hfour



/-- Every dominating set in a `K₄`-free counterexample has size greater than
continuum. -/
theorem continuum_lt_dominating_card (G : SimpleGraph V) (h4 : G.CliqueFree 4)
    (hn : ¬ Erdos595.IsCountableUnionOfTriangleFree G) (D : Set V)
    (hdom : ∀ x, x ∈ D ∨ ∃ d : D, G.Adj d x) :
    Cardinal.continuum < Cardinal.mk D := by
  apply lt_of_not_ge
  intro hD
  have hc : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  have h' : Cardinal.lift.{0} (Cardinal.mk D) ≤
      Cardinal.lift.{u} (Cardinal.mk (ℕ → Bool)) := by
    simpa only [Cardinal.lift_uzero, hc, Cardinal.lift_continuum] using hD
  obtain ⟨e⟩ := Cardinal.lift_mk_le.{0}.mp h'
  exact hn (countable_union_of_small_dominating_set G h4 D e e.injective hdom)

/-- A graph has a proper vertex coloring by binary sequences iff it is the
countable union of bipartite spanning subgraphs. -/
theorem cantor_coloring_iff_bipartite_cover (G : SimpleGraph V) :
    Nonempty (G.Coloring (ℕ → Bool)) ↔
      ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).Colorable 2) ∧ G = ⨆ n, H n := by
  classical
  constructor
  · rintro ⟨C⟩
    refine ⟨fun n ↦ bitCut G C n, ?_, ?_⟩
    · intro n
      have Cn : (bitCut G C n).Coloring Bool :=
        SimpleGraph.Coloring.mk (fun x ↦ C x n) (fun h ↦ h.2)
      simpa using Cn.colorable
    · ext x y
      rw [SimpleGraph.iSup_adj]
      constructor
      · intro hxy
        have ⟨n, hn⟩ := Function.ne_iff.mp (C.valid hxy)
        exact ⟨n, hxy, hn⟩
      · rintro ⟨n, h⟩
        exact h.1
  · rintro ⟨H, hH, hcover⟩
    let cn : ∀ n, (H n).Coloring (Fin 2) := fun n ↦ Classical.choice (hH n)
    refine ⟨SimpleGraph.Coloring.mk (fun x n ↦ finTwoEquiv (cn n x)) ?_⟩
    intro x y hxy heq
    have hxy' : (⨆ n, H n).Adj x y := hcover ▸ hxy
    obtain ⟨n, hn⟩ := SimpleGraph.iSup_adj.mp hxy'
    have hc := congrFun heq n
    exact (cn n).valid hn (finTwoEquiv.injective hc)

/-- An unordered-pair coloring has no monochromatic triangle of `G`. -/
def NoMonochromaticTriangle (G : SimpleGraph V) (c : Sym2 V → ℕ) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    ¬ (c s(x, y) = c s(x, z) ∧ c s(x, y) = c s(y, z))

/-- The color-`i` edges of `G`. -/
def edgeColorClass (G : SimpleGraph V) (c : Sym2 V → ℕ) (i : ℕ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c s(x, y) = i
  symm := ⟨fun x y h ↦ ⟨h.1.symm, by
    rw [show s(y, x) = s(x, y) from Sym2.eq_swap]
    exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

/-- A triangle-free cover is equivalent to an edge labeling with no
monochromatic triangle; overlap in the original cover causes no issue. -/
theorem countable_union_iff_edge_labeling (G : SimpleGraph V) :
    Erdos595.IsCountableUnionOfTriangleFree G ↔
      ∃ c : Sym2 V → ℕ, NoMonochromaticTriangle G c := by
  classical
  constructor
  · rintro ⟨H, hfree, hcover⟩
    have hmem (e : Sym2 V) (he : e ∈ G.edgeSet) :
        ∃ n, e ∈ (H n).edgeSet := by
      have he' : e ∈ (⨆ n, H n).edgeSet := hcover ▸ he
      simpa only [SimpleGraph.edgeSet_iSup, Set.mem_iUnion] using he'
    let color (e : Sym2 V) : ℕ :=
      if he : e ∈ G.edgeSet then Nat.find (hmem e he) else 0
    have hcolor (e : Sym2 V) (he : e ∈ G.edgeSet) :
        e ∈ (H (color e)).edgeSet := by
      dsimp [color]
      rw [dif_pos he]
      exact Nat.find_spec (hmem e he)
    refine ⟨color, ?_⟩
    intro x y z hxy hxz hyz ⟨heq1, heq2⟩
    have hxy' := hcolor s(x, y) hxy
    have hxz' := hcolor s(x, z) hxz
    have hyz' := hcolor s(y, z) hyz
    rw [← heq1] at hxz'
    rw [← heq2] at hyz'
    exact hfree _ _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy', hxz', hyz'⟩)
  · rintro ⟨c, hc⟩
    refine ⟨edgeColorClass G c, ?_, ?_⟩
    · intro i s hs
      obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact hc x y z hxy.1 hxz.1 hyz.1
        ⟨hxy.2.trans hxz.2.symm, hxy.2.trans hyz.2.symm⟩
    · ext x y
      rw [SimpleGraph.iSup_adj]
      constructor
      · intro hxy
        exact ⟨c s(x, y), hxy, rfl⟩
      · rintro ⟨i, hxy⟩
        exact hxy.1

/-- A countable triangle-free cover can always be refined to a disjoint
countable triangle-free edge partition. -/
theorem countable_union_iff_edge_partition (G : SimpleGraph V) :
    Erdos595.IsCountableUnionOfTriangleFree G ↔
      ∃ H : ℕ → SimpleGraph V,
        G.IsEdgeColouring H ∧ ∀ i, (H i).CliqueFree 3 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (countable_union_iff_edge_labeling G).mp h
    let H := edgeColorClass G c
    refine ⟨H, ⟨?_, ?_⟩, ?_⟩
    · ext x y
      rw [SimpleGraph.iSup_adj]
      constructor
      · intro hxy
        exact ⟨c s(x, y), hxy, rfl⟩
      · rintro ⟨i, hxy⟩
        exact hxy.1
    · intro i j hij
      rw [SimpleGraph.disjoint_left]
      intro x y hi hj
      exact hij (hi.2.symm.trans hj.2)
    · intro i s hs
      classical
      obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      exact hc x y z hxy.1 hxz.1 hyz.1
        ⟨hxy.2.trans hxz.2.symm, hxy.2.trans hyz.2.symm⟩
  · rintro ⟨H, ⟨hcover, _⟩, hfree⟩
    exact ⟨H, hfree, hcover⟩

#print axioms countable_union_of_countably_colorable_neighborhoods
#print axioms exists_neighborhood_not_countably_colorable
#print axioms countable_union_of_countably_colorable_neighborhood_edges
#print axioms exists_triangleFree_neighborhood_not_countably_colorable
#print axioms bitCut_cliqueFree
#print axioms countable_union_of_triangleFree_fibres
#print axioms countable_union_of_cantor_coloring
#print axioms countable_union_of_injection
#print axioms countable_union_of_card_le_continuum
#print axioms continuum_lt_card_of_not_countable_union
#print axioms countable_union_mono
#print axioms countable_union_of_decomposable_fibres
#print axioms countable_union_of_small_vertex_cover
#print axioms exists_nondecomposable_fibre
#print axioms countable_union_of_small_dominating_set
#print axioms continuum_lt_dominating_card
#print axioms cantor_coloring_iff_bipartite_cover
#print axioms countable_union_iff_edge_labeling
#print axioms countable_union_iff_edge_partition

end Erdos595.Partial
