import Submission.ColorRepair
import Submission.ShortNeighborhood

/-!
# Gluing three-colorings of nested layers into a six-coloring

For a nested sequence `X : ℕ → Set V`, `layer X i` consists of the vertices
whose first membership in the sequence is at index `i`. If edges take `X i`
into `X (i + 1)`, adjacent covered vertices have ranks differing by at most
one. The parity of the rank and a three-coloring of its layer give six colors
on the union. If the union contains the base of every odd closed walk, its
complement is bipartite. No edge joins the two pieces, so the complement can
reuse the same palette.

The main interface is `colorable_six_of_layers`; `colorable_six_of_annuli`
uses `X 0` and the differences `X (i + 1) \ X i` instead. The last two lemmas
specialize the interface and the short-odd-walk exclusion lemma to
`oddLoopNeighborhood`. There are no finiteness assumptions on the vertex
type, and this file is independent of `Submission.Spec`.
-/

namespace Erdos74Aux

open SimpleGraph

universe u

/-- The vertices whose least membership index in `X` is `i`. -/
def layer {V : Type u} (X : ℕ → Set V) (i : ℕ) : Set V :=
  {v | v ∈ X i ∧ ∀ j < i, v ∉ X j}

@[simp] theorem mem_layer_iff {V : Type u} {X : ℕ → Set V} {i : ℕ} {v : V} :
    v ∈ layer X i ↔ v ∈ X i ∧ ∀ j < i, v ∉ X j := Iff.rfl

@[simp] theorem layer_zero {V : Type u} (X : ℕ → Set V) : layer X 0 = X 0 := by
  ext v
  simp [layer]

/-- For nested sets, the minimal-membership layers are the usual annuli. -/
theorem layer_succ {V : Type u} (X : ℕ → Set V) (hmono : Monotone X) (i : ℕ) :
    layer X (i + 1) = X (i + 1) \ X i := by
  ext v
  constructor
  · rintro ⟨hv, hmin⟩
    exact ⟨hv, hmin i (Nat.lt_succ_self i)⟩
  · rintro ⟨hv, hnot⟩
    exact ⟨hv, fun j hj hjv => hnot (hmono (by omega) hjv)⟩

/-- Each layer lies in its corresponding member of the nested sequence. -/
theorem layer_subset {V : Type u} (X : ℕ → Set V) (i : ℕ) : layer X i ⊆ X i :=
  fun _ hv => hv.1

/-- The least membership index of a covered vertex. -/
noncomputable def layerRank {V : Type u} (X : ℕ → Set V) (v : ⋃ i, X i) : ℕ := by
  classical
  exact Nat.find (Set.mem_iUnion.mp v.property)

/-- Every covered vertex belongs to the layer given by its rank. -/
theorem mem_layer_layerRank {V : Type u} (X : ℕ → Set V) (v : ⋃ i, X i) :
    (v : V) ∈ layer X (layerRank X v) := by
  classical
  unfold layerRank layer
  exact ⟨Nat.find_spec (Set.mem_iUnion.mp v.property),
    fun _ hj => Nat.find_min (Set.mem_iUnion.mp v.property) hj⟩

/-- Membership in a nested sequence is equivalent to a bound on the rank. -/
theorem layerRank_le_iff_mem {V : Type u} (X : ℕ → Set V) (hmono : Monotone X)
    (v : ⋃ i, X i) (i : ℕ) : layerRank X v ≤ i ↔ (v : V) ∈ X i := by
  classical
  constructor
  · intro h
    exact hmono h (mem_layer_layerRank X v).1
  · intro hv
    exact Nat.find_min' (Set.mem_iUnion.mp v.property) hv

/-- Adjacent covered vertices have ranks differing by at most one. -/
theorem layerRank_adj {V : Type u} (G : SimpleGraph V) (X : ℕ → Set V)
    (hmono : Monotone X)
    (hstep : ∀ i {v w : V}, G.Adj v w → v ∈ X i → w ∈ X (i + 1))
    {v w : ⋃ i, X i} (hvw : G.Adj v w) :
    layerRank X v ≤ layerRank X w + 1 ∧ layerRank X w ≤ layerRank X v + 1 := by
  constructor
  · apply (layerRank_le_iff_mem X hmono v _).mpr
    exact hstep _ hvw.symm (mem_layer_layerRank X w).1
  · apply (layerRank_le_iff_mem X hmono w _).mpr
    exact hstep _ hvw (mem_layer_layerRank X v).1

/-- Among adjacent covered vertices, equal rank parity forces equal rank. -/
theorem layerRank_eq_of_adj_of_mod_two_eq
    {V : Type u} (G : SimpleGraph V) (X : ℕ → Set V) (hmono : Monotone X)
    (hstep : ∀ i {v w : V}, G.Adj v w → v ∈ X i → w ∈ X (i + 1))
    {v w : ⋃ i, X i} (hvw : G.Adj v w)
    (hparity : layerRank X v % 2 = layerRank X w % 2) :
    layerRank X v = layerRank X w := by
  obtain ⟨hvw', hwv'⟩ := layerRank_adj G X hmono hstep hvw
  omega

/-- The covered part has a coloring by `Fin 2 × Fin 3`, hence six colors. -/
theorem colorable_six_induce_iUnion_of_layers
    {V : Type u} (G : SimpleGraph V) (X : ℕ → Set V) (hmono : Monotone X)
    (hstep : ∀ i {v w : V}, G.Adj v w → v ∈ X i → w ∈ X (i + 1))
    (hcolor : ∀ i, (G.induce (layer X i)).Colorable 3) :
    (G.induce (⋃ i, X i)).Colorable 6 := by
  classical
  let c (i : ℕ) : (G.induce (layer X i)).Coloring (Fin 3) := (hcolor i).some
  -- Extend each layer coloring to `V` so equal ranks can be rewritten without casts.
  let d (i : ℕ) (v : V) : Fin 3 :=
    if hv : v ∈ layer X i then c i ⟨v, hv⟩ else 0
  let C : (G.induce (⋃ i, X i)).Coloring (Fin 2 × Fin 3) := Coloring.mk
    (fun v => (⟨layerRank X v % 2, Nat.mod_lt _ (by decide)⟩,
      d (layerRank X v) v.val))
    (by
      intro v w hvw heq
      have hparity : layerRank X v % 2 = layerRank X w % 2 :=
        congrArg (fun a : Fin 2 × Fin 3 => a.1.val) heq
      have hrank := layerRank_eq_of_adj_of_mod_two_eq G X hmono hstep hvw hparity
      have hw : (w : V) ∈ layer X (layerRank X v) := by
        simpa only [hrank] using mem_layer_layerRank X w
      have hsecond : d (layerRank X v) v.val = d (layerRank X w) w.val :=
        congrArg Prod.snd heq
      rw [← hrank] at hsecond
      apply (c (layerRank X v)).valid
        (v := ⟨v.val, mem_layer_layerRank X v⟩) (w := ⟨w.val, hw⟩)
        (show (G.induce (layer X (layerRank X v))).Adj _ _ from hvw)
      simpa only [d, dif_pos (mem_layer_layerRank X v), dif_pos hw] using hsecond)
  simpa using C.colorable

/-- The union is closed under adjacency. In particular, no edge joins it to
its complement. -/
theorem mem_iUnion_of_adj_mem
    {V : Type u} (G : SimpleGraph V) (X : ℕ → Set V)
    (hstep : ∀ i {v w : V}, G.Adj v w → v ∈ X i → w ∈ X (i + 1))
    {v w : V} (hvw : G.Adj v w) (hv : v ∈ ⋃ i, X i) : w ∈ ⋃ i, X i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
  exact Set.mem_iUnion.mpr ⟨i + 1, hstep i hvw hi⟩

/-- Two induced pieces with no edges between them can reuse one palette. -/
theorem colorable_of_induce_compl_of_adj_closed
    {V : Type u} (G : SimpleGraph V) (S : Set V) {n : ℕ}
    (hclosed : ∀ {v w : V}, G.Adj v w → v ∈ S → w ∈ S)
    (hS : (G.induce S).Colorable n) (hC : (G.induce Sᶜ).Colorable n) :
    G.Colorable n := by
  classical
  obtain ⟨cS⟩ := hS
  obtain ⟨cC⟩ := hC
  refine ⟨Coloring.mk
    (fun v => if hv : v ∈ S then cS ⟨v, hv⟩ else cC ⟨v, hv⟩) ?_⟩
  intro v w hvw
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
  · simpa only [dif_pos hv, dif_pos hw] using
      cS.valid (show (G.induce S).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
  · exact (hw (hclosed hvw hv)).elim
  · exact (hv (hclosed hvw.symm hw)).elim
  · simpa only [dif_neg hv, dif_neg hw] using
      cC.valid (show (G.induce Sᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)

/-- If every odd closed walk has its base in the union, the induced complement
has no odd closed walk and is bipartite. No nesting or adjacency hypothesis
is needed for this part. -/
theorem isBipartite_induce_compl_iUnion_of_odd_closedWalk
    {V : Type u} (G : SimpleGraph V) (X : ℕ → Set V)
    (hcover : ∀ v (p : G.Walk v v), Odd p.length → ∃ i, v ∈ X i) :
    (G.induce ((⋃ i, X i)ᶜ)).IsBipartite := by
  let f : G.induce ((⋃ i, X i)ᶜ) →g G := ⟨Subtype.val, fun h => h⟩
  apply two_colorable_iff_forall_loop_even.mpr
  intro v p
  apply Nat.not_odd_iff_even.mp
  intro hp
  exact v.property (Set.mem_iUnion.mpr
    (hcover v.val (p.map f) (by simpa only [Walk.length_map] using hp)))

/-- Generic six-color gluing theorem for nested layers. Only bases of odd
closed walks need to be covered; uncovered bipartite components reuse colors. -/
theorem colorable_six_of_layers
    {V : Type u} (G : SimpleGraph V) (X : ℕ → Set V) (hmono : Monotone X)
    (hstep : ∀ i {v w : V}, G.Adj v w → v ∈ X i → w ∈ X (i + 1))
    (hcolor : ∀ i, (G.induce (layer X i)).Colorable 3)
    (hcover : ∀ v (p : G.Walk v v), Odd p.length → ∃ i, v ∈ X i) :
    G.Colorable 6 := by
  apply colorable_of_induce_compl_of_adj_closed G (⋃ i, X i)
    (fun hvw hv => mem_iUnion_of_adj_mem G X hstep hvw hv)
  · exact colorable_six_induce_iUnion_of_layers G X hmono hstep hcolor
  · exact Colorable.mono (by decide)
      (isBipartite_induce_compl_iUnion_of_odd_closedWalk G X hcover)

/-- The same gluing theorem with a separate initial core and successor annuli. -/
theorem colorable_six_of_annuli
    {V : Type u} (G : SimpleGraph V) (X : ℕ → Set V) (hmono : Monotone X)
    (hstep : ∀ i {v w : V}, G.Adj v w → v ∈ X i → w ∈ X (i + 1))
    (hzero : (G.induce (X 0)).Colorable 3)
    (hsucc : ∀ i, (G.induce (X (i + 1) \ X i)).Colorable 3)
    (hcover : ∀ v (p : G.Walk v v), Odd p.length → ∃ i, v ∈ X i) :
    G.Colorable 6 := by
  apply colorable_six_of_layers G X hmono hstep _ hcover
  intro i
  cases i with
  | zero =>
      exact (congrArg (fun S : Set V => (G.induce S).Colorable 3) (layer_zero X)).mpr hzero
  | succ i =>
      exact (congrArg (fun S : Set V => (G.induce S).Colorable 3)
        (layer_succ X hmono i)).mpr (hsucc i)

/-- If the base of every odd closed walk of length at most `N` belongs to
`X i`, the next layer has no such walk. This is the odd-girth input used by
the three-color repair lemma. No monotonicity assumption is required. -/
theorem no_short_odd_closedWalk_layer_succ
    {V : Type u} (G : SimpleGraph V) (X : ℕ → Set V) (i N : ℕ)
    (hbase : ∀ v (p : G.Walk v v), p.length ≤ N → Odd p.length → v ∈ X i) :
    ∀ v (p : (G.induce (layer X (i + 1))).Walk v v),
      p.length ≤ N → ¬ Odd p.length := by
  let f : G.induce (layer X (i + 1)) →g G := ⟨Subtype.val, fun h => h⟩
  intro v p hlen hodd
  apply v.property.2 i (Nat.lt_succ_self i)
  exact hbase v.val (p.map f)
    (by simpa only [Walk.length_map] using hlen)
    (by simpa only [Walk.length_map] using hodd)

/-- The generic interface applies to the actual odd-loop neighborhoods with
radius `i` and any monotone, unbounded sequence of loop-length cutoffs. -/
theorem colorable_six_of_oddLoopNeighborhood_layers
    {V : Type u} (G : SimpleGraph V) (L : ℕ → ℕ) (hL : Monotone L)
    (hunbounded : ∀ n, ∃ i, n ≤ L i)
    (hcolor : ∀ i,
      (G.induce (layer (fun j => oddLoopNeighborhood G (L j) j) i)).Colorable 3) :
    G.Colorable 6 := by
  apply colorable_six_of_layers G (fun i => oddLoopNeighborhood G (L i) i)
  · intro i j hij
    exact oddLoopNeighborhood_mono G (hL hij) hij
  · intro i v w hvw hv
    exact mem_oddLoopNeighborhood_of_adj hv (hL (Nat.le_succ i)) hvw
  · exact hcolor
  · intro v p hp
    obtain ⟨i, hi⟩ := hunbounded p.length
    exact ⟨i, mem_oddLoopNeighborhood_of_odd_closedWalk p hp hi⟩

/-- In the neighborhood specialization, the successor layer excludes every
odd closed walk of length at most the previous cutoff. -/
theorem no_short_odd_closedWalk_oddLoopNeighborhood_layer_succ
    {V : Type u} (G : SimpleGraph V) (L : ℕ → ℕ) (i N : ℕ) (hN : N ≤ L i) :
    ∀ v (p : (G.induce
      (layer (fun j => oddLoopNeighborhood G (L j) j) (i + 1))).Walk v v),
      p.length ≤ N → ¬ Odd p.length := by
  apply no_short_odd_closedWalk_layer_succ G
    (fun j => oddLoopNeighborhood G (L j) j) i N
  intro v p hlen hp
  exact mem_oddLoopNeighborhood_of_odd_closedWalk p hp (hlen.trans hN)

end Erdos74Aux
