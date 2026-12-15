import FormalConjecturesUtil

/-!
# An additive gap for diagonal Ramsey numbers

We construct a two-coloured complete graph by adjoining two `n`-vertex
parts to a critical colouring for `R(n)`.  This proves an additive gap;
it does not settle the multiplicative question in Erdős problem 812.

Red is represented by adjacency in a simple graph, and blue by adjacency
in its complement.  The new vertex type is the disjoint union of the old
vertices, a part `A`, and a part `B`.
-/

open Combinatorics

namespace Erdos812Gap

/-- The diagonal two-colour Ramsey number. -/
noncomputable def R (n : ℕ) : ℕ := Combinatorics.hypergraphRamsey 2 n

/-- The old part, followed by two new parts `A` and `B`. -/
abbrev Vertices (m n : ℕ) := Fin m ⊕ (Fin n ⊕ Fin n)

/-- The red graph of the construction.  `A` is blue, `B` is red, old--`A`
edges are red, old--`B` edges are blue, and the red `A`--`B` edges form
exactly the matching of equal labels. -/
def extension {m n : ℕ} (G : SimpleGraph (Fin m)) : SimpleGraph (Vertices m n) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl _, .inr (.inl _) => True
    | .inl _, .inr (.inr _) => False
    | .inr (.inl _), .inl _ => True
    | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inl a), .inr (.inr b) => a = b
    | .inr (.inr _), .inl _ => False
    | .inr (.inr b), .inr (.inl a) => a = b
    | .inr (.inr b), .inr (.inr c) => b ≠ c
  symm := ⟨by
    rintro (x | (a | b)) (y | (c | d)) h <;>
      simp_all [SimpleGraph.adj_comm, eq_comm]⟩
  loopless := ⟨by
    rintro (x | (a | b)) <;> simp⟩

/-- The old-part slice of a red clique is a clique in the old graph. -/
lemma old_slice_red {m n : ℕ} (G : SimpleGraph (Fin m))
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G).IsClique S) :
    G.IsClique S.toLeft := by
  intro x hx y hy hxy
  exact hS (by simpa using hx) (by simpa using hy) (by simpa using hxy)

/-- The old-part slice of a blue clique is a clique in the old complement. -/
lemma old_slice_blue {m n : ℕ} (G : SimpleGraph (Fin m))
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G)ᶜ.IsClique S) :
    Gᶜ.IsClique S.toLeft := by
  intro x hx y hy hxy
  have h := hS (by simpa using hx) (by simpa using hy) (by simpa using hxy)
  simpa [SimpleGraph.compl_adj, extension] using h

/-- In a graph with no `k`-clique, every clique has size strictly below `k`. -/
lemma clique_card_lt {α : Type*} (G : SimpleGraph α) {k : ℕ}
    (hfree : G.CliqueFree k) {S : Finset α} (hS : G.IsClique S) : S.card < k := by
  by_contra h
  have hk : k ≤ S.card := by omega
  obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq hk
  exact hfree T ⟨hS.subset (by exact_mod_cast hTS), hcard⟩

/-- The size of a vertex set is the sum of the sizes of its three slices. -/
lemma card_slices {m n : ℕ} (S : Finset (Vertices m n)) :
    S.toLeft.card + S.toRight.toLeft.card + S.toRight.toRight.card = S.card := by
  have h₁ := Finset.card_toLeft_add_card_toRight (u := S)
  have h₂ := Finset.card_toLeft_add_card_toRight (u := S.toRight)
  omega

/-- A red clique contains at most one vertex of the blue part `A`. -/
lemma red_A_card_le_one {m n : ℕ} (G : SimpleGraph (Fin m))
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G).IsClique S) :
    S.toRight.toLeft.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hab
  have ha' : (Sum.inr (Sum.inl a) : Vertices m n) ∈ S := by simpa using ha
  have hb' : (Sum.inr (Sum.inl b) : Vertices m n) ∈ S := by simpa using hb
  have hne : (Sum.inr (Sum.inl a) : Vertices m n) ≠ Sum.inr (Sum.inl b) := by
    simpa using hab
  have h := hS ha' hb' hne
  change False at h
  exact h

/-- Red cliques cannot meet both the old part and `B`. -/
lemma red_B_empty_of_old {m n : ℕ} (G : SimpleGraph (Fin m))
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G).IsClique S)
    (hO : S.toLeft.Nonempty) : S.toRight.toRight = ∅ := by
  obtain ⟨x, hx⟩ := hO
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b hb
  have hx' : (Sum.inl x : Vertices m n) ∈ S := by simpa using hx
  have hb' : (Sum.inr (Sum.inr b) : Vertices m n) ∈ S := by simpa using hb
  have h := hS hx' hb' (by simp)
  change False at h
  exact h

/-- A red clique meeting `A` has at most one vertex in `B`, because only
matching pairs across the two parts are red. -/
lemma red_B_card_le_one_of_A {m n : ℕ} (G : SimpleGraph (Fin m))
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G).IsClique S)
    {a : Fin n} (ha : a ∈ S.toRight.toLeft) : S.toRight.toRight.card ≤ 1 := by
  have ha' : (Sum.inr (Sum.inl a) : Vertices m n) ∈ S := by simpa using ha
  have hmatch : ∀ b ∈ S.toRight.toRight, a = b := by
    intro b hb
    have hb' : (Sum.inr (Sum.inr b) : Vertices m n) ∈ S := by simpa using hb
    have h := hS ha' hb' (by simp)
    exact h
  apply Finset.card_le_one.mpr
  intro b hb c hc
  exact (hmatch b hb).symm.trans (hmatch c hc)

/-- A blue clique contains at most one vertex of the red part `B`. -/
lemma blue_B_card_le_one {m n : ℕ} (G : SimpleGraph (Fin m))
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G)ᶜ.IsClique S) :
    S.toRight.toRight.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb c hc
  by_contra hbc
  have hb' : (Sum.inr (Sum.inr b) : Vertices m n) ∈ S := by simpa using hb
  have hc' : (Sum.inr (Sum.inr c) : Vertices m n) ∈ S := by simpa using hc
  have hne : (Sum.inr (Sum.inr b) : Vertices m n) ≠ Sum.inr (Sum.inr c) := by
    simpa using hbc
  have h := hS hb' hc' hne
  simp [SimpleGraph.compl_adj, extension, hbc] at h

/-- Blue cliques cannot meet both the old part and `A`. -/
lemma blue_A_empty_of_old {m n : ℕ} (G : SimpleGraph (Fin m))
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G)ᶜ.IsClique S)
    (hO : S.toLeft.Nonempty) : S.toRight.toLeft = ∅ := by
  obtain ⟨x, hx⟩ := hO
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hx' : (Sum.inl x : Vertices m n) ∈ S := by simpa using hx
  have ha' : (Sum.inr (Sum.inl a) : Vertices m n) ∈ S := by simpa using ha
  have h := hS hx' ha' (by simp)
  simp [SimpleGraph.compl_adj, extension] at h

/-- A blue clique meeting `B` omits the matching vertex from `A`. -/
lemma blue_A_card_lt_of_B {m n : ℕ} (G : SimpleGraph (Fin m))
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G)ᶜ.IsClique S)
    {b : Fin n} (hb : b ∈ S.toRight.toRight) : S.toRight.toLeft.card < n := by
  have hb' : (Sum.inr (Sum.inr b) : Vertices m n) ∈ S := by simpa using hb
  have hnot : b ∉ S.toRight.toLeft := by
    intro ha
    have ha' : (Sum.inr (Sum.inl b) : Vertices m n) ∈ S := by simpa using ha
    have h := hS ha' hb' (by simp)
    simp [SimpleGraph.compl_adj, extension] at h
  have hss : S.toRight.toLeft ⊂ Finset.univ := by
    apply Finset.ssubset_univ_iff.mpr
    intro heq
    apply hnot
    rw [heq]
    exact Finset.mem_univ b
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss

/-- Every red clique in the enlarged graph has at most `n` vertices. -/
theorem extension_red_clique_card_le {m n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin m)) (hfree : G.CliqueFree n)
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G).IsClique S) :
    S.card ≤ n := by
  have hO := clique_card_lt G hfree (old_slice_red G hS)
  have hA := red_A_card_le_one G hS
  have hB : S.toRight.toRight.card ≤ n := by
    simpa using Finset.card_le_univ S.toRight.toRight
  have hsum := card_slices S
  by_cases hOld : S.toLeft.Nonempty
  · have hB0 : S.toRight.toRight.card = 0 := by
      rw [red_B_empty_of_old G hS hOld]
      simp
    omega
  · have hO0 : S.toLeft.card = 0 := by
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hOld)
    by_cases hAne : S.toRight.toLeft.Nonempty
    · obtain ⟨a, ha⟩ := hAne
      have hB1 := red_B_card_le_one_of_A G hS ha
      omega
    · have hA0 : S.toRight.toLeft.card = 0 := by
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAne)
      omega

/-- Every blue clique in the enlarged graph has at most `n` vertices. -/
theorem extension_blue_clique_card_le {m n : ℕ}
    (G : SimpleGraph (Fin m)) (hfree : Gᶜ.CliqueFree n)
    {S : Finset (Vertices m n)} (hS : (extension (n := n) G)ᶜ.IsClique S) :
    S.card ≤ n := by
  have hO := clique_card_lt Gᶜ hfree (old_slice_blue G hS)
  have hB := blue_B_card_le_one G hS
  have hA : S.toRight.toLeft.card ≤ n := by
    simpa using Finset.card_le_univ S.toRight.toLeft
  have hsum := card_slices S
  by_cases hOld : S.toLeft.Nonempty
  · have hA0 : S.toRight.toLeft.card = 0 := by
      rw [blue_A_empty_of_old G hS hOld]
      simp
    omega
  · have hO0 : S.toLeft.card = 0 := by
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hOld)
    by_cases hBne : S.toRight.toRight.Nonempty
    · obtain ⟨b, hb⟩ := hBne
      have hAlt := blue_A_card_lt_of_B G hS hb
      omega
    · have hB0 : S.toRight.toRight.card = 0 := by
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hBne)
      omega

/-- The construction turns a two-colour `n`-clique-free graph into a
 two-colour `(n+1)`-clique-free graph. -/
theorem extension_cliqueFree {m n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin m)) (hred : G.CliqueFree n) (hblue : Gᶜ.CliqueFree n) :
    (extension (n := n) G).CliqueFree (n + 1) ∧
      (extension (n := n) G)ᶜ.CliqueFree (n + 1) := by
  constructor
  · intro S hS
    have h := extension_red_clique_card_le hn G hred hS.isClique
    have hcard := hS.card_eq
    omega
  · intro S hS
    have h := extension_blue_clique_card_le G hblue hS.isClique
    have hcard := hS.card_eq
    omega

/- ## Connecting graphs with the subset-colouring Ramsey definition -/

/-- The rank-two property appearing in the definition of `R`. -/
def Good (n m : ℕ) : Prop :=
  ∀ c : Finset (Fin m) → Bool,
    ∃ S : Finset (Fin m), S.card = n ∧ ∃ color : Bool,
      ∀ e : Finset (Fin m), e ⊆ S → e.card = 2 → c e = color

/-- The binomial Ramsey bound supplies an element of the defining set of `R`. -/
lemma good_at_choose (n : ℕ) : Good n (Nat.choose (n + n) n) := by
  let N := Nat.choose (n + n) n
  have hprop : Diagonal.HasRamseyProperty N n n :=
    Diagonal.hasRamseyProperty_choose n n
  intro c
  have hV : N ≤ (Finset.univ : Finset (Fin N)).card := by simp
  rcases hprop c Finset.univ hV with ⟨S, _, hcard, hmono⟩ | ⟨S, _, hcard, hmono⟩
  · exact ⟨S, hcard, false, hmono⟩
  · exact ⟨S, hcard, true, hmono⟩

lemma good_nonempty (n : ℕ) : {m | Good n m}.Nonempty :=
  ⟨Nat.choose (n + n) n, good_at_choose n⟩

/-- The Ramsey infimum is attained, since the defining set is nonempty. -/
lemma good_at_ramsey (n : ℕ) : Good n (R n) := by
  change sInf {m | Good n m} ∈ {m | Good n m}
  exact Nat.sInf_mem (good_nonempty n)

lemma ramsey_lower (n : ℕ) : n ≤ R n :=
  le_hypergraphRamsey 2 n (good_nonempty n)

lemma ramsey_le_of_good {n m : ℕ} (h : Good n m) : R n ≤ m := by
  change sInf {k | Good n k} ≤ m
  exact Nat.sInf_le h

/-- Adding vertices preserves the Ramsey property. -/
lemma good_mono_vertices {n m M : ℕ} (hmM : m ≤ M) (h : Good n m) : Good n M := by
  intro c
  let f : Fin m ↪ Fin M := ⟨Fin.castLE hmM, Fin.castLE_injective hmM⟩
  let c' : Finset (Fin m) → Bool := fun e => c (e.map f)
  obtain ⟨S, hcard, color, hmono⟩ := h c'
  refine ⟨S.map f, by simpa using hcard, color, ?_⟩
  intro e he hecard
  obtain ⟨e', he'S, heq⟩ := Finset.subset_map_iff.mp he
  have he'card : e'.card = 2 := by simpa [heq] using hecard
  have hcol := hmono e' he'S he'card
  simpa [c', heq] using hcol

/-- `R n` is precisely the first number of vertices with the Ramsey property. -/
lemma good_iff_ramsey_le (n m : ℕ) : Good n m ↔ R n ≤ m := by
  constructor
  · exact ramsey_le_of_good
  · intro h
    exact good_mono_vertices h (good_at_ramsey n)

/-- Regard the `true` pairs of a subset colouring as the red edges of a graph. -/
def colorGraph {m : ℕ} (c : Finset (Fin m) → Bool) : SimpleGraph (Fin m) where
  Adj x y := x ≠ y ∧ c {x, y} = true
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa [Finset.pair_comm] using h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Encode graph adjacency as a colouring of finite subsets.  Values on
non-pairs are immaterial. -/
noncomputable def graphColor {m : ℕ} (G : SimpleGraph (Fin m))
    (e : Finset (Fin m)) : Bool := by
  classical
  exact decide (∃ x y, e = {x, y} ∧ G.Adj x y)

lemma graphColor_pair {m : ℕ} (G : SimpleGraph (Fin m)) (x y : Fin m) :
    graphColor G {x, y} = true ↔ G.Adj x y := by
  classical
  simp only [graphColor, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hpair, hab⟩
    have hset : ({x, y} : Set (Fin m)) = {a, b} := by
      have h := congrArg (fun (t : Finset (Fin m)) => (t : Set (Fin m))) hpair
      simpa using h
    rcases Set.pair_eq_pair_iff.mp hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  · intro hxy
    exact ⟨x, y, rfl, hxy⟩

lemma colorGraph_graphColor {m : ℕ} (G : SimpleGraph (Fin m)) :
    colorGraph (graphColor G) = G := by
  ext x y
  change (x ≠ y ∧ graphColor G {x, y} = true) ↔ G.Adj x y
  rw [graphColor_pair]
  exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩

lemma mono_true_iff_clique {m : ℕ} (c : Finset (Fin m) → Bool) (S : Finset (Fin m)) :
    (∀ e ⊆ S, e.card = 2 → c e = true) ↔ (colorGraph c).IsClique S := by
  constructor
  · intro h x hx y hy hxy
    refine ⟨hxy, h {x, y} ?_ (Finset.card_pair hxy)⟩
    exact Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  · intro h e he he2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
    exact (h (he (by simp)) (he (by simp)) hxy).2

lemma mono_false_iff_clique_compl {m : ℕ} (c : Finset (Fin m) → Bool)
    (S : Finset (Fin m)) :
    (∀ e ⊆ S, e.card = 2 → c e = false) ↔ (colorGraph c)ᶜ.IsClique S := by
  constructor
  · intro h x hx y hy hxy
    have hc : c {x, y} = false := h {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simp [SimpleGraph.compl_adj, colorGraph, hxy, hc]
  · intro h e he he2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he2
    have hh := h (he (by simp)) (he (by simp)) hxy
    simpa [SimpleGraph.compl_adj, colorGraph, hxy] using hh

/-- A failed Ramsey property gives a graph with no `n`-clique in either colour. -/
lemma exists_critical_graph {n m : ℕ} (hbad : ¬ Good n m) :
    ∃ G : SimpleGraph (Fin m), G.CliqueFree n ∧ Gᶜ.CliqueFree n := by
  classical
  have hc : ∃ c : Finset (Fin m) → Bool, ¬ ∃ S : Finset (Fin m),
      S.card = n ∧ ∃ color : Bool,
        ∀ e : Finset (Fin m), e ⊆ S → e.card = 2 → c e = color := by
    simpa only [Good, not_forall] using hbad
  obtain ⟨c, hc⟩ := hc
  refine ⟨colorGraph c, ?_, ?_⟩
  · intro S hS
    apply hc
    exact ⟨S, hS.card_eq, true, (mono_true_iff_clique c S).mpr hS.isClique⟩
  · intro S hS
    apply hc
    exact ⟨S, hS.card_eq, false, (mono_false_iff_clique_compl c S).mpr hS.isClique⟩

/-- Conversely, a graph free of `n`-cliques in both colours is a failed
Ramsey colouring. -/
lemma not_good_of_cliqueFree {n m : ℕ} (G : SimpleGraph (Fin m))
    (hred : G.CliqueFree n) (hblue : Gᶜ.CliqueFree n) : ¬ Good n m := by
  intro hgood
  obtain ⟨S, hcard, color, hmono⟩ := hgood (graphColor G)
  cases color with
  | false =>
    apply hblue S
    refine ⟨?_, hcard⟩
    have hc := (mono_false_iff_clique_compl (graphColor G) S).mp hmono
    simpa only [colorGraph_graphColor] using hc
  | true =>
    apply hred S
    refine ⟨?_, hcard⟩
    have hc := (mono_true_iff_clique (graphColor G) S).mp hmono
    simpa only [colorGraph_graphColor] using hc

/-- In particular there is an `n`-free two-colour graph on exactly `R n - 1`
vertices, for positive `n`. -/
lemma critical_graph_at_ramsey {n : ℕ} (hn : 0 < n) :
    ∃ G : SimpleGraph (Fin (R n - 1)), G.CliqueFree n ∧ Gᶜ.CliqueFree n := by
  apply exists_critical_graph
  intro hgood
  have hle := ramsey_le_of_good hgood
  have hR := ramsey_lower n
  omega

/- ## Transporting the construction to the `Fin` vertex type -/

/-- Enumerate the three disjoint parts by consecutive finite indices. -/
def verticesEquiv (m n : ℕ) : Vertices m n ≃ Fin (m + (n + n)) :=
  (Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv).trans finSumFinEquiv

/-- The same enlarged graph, with its vertices enumerated by `Fin`. -/
def finExtension {m n : ℕ} (G : SimpleGraph (Fin m)) :
    SimpleGraph (Fin (m + (n + n))) :=
  (extension (n := n) G).comap (verticesEquiv m n).symm

lemma finExtension_compl {m n : ℕ} (G : SimpleGraph (Fin m)) :
    (finExtension (n := n) G)ᶜ =
      (extension (n := n) G)ᶜ.comap (verticesEquiv m n).symm := by
  ext x y
  simp only [finExtension, SimpleGraph.compl_adj, SimpleGraph.comap_adj]
  rw [(verticesEquiv m n).symm.injective.ne_iff]

/-- Enumerating the enlarged graph preserves the two clique-free properties. -/
theorem finExtension_cliqueFree {m n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin m)) (hred : G.CliqueFree n) (hblue : Gᶜ.CliqueFree n) :
    (finExtension (n := n) G).CliqueFree (n + 1) ∧
      (finExtension (n := n) G)ᶜ.CliqueFree (n + 1) := by
  let f : Fin (m + (n + n)) ↪ Vertices m n := (verticesEquiv m n).symm.toEmbedding
  obtain ⟨hr, hb⟩ := extension_cliqueFree hn G hred hblue
  have hr' : ((extension (n := n) G).comap f).CliqueFree (n + 1) :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f _).isContained hr
  have hb' : ((extension (n := n) G)ᶜ.comap f).CliqueFree (n + 1) :=
    SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.comap f _).isContained hb
  constructor
  · exact hr'
  · rw [finExtension_compl]
    exact hb'

/-- Extending a critical graph gives a graph on exactly `R n - 1 + 2*n`
vertices with no monochromatic `(n+1)`-clique. -/
theorem critical_extension_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ H : SimpleGraph (Fin (R n - 1 + 2 * n)),
      H.CliqueFree (n + 1) ∧ Hᶜ.CliqueFree (n + 1) := by
  obtain ⟨G, hred, hblue⟩ := critical_graph_at_ramsey (n := n) (by omega)
  have h := finExtension_cliqueFree hn G hred hblue
  rw [two_mul]
  exact ⟨finExtension (n := n) G, h⟩

/-- A failed `n`-Ramsey colouring on `m` vertices extends to a failed
`(n+1)`-Ramsey colouring on `m + 2*n` vertices. -/
theorem not_good_extension {m n : ℕ} (hn : 2 ≤ n) (hbad : ¬ Good n m) :
    ¬ Good (n + 1) (m + 2 * n) := by
  obtain ⟨G, hred, hblue⟩ := exists_critical_graph hbad
  obtain ⟨hr, hb⟩ := finExtension_cliqueFree hn G hred hblue
  have h := not_good_of_cliqueFree (finExtension (n := n) G) hr hb
  simpa only [two_mul] using h

/-- The elementary additive gap: `R(n+1) ≥ R(n) + 2n` for all `n ≥ 2`.
This is a supporting result, not the multiplicative assertion of Erdős 812. -/
theorem ramsey_additive_gap (n : ℕ) (hn : 2 ≤ n) :
    R n + 2 * n ≤ R (n + 1) := by
  have hR := ramsey_lower n
  obtain ⟨H, hred, hblue⟩ := critical_extension_exists n hn
  have hbad := not_good_of_cliqueFree H hred hblue
  have hlt : R n - 1 + 2 * n < R (n + 1) := by
    by_contra h
    have hle : R (n + 1) ≤ R n - 1 + 2 * n := by omega
    exact hbad ((good_iff_ramsey_le (n + 1) (R n - 1 + 2 * n)).mpr hle)
  omega

/-- The same bound stated directly for `Combinatorics.hypergraphRamsey`. -/
theorem hypergraphRamsey_two_additive_gap (n : ℕ) (hn : 2 ≤ n) :
    Combinatorics.hypergraphRamsey 2 n + 2 * n ≤
      Combinatorics.hypergraphRamsey 2 (n + 1) :=
  ramsey_additive_gap n hn

#print axioms ramsey_additive_gap
#print axioms hypergraphRamsey_two_additive_gap

end Erdos812Gap
