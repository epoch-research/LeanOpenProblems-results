import Submission.Erdos61Four
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Induced Erdős–Hajnal closure under a stable join

For a fixed forbidden graph `J`, suppose every induced-`J`-free graph `F`
has order at most `C * max(α(F), ω(F))^d`, uniformly at *all* finite orders.
This file proves the same kind of bound when the forbidden graph is the join
of `J` with an independent set of any fixed size `s`.  The proof takes a
maximum independent set `I` in the host, covers large traces by common
neighborhoods indexed by `s`-subsets of `I`, and uses maximum-set exchange
and off-diagonal Ramsey bounds on each exact trace of size `< s`.  The number
of both types of index taken together is at most `(α(G)+1)^s`.

Explicitly, let `K = 1 + 2^s * (3^s + C)` and `e = 1 + 2*s + d`.  The join
satisfies `|V(G)| ≤ K * max(α(G), ω(G))^e` at every order.  The coefficient
is absorbed into the exponent to get `|V(G)| ≤ max(α(G), ω(G))^(e+K)`;
the empty graph and the one-vertex graph are treated separately.  All of
these results also allow `s = 0` and an empty remainder.

We independently prove that the specification's eventual EH assertion for
one fixed pattern is equivalent to an all-orders, constant-one integer power
bound.  If the eventual threshold is `N`, one may take `D = N + K' + 1` for
any natural number `K' > 1/c`; this proof explicitly checks orders `0`, `1`,
and the finite prefix below `N`.  Thus the closure is also given directly in
terms of the *exact* predicate of `Submission.Spec`, without assuming an
unproved eventual-to-uniform conversion.  Complementation gives the dual
closure for a disjoint finite clique component.  Iteration proves the exact
predicate for every fixed complete multipartite pattern and its complement,
including arbitrary vertex labelings and zero-sized parts.

The hypothesis for `J` must be established independently; when `s > 0`, `J`
is a proper induced subpattern of the join.  The proofs use neither admitted
declaration in `Submission.Spec`, and they do not settle the unrestricted
Erdős–Hajnal conjecture or its disproof.  All copies are induced copies.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.haveILetI false

open Filter Finset SimpleGraph
open Combinatorics.Diagonal Erdos61Partial Erdos61Four

namespace Erdos61Join

/-- Induced graph join: keep both graphs and put in every cross edge. -/
def graphJoin {L R : Type*} (F : SimpleGraph L) (J : SimpleGraph R) :
    SimpleGraph (L ⊕ R) :=
  (Fᶜ ⊕g Jᶜ)ᶜ

/-- The right summand is an induced subgraph of a graph join. -/
theorem graphJoin_inr_adj_iff {L U : Type*} (F : SimpleGraph L) (J : SimpleGraph U)
    (x y : U) : (graphJoin F J).Adj (Sum.inr x) (Sum.inr y) ↔ J.Adj x y := by
  change ((Sum.inr x : L ⊕ U) ≠ Sum.inr y ∧ ¬ Jᶜ.Adj x y) ↔ J.Adj x y
  constructor
  · rintro ⟨hne, hn⟩
    by_contra hnot
    have hne' : x ≠ y := fun h => hne (congrArg Sum.inr h)
    exact hn ((SimpleGraph.compl_adj J x y).mpr ⟨hne', hnot⟩)
  · intro hadj
    refine ⟨fun h => hadj.ne (Sum.inr.inj h), ?_⟩
    intro hcomp
    exact ((SimpleGraph.compl_adj J x y).mp hcomp).2 hadj

/-- Join an independent set of size `s` to `J`. -/
def independentJoin {U : Type*} (s : ℕ) (J : SimpleGraph U) :
    SimpleGraph (Fin s ⊕ U) := graphJoin (⊥ : SimpleGraph (Fin s)) J

/-- Disjointly adjoin a clique of size `s` to `J`. -/
def cliqueUnion {U : Type*} (s : ℕ) (J : SimpleGraph U) :
    SimpleGraph (Fin s ⊕ U) := SimpleGraph.completeGraph (Fin s) ⊕g J

/-- The all-orders, constant-`C` cardinal hypothesis on a *fixed* pattern. -/
def CardinalBound {U : Type*} (J : SimpleGraph U) (C d : ℕ) : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (¬ ∃ e : U ↪ Fin n, J = G.comap e) →
      n ≤ C * (max G.indepNum G.cliqueNum) ^ d

/-- A bound stated for `Fin n` applies to any finite host, by an explicit relabeling. -/
theorem cardinalBound_on {U V : Type*} [Fintype V]
    (J : SimpleGraph U) (C d : ℕ) (hJ : CardinalBound J C d)
    (G : SimpleGraph V) (hfree : ¬ ∃ e : U ↪ V, J = G.comap e) :
    Fintype.card V ≤ C * (max G.indepNum G.cliqueNum) ^ d := by
  classical
  let n := Fintype.card V
  let f : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap f.symm
  have hiso : G' ≃g G := SimpleGraph.Iso.comap f.symm G
  have hf : ¬ ∃ e : U ↪ Fin n, J = G'.comap e := by
    rintro ⟨e, he⟩
    apply hfree
    exact ⟨e.trans f.symm.toEmbedding, he⟩
  have h := hJ n G' hf
  simpa only [n, indepNum_eq_of_iso hiso, cliqueNum_eq_of_iso hiso] using h

/-- Induced embeddings with every cross edge give an induced embedding of the join. -/
theorem join_embedding {L R W : Type*} (F : SimpleGraph L) (J : SimpleGraph R)
    (G : SimpleGraph W) (f : F ↪g G) (g : J ↪g G)
    (hc : ∀ a b, G.Adj (f a) (g b)) :
    Nonempty (graphJoin F J ↪g G) := by
  refine ⟨{
    toFun := Sum.elim f g
    inj' := ?_
    map_rel_iff' := ?_
  }⟩
  · intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (f.injective h)
      | inr b => exact False.elim ((hc a b).ne h)
    | inr a =>
      cases y with
      | inl b => exact False.elim ((hc b a).ne h.symm)
      | inr b => exact congrArg Sum.inr (g.injective h)
  · intro x y
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        change G.Adj (f a) (f b) ↔ (graphJoin F J).Adj (Sum.inl a) (Sum.inl b)
        by_cases h : a = b
        · subst b; simp [graphJoin]
        · simp [graphJoin, h]
      | inr b =>
        change G.Adj (f a) (g b) ↔ (graphJoin F J).Adj (Sum.inl a) (Sum.inr b)
        simp [graphJoin, hc a b]
    | inr a =>
      cases y with
      | inl b =>
        change G.Adj (g a) (f b) ↔ (graphJoin F J).Adj (Sum.inr a) (Sum.inl b)
        simp [graphJoin, (hc b a).symm]
      | inr b =>
        change G.Adj (g a) (g b) ↔ (graphJoin F J).Adj (Sum.inr a) (Sum.inr b)
        by_cases h : a = b
        · subst b; simp [graphJoin]
        · simp [graphJoin, h]

/-- An `s`-element independent set has a `J`-free common neighborhood in an
`(independentJoin s J)`-free host.  This is also valid for `s = 0`. -/
theorem common_neighborhood_free {U V : Type*} [Fintype V]
    (s : ℕ) (J : SimpleGraph U) (G : SimpleGraph V) (S : Finset V)
    (hScard : S.card = s) (hSind : G.IsIndepSet (S : Set V))
    (hfree : ¬ ∃ e : Fin s ⊕ U ↪ V, independentJoin s J = G.comap e) :
    ¬ ∃ e : U ↪ {x // x ∈ commonOfSet G S},
      J = (G.induce (commonOfSet G S : Set V)).comap e := by
  classical
  rintro ⟨g, hg⟩
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin s) (s := S) (by simp [hScard])
  let fi : (⊥ : SimpleGraph (Fin s)) ↪g G := {
    toFun := f
    inj' := f.injective
    map_rel_iff' := by
      intro a b
      change G.Adj (f a) (f b) ↔ False
      constructor
      · intro hadj
        exact hSind (hf (Set.mem_range_self a)) (hf (Set.mem_range_self b)) hadj.ne hadj
      · exact False.elim
  }
  let gj : J ↪g G.induce (commonOfSet G S : Set V) := {
    toFun := g
    inj' := g.injective
    map_rel_iff' := by
      intro a b
      have hh : J.Adj a b ↔ G.Adj (g a).val (g b).val := by
        rw [hg]
        rfl
      exact hh.symm
  }
  have hc : ∀ a b, G.Adj (fi a) ((SimpleGraph.Embedding.induce _).comp gj b) := by
    intro a b
    change G.Adj (f a) (g b).val
    have hh := (g b).property
    simp only [commonOfSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact hh (f a) (hf (Set.mem_range_self a))
  obtain ⟨e⟩ := join_embedding (⊥ : SimpleGraph (Fin s)) J G fi
    ((SimpleGraph.Embedding.induce _).comp gj) hc
  have hcontained : independentJoin s J ⊴ G := ⟨e⟩
  obtain ⟨e', he'⟩ := SimpleGraph.isIndContained_iff_exists_comap_eq.mp hcontained
  exact hfree ⟨e', he'.symm⟩

/-- The exact neighborhood trace on the maximum independent set. -/
noncomputable def trace {V : Type*} [Fintype V]
    (G : SimpleGraph V) (I : Finset V) (v : V) : Finset V := by
  classical
  exact I.filter (fun i => G.Adj i v)

/-- The outside-`I` vertices with the specified exact trace. -/
noncomputable def traceCell {V : Type*} [Fintype V]
    (G : SimpleGraph V) (I T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∉ I ∧ trace G I v = T)

/-- The exchange argument bounds the independence number in a trace cell. -/
theorem traceCell_alpha_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (I T : Finset V) (hI : G.IsMaximumIndepSet I)
    (hT : T ⊆ I) : alphaOn G (traceCell G I T) ≤ T.card := by
  classical
  obtain ⟨S, hSsub, hSind, hScard⟩ := exists_indep_on G (traceCell G I T)
  have hSI : Disjoint S I := by
    apply Finset.disjoint_left.mpr
    intro x hx hxi
    have hx' := hSsub hx
    simp only [traceCell, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    exact hx'.1 hxi
  have hcross : ∀ u ∈ S, ∀ v ∈ I \ T, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have hu' := hSsub hu
    simp only [traceCell, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    have hvm : v ∈ trace G I u := by
      simp only [trace, Finset.mem_filter]
      exact ⟨(Finset.mem_sdiff.mp hv).1, hadj.symm⟩
    rw [hu'.2] at hvm
    exact (Finset.mem_sdiff.mp hv).2 hvm
  have h := stable_neighborhood_deficit G I T S hI hT hSI hSind hcross
  simpa only [hScard] using h

/-- The clique number on a vertex subset never exceeds the ambient number. -/
theorem omegaOn_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    omegaOn G S ≤ G.cliqueNum := by
  obtain ⟨T, _, hc, hcard⟩ := exists_clique_on G S
  simpa only [hcard] using hc.card_le_cliqueNum

/-- The independence number on a vertex subset never exceeds the ambient number. -/
theorem alphaOn_le {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    alphaOn G S ≤ G.indepNum := by
  obtain ⟨T, _, hi, hcard⟩ := exists_indep_on G S
  simpa only [hcard] using hi.card_le_indepNum

/-- A trace cell with fewer than `s` neighbors in a maximum stable set has
at most `(ω(G)+2)^s` vertices, by off-diagonal Ramsey. -/
theorem traceCell_card_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (I T : Finset V) (s : ℕ)
    (hI : G.IsMaximumIndepSet I) (hT : T ⊆ I) (hTs : T.card < s) :
    (traceCell G I T).card ≤ (G.cliqueNum + 2) ^ s := by
  have hchoose : Nat.choose (s + (G.cliqueNum + 1)) s ≤
      (G.cliqueNum + 2) ^ s := by
    have h1 : s + (G.cliqueNum + 1) = (G.cliqueNum + 1) + s := by omega
    have h2 : G.cliqueNum + 2 = (G.cliqueNum + 1) + 1 := by omega
    rw [h1, h2]
    exact Nat.choose_add_le_add_one_pow (G.cliqueNum + 1) s
  have hR : HasRamseyProperty ((G.cliqueNum + 2) ^ s) s (G.cliqueNum + 1) :=
    HasRamseyProperty.mono hchoose (hasRamseyProperty_choose s (G.cliqueNum + 1))
  by_contra hnot
  have hsize : (G.cliqueNum + 2) ^ s ≤ (traceCell G I T).card := by omega
  have hor := ramsey_on G (traceCell G I T) hR hsize
  have hi := traceCell_alpha_le G I T hI hT
  have hw := omegaOn_le G (traceCell G I T)
  omega

/-- The number of subsets of an `a`-element set of cardinality at most `s`
is at most `(a+1)^s`. -/
theorem sum_choose_le_pow (a s : ℕ) :
    (∑ j ∈ Finset.range (s + 1), Nat.choose a j) ≤ (a + 1) ^ s := by
  rw [add_pow]
  apply Finset.sum_le_sum
  intro j hj
  have hjs : j ≤ s := by
    have := Finset.mem_range.mp hj
    omega
  have hc : 1 ≤ Nat.choose s j := Nat.choose_pos hjs
  calc
    Nat.choose a j ≤ a ^ j := Nat.choose_le_pow a j
    _ ≤ a ^ j * Nat.choose s j := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a ^ j) hc
    _ = a ^ j * 1 ^ (s - j) * Nat.choose s j := by simp


/-- All potential trace sets of size strictly less than `s`. -/
noncomputable def lowTraceIndices {V : Type*}
    (I : Finset V) (s : ℕ) : Finset (Finset V) := by
  classical
  exact (Finset.range s).biUnion (fun j => I.powersetCard j)

/-- Low trace indices plus `s`-element anchors have at most `(A+1)^s` members. -/
theorem low_and_anchor_count {V : Type*}
    (I : Finset V) (s : ℕ) :
    (lowTraceIndices I s).card + (I.powersetCard s).card ≤ (I.card + 1) ^ s := by
  classical
  have hlow : (lowTraceIndices I s).card ≤
      ∑ j ∈ Finset.range s, Nat.choose I.card j := by
    simpa only [lowTraceIndices, Finset.card_powersetCard] using
      (Finset.card_biUnion_le :
        ((Finset.range s).biUnion (fun j => I.powersetCard j)).card ≤
          ∑ j ∈ Finset.range s, (I.powersetCard j).card)
  calc
    (lowTraceIndices I s).card + (I.powersetCard s).card ≤
        (∑ j ∈ Finset.range s, Nat.choose I.card j) + Nat.choose I.card s := by
          simpa only [Finset.card_powersetCard] using Nat.add_le_add_right hlow _
    _ = ∑ j ∈ Finset.range (s + 1), Nat.choose I.card j := by
      rw [Finset.sum_range_succ]
    _ ≤ (I.card + 1) ^ s := sum_choose_le_pow I.card s

/-- A common neighborhood associated to an independent `s`-set obeys the
independently assumed cardinal bound for `J`. -/
theorem common_card_le {U V : Type*} [Fintype V]
    (s C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d)
    (G : SimpleGraph V) (S : Finset V) (hScard : S.card = s)
    (hSind : G.IsIndepSet (S : Set V))
    (hfree : ¬ ∃ e : Fin s ⊕ U ↪ V, independentJoin s J = G.comap e) :
    (commonOfSet G S).card ≤ C * (max G.indepNum G.cliqueNum) ^ d := by
  classical
  let N := commonOfSet G S
  let G₀ := G.induce (N : Set V)
  have hfree₀ : ¬ ∃ e : U ↪ {x // x ∈ N}, J = G₀.comap e :=
    common_neighborhood_free s J G S hScard hSind hfree
  have hlocal := cardinalBound_on J C d hJ G₀ hfree₀
  have hi : G₀.indepNum ≤ G.indepNum := alphaOn_le G N
  have hw : G₀.cliqueNum ≤ G.cliqueNum := omegaOn_le G N
  have hm : max G₀.indepNum G₀.cliqueNum ≤ max G.indepNum G.cliqueNum :=
    max_le_max hi hw
  have hpow := Nat.pow_le_pow_left hm d
  have h := hlocal.trans (Nat.mul_le_mul_left C hpow)
  change Fintype.card {x : V // x ∈ N} ≤ _ at h
  simpa only [Fintype.card_coe, N] using h

/-- The exact trace cover: one maximum independent set, one cell for every
trace of size `< s`, and one common neighborhood for each `s`-subset.
No lower bound on `s` or nonemptiness of either graph is needed. -/
theorem stable_join_trace_cover {U V : Type*} [Fintype V]
    (s C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d)
    (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin s ⊕ U ↪ V, independentJoin s J = G.comap e) :
    ∃ I : Finset V, G.IsMaximumIndepSet I ∧ I.card = G.indepNum ∧
      Fintype.card V ≤ I.card +
        (lowTraceIndices I s).card * (G.cliqueNum + 2) ^ s +
        (I.powersetCard s).card * (C * (max G.indepNum G.cliqueNum) ^ d) := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hIcard := G.maximumIndepSet_card_eq_indepNum I hI
  let P := lowTraceIndices I s
  let Q := I.powersetCard s
  let L := P.biUnion (traceCell G I)
  let H := Q.biUnion (commonOfSet G)
  have hL : L.card ≤ P.card * (G.cliqueNum + 2) ^ s := by
    apply Finset.card_biUnion_le_card_mul
    intro T hTP
    obtain ⟨j, hj, hT⟩ := Finset.mem_biUnion.mp hTP
    have hj' : j < s := Finset.mem_range.mp hj
    obtain ⟨hTI, hTj⟩ := Finset.mem_powersetCard.mp hT
    exact traceCell_card_le G I T s hI hTI (by omega)
  have hH : H.card ≤ Q.card * (C * (max G.indepNum G.cliqueNum) ^ d) := by
    apply Finset.card_biUnion_le_card_mul
    intro S hSQ
    obtain ⟨hSI, hSs⟩ := Finset.mem_powersetCard.mp hSQ
    have hSind : G.IsIndepSet (S : Set V) := by
      intro x hx y hy hxy
      exact hI.isIndepSet (hSI hx) (hSI hy) hxy
    exact common_card_le s C d J hJ G S hSs hSind hfree
  have hcover : (Finset.univ : Finset V) ⊆ I ∪ (L ∪ H) := by
    intro x _
    by_cases hxI : x ∈ I
    · exact Finset.mem_union_left _ hxI
    · let T := trace G I x
      have hTI : T ⊆ I := Finset.filter_subset _ _
      by_cases hsmall : T.card < s
      · have hTP : T ∈ P := by
          apply Finset.mem_biUnion.mpr
          refine ⟨T.card, Finset.mem_range.mpr hsmall, ?_⟩
          exact Finset.mem_powersetCard.mpr ⟨hTI, rfl⟩
        have hxT : x ∈ traceCell G I T := by
          simp only [traceCell, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxI, rfl⟩
        have hxL : x ∈ L := Finset.mem_biUnion.mpr ⟨T, hTP, hxT⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _ hxL)
      · have hsT : s ≤ T.card := by omega
        obtain ⟨S, hST, hSs⟩ := Finset.exists_subset_card_eq hsT
        have hSQ : S ∈ Q := Finset.mem_powersetCard.mpr ⟨hST.trans hTI, hSs⟩
        have hxN : x ∈ commonOfSet G S := by
          simp only [commonOfSet, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi
          have hiT : i ∈ T := hST hi
          exact (Finset.mem_filter.mp hiT).2
        have hxH : x ∈ H := Finset.mem_biUnion.mpr ⟨S, hSQ, hxN⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _ hxH)
  refine ⟨I, hI, hIcard, ?_⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ ≤ (I ∪ (L ∪ H)).card := Finset.card_le_card hcover
    _ ≤ I.card + (L.card + H.card) := by
      have h1 := Finset.card_union_le I (L ∪ H)
      have h2 := Finset.card_union_le L H
      omega
    _ ≤ I.card + (P.card * (G.cliqueNum + 2) ^ s +
        Q.card * (C * (max G.indepNum G.cliqueNum) ^ d)) := by omega
    _ = I.card + P.card * (G.cliqueNum + 2) ^ s +
        Q.card * (C * (max G.indepNum G.cliqueNum) ^ d) := by omega

/-- Uniform explicit all-orders trace inequality.  In particular the number
of the two kinds of indices taken together is at most `(α(G)+1)^s`. -/
theorem stable_join_card_explicit {U V : Type*} [Fintype V]
    (s C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d)
    (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin s ⊕ U ↪ V, independentJoin s J = G.comap e) :
    Fintype.card V ≤ G.indepNum + (G.indepNum + 1) ^ s *
      ((G.cliqueNum + 2) ^ s + C * (max G.indepNum G.cliqueNum) ^ d) := by
  obtain ⟨I, _, hIcard, hcover⟩ := stable_join_trace_cover s C d J hJ G hfree
  let p := (lowTraceIndices I s).card
  let q := (I.powersetCard s).card
  let L := (G.cliqueNum + 2) ^ s
  let H := C * (max G.indepNum G.cliqueNum) ^ d
  have hcount : p + q ≤ (G.indepNum + 1) ^ s := by
    simpa only [p, q, hIcard] using low_and_anchor_count I s
  have hsum : p * L + q * H ≤ (p + q) * (L + H) := by
    nlinarith
  have hmul := Nat.mul_le_mul_right (L + H) hcount
  have h := hsum.trans hmul
  change Fintype.card V ≤ I.card + p * L + q * H at hcover
  change Fintype.card V ≤ G.indepNum + (G.indepNum + 1) ^ s * (L + H)
  rw [hIcard] at hcover
  omega


/-- An explicit coefficient for the stable-join bound. -/
def joinCoefficient (s C : ℕ) : ℕ := 1 + 2 ^ s * (3 ^ s + C)

/-- An explicit polynomial degree before absorbing the coefficient. -/
def joinDegree (s d : ℕ) : ℕ := 1 + 2 * s + d

/-- Constant-one degree after absorbing the coefficient at all orders. -/
def joinExponent (s C d : ℕ) : ℕ := joinDegree s d + joinCoefficient s C

/-- The explicitly chosen exponent is always positive, even at `s = 0`. -/
theorem joinExponent_pos (s C d : ℕ) : 0 < joinExponent s C d := by
  simp [joinExponent, joinDegree, joinCoefficient]

/-- The elementary algebra turning the trace estimate into a polynomial. -/
theorem trace_estimate_polynomial (A B s C d : ℕ)
    (hm : 1 ≤ max A B) :
    A + (A + 1) ^ s * ((B + 2) ^ s + C * (max A B) ^ d) ≤
      joinCoefficient s C * (max A B) ^ joinDegree s d := by
  let m := max A B
  have hA : A ≤ m := le_max_left _ _
  have hB : B ≤ m := le_max_right _ _
  have hmpos : 0 < m := by omega
  have hAplus : A + 1 ≤ 2 * m := by omega
  have hBplus : B + 2 ≤ 3 * m := by omega
  have hApow : (A + 1) ^ s ≤ 2 ^ s * m ^ s := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left hAplus s
  have hBpow : (B + 2) ^ s ≤ 3 ^ s * m ^ s := by
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left hBplus s
  have hms : m ^ s ≤ m ^ (s + d) :=
    Nat.pow_le_pow_right hmpos (by omega)
  have hmd : m ^ d ≤ m ^ (s + d) :=
    Nat.pow_le_pow_right hmpos (by omega)
  have hbracket : (B + 2) ^ s + C * m ^ d ≤ (3 ^ s + C) * m ^ (s + d) := by
    calc
      (B + 2) ^ s + C * m ^ d ≤ 3 ^ s * m ^ s + C * m ^ d :=
        Nat.add_le_add_right hBpow _
      _ ≤ 3 ^ s * m ^ (s + d) + C * m ^ (s + d) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hms) (Nat.mul_le_mul_left _ hmd)
      _ = (3 ^ s + C) * m ^ (s + d) := by ring
  have hprod : (A + 1) ^ s * ((B + 2) ^ s + C * m ^ d) ≤
      (2 ^ s * (3 ^ s + C)) * m ^ (2 * s + d) := by
    calc
      (A + 1) ^ s * ((B + 2) ^ s + C * m ^ d) ≤
          (2 ^ s * m ^ s) * ((3 ^ s + C) * m ^ (s + d)) :=
        Nat.mul_le_mul hApow hbracket
      _ = (2 ^ s * (3 ^ s + C)) * (m ^ s * m ^ (s + d)) := by ring
      _ = (2 ^ s * (3 ^ s + C)) * m ^ (2 * s + d) := by
        rw [← pow_add, show s + (s + d) = 2 * s + d by omega]
  have hdegree : 2 * s + d ≤ joinDegree s d := by simp [joinDegree]
  have hpowdegree : m ^ (2 * s + d) ≤ m ^ joinDegree s d :=
    Nat.pow_le_pow_right hmpos hdegree
  have hmdegree : m ≤ m ^ joinDegree s d := by
    have he : 1 ≤ joinDegree s d := by simp [joinDegree]; omega
    simpa only [pow_one] using Nat.pow_le_pow_right hmpos he
  change A + (A + 1) ^ s * ((B + 2) ^ s + C * m ^ d) ≤
    joinCoefficient s C * m ^ joinDegree s d
  calc
    A + (A + 1) ^ s * ((B + 2) ^ s + C * m ^ d) ≤
        m + (2 ^ s * (3 ^ s + C)) * m ^ (2 * s + d) :=
      Nat.add_le_add hA hprod
    _ ≤ m ^ joinDegree s d + (2 ^ s * (3 ^ s + C)) * m ^ joinDegree s d :=
      Nat.add_le_add hmdegree (Nat.mul_le_mul_left _ hpowdegree)
    _ = joinCoefficient s C * m ^ joinDegree s d := by simp [joinCoefficient]; ring

/-- Every nonempty graph has a nonempty homogeneous set. -/
theorem max_homogeneous_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 0 < Fintype.card V) : 1 ≤ max G.indepNum G.cliqueNum := by
  letI : Nonempty V := Fintype.card_pos_iff.mp hV
  have h : 0 < G.indepNum := SimpleGraph.indepNum_pos
  exact (by omega : 1 ≤ G.indepNum).trans (le_max_left _ _)

/-- Every graph on at least two vertices has a homogeneous pair. -/
theorem max_homogeneous_ge_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) : 2 ≤ max G.indepNum G.cliqueNum := by
  have h := ramsey_global G (ramsey_two 2) hV
  rcases h with hi | hc
  · exact hi.trans (le_max_left _ _)
  · exact hc.trans (le_max_right _ _)

/-- Uniform polynomial order bound for stable joins, for arbitrary finite
hosts and with an explicit coefficient and degree. -/
theorem stable_join_polynomial_bound {U V : Type*} [Fintype V]
    (s C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d)
    (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin s ⊕ U ↪ V, independentJoin s J = G.comap e) :
    Fintype.card V ≤ joinCoefficient s C *
      (max G.indepNum G.cliqueNum) ^ joinDegree s d := by
  by_cases hV : Fintype.card V = 0
  · simp [hV]
  · have hm := max_homogeneous_pos G (by omega)
    exact (stable_join_card_explicit s C d J hJ G hfree).trans
      (trace_estimate_polynomial G.indepNum G.cliqueNum s C d hm)

/-- A fixed multiplicative coefficient can be absorbed using the homogeneous
pair at orders at least two; the empty and singleton orders are explicit. -/
theorem absorb_cardinal_coefficient {U : Type*} (H : SimpleGraph U) (C d : ℕ)
    (hH : CardinalBound H C d) : CardinalBound H 1 (d + C) := by
  intro n G hfree
  simp only [one_mul]
  let m := max G.indepNum G.cliqueNum
  by_cases hn0 : n = 0
  · simp [hn0]
  by_cases hn1 : n = 1
  · have hm : 1 ≤ m := max_homogeneous_pos G (by simp [hn1])
    have hp : 1 ≤ m ^ (d + C) := Nat.one_le_pow _ _ (by omega)
    change n ≤ m ^ (d + C)
    exact hn1.le.trans hp
  have hn2 : 2 ≤ n := by omega
  have hm2 : 2 ≤ m := max_homogeneous_ge_two G (by simpa using hn2)
  have hc : C ≤ m ^ C := by
    have htwo : C < 2 ^ C := Nat.lt_two_pow_self
    have hpow := Nat.pow_le_pow_left hm2 C
    omega
  calc
    n ≤ C * m ^ d := hH n G hfree
    _ ≤ m ^ C * m ^ d := Nat.mul_le_mul_right _ hc
    _ = m ^ (d + C) := by rw [pow_add, Nat.mul_comm]

/-- Noncircular all-orders polynomial closure, with an explicit constant-one
integer exponent.  It includes `s = 0`, and permits `J` to be empty. -/
theorem stable_join_power_bound {U : Type*}
    (s C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d) :
    CardinalBound (independentJoin s J) 1 (joinExponent s C d) := by
  have hpoly : CardinalBound (independentJoin s J)
      (joinCoefficient s C) (joinDegree s d) := by
    intro n G hfree
    simpa only [Fintype.card_fin] using stable_join_polynomial_bound s C d J hJ G hfree
  exact absorb_cardinal_coefficient _ _ _ hpoly


/-- The specification's eventual exponent for a fixed pattern implies an
all-orders, constant-one integer power bound.  If the eventual threshold is
`N`, take `D = N + K + 1` for any natural `K > 1/c`.  The cases `n = 0`,
`n = 1`, and `2 ≤ n < N` are proved separately. -/
theorem spec_implies_power_bound {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (c : ℝ) (hc : 0 < c)
    (hspec : Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c)) :
    ∃ D : ℕ, 0 < D ∧ CardinalBound H 1 D := by
  unfold Erdos61.IsErdosHajnalLowerBound at hspec
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hspec
  obtain ⟨K, hK⟩ := exists_nat_gt c⁻¹
  let D := N + K + 1
  have hD : 0 < D := by dsimp [D]; omega
  have hDN : N ≤ D := by dsimp [D]; omega
  have hDK : K ≤ D := by dsimp [D]; omega
  have hDKR : (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast hDK
  have hcD : 1 ≤ c * (D : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (le_of_lt (hK.trans_le hDKR)) hc.le
    rw [mul_inv_cancel₀ (ne_of_gt hc)] at h
    exact h
  refine ⟨D, hD, ?_⟩
  intro n G hfree
  simp only [one_mul]
  let m := max G.indepNum G.cliqueNum
  change n ≤ m ^ D
  by_cases hn0 : n = 0
  · simp [hn0]
  by_cases hn1 : n = 1
  · have hm : 1 ≤ m := max_homogeneous_pos G (by simp [hn1])
    have hp : 1 ≤ m ^ D := Nat.one_le_pow _ _ (by omega)
    exact hn1.le.trans hp
  have hn2 : 2 ≤ n := by omega
  have hm2 : 2 ≤ m := max_homogeneous_ge_two G (by simpa using hn2)
  by_cases hnN : N ≤ n
  · have hspec' : (n : ℝ) ^ c ≤ (m : ℝ) := by
      have hh := hN n hnN G hfree
      have hh' : (n : ℝ) ^ c ≤ max (G.indepNum : ℝ) (G.cliqueNum : ℝ) :=
        le_max_iff.mpr hh
      simpa only [m, Nat.cast_max] using hh'
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0R : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have he := Real.rpow_le_rpow_of_exponent_le hn1R hcD
    rw [Real.rpow_one, Real.rpow_mul hn0R, Real.rpow_natCast] at he
    have hp : ((n : ℝ) ^ c) ^ D ≤ (m : ℝ) ^ D :=
      pow_le_pow_left₀ (Real.rpow_nonneg hn0R c) hspec' D
    have hreal : (n : ℝ) ≤ (m : ℝ) ^ D := he.trans hp
    exact_mod_cast hreal
  · have hsmall : n ≤ D := by omega
    have htwo : D < 2 ^ D := Nat.lt_two_pow_self
    have hpow : 2 ^ D ≤ m ^ D := Nat.pow_le_pow_left hm2 D
    omega

/-- A constant-one integer power bound gives a homogeneous set at every order,
including zero and one, with the explicit reciprocal exponent. -/
theorem power_bound_all_orders {U : Type*} (H : SimpleGraph U)
    (d : ℕ) (hd : 0 < d) (hH : CardinalBound H 1 d)
    (n : ℕ) (G : SimpleGraph (Fin n))
    (hfree : ¬ ∃ e : U ↪ Fin n, H = G.comap e) :
    (n : ℝ) ^ ((d : ℝ)⁻¹) ≤ (G.indepNum : ℝ) ∨
      (n : ℝ) ^ ((d : ℝ)⁻¹) ≤ (G.cliqueNum : ℝ) := by
  let m := max G.indepNum G.cliqueNum
  have hn : n ≤ m ^ d := by simpa only [one_mul] using hH n G hfree
  have hR : (n : ℝ) ≤ (m : ℝ) ^ d := by exact_mod_cast hn
  have hroot := Real.rpow_le_rpow (Nat.cast_nonneg n) hR
    (by positivity : (0 : ℝ) ≤ ((d : ℝ)⁻¹))
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega : d ≠ 0)] at hroot
  simpa only [m, Nat.cast_max, le_max_iff] using hroot

/-- The exact predicate from `Submission.Spec` follows from the all-orders
integer power bound; no eventual-to-uniform implication is used here. -/
theorem power_bound_to_spec {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (d : ℕ) (hd : 0 < d) (hH : CardinalBound H 1 d) :
    Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ ((d : ℝ)⁻¹)) := by
  unfold Erdos61.IsErdosHajnalLowerBound
  exact Filter.Eventually.of_forall (fun n G hfree =>
    power_bound_all_orders H d hd hH n G hfree)

/-- The all-orders cardinal hypothesis for `J` yields the exact predicate for
the stable join, with a displayed reciprocal exponent. -/
theorem stable_join_formal_lower_bound {U : Type*} [Fintype U] [DecidableEq U]
    (s C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d) :
    Erdos61.IsErdosHajnalLowerBound (independentJoin s J)
      (fun n : ℕ => (n : ℝ) ^ ((joinExponent s C d : ℝ)⁻¹)) :=
  power_bound_to_spec _ _ (joinExponent_pos s C d) (stable_join_power_bound s C d J hJ)

/-- For each fixed pattern, the exact eventual predicate is equivalent to
some constant-one, all-orders integer power bound. -/
theorem spec_iff_cardinal_power {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) :
    (∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ c)) ↔
    (∃ d : ℕ, 0 < d ∧ CardinalBound H 1 d) := by
  constructor
  · rintro ⟨c, hc, hspec⟩
    exact spec_implies_power_bound H c hc hspec
  · rintro ⟨d, hd, hbound⟩
    exact ⟨(d : ℝ)⁻¹, by positivity, power_bound_to_spec H d hd hbound⟩

/-- Exact Erdős–Hajnal closure under joining a fixed independent set:
the hypothesis is only the independently established assertion for `J`. -/
theorem independent_join_erdos_hajnal {U : Type*} [Fintype U] [DecidableEq U]
    (s : ℕ) (J : SimpleGraph U)
    (hJ : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound J
      (fun n : ℕ => (n : ℝ) ^ c)) :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (independentJoin s J)
      (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨d, hd, hbound⟩ := (spec_iff_cardinal_power J).mp hJ
  have hD : 0 < joinExponent s 1 d := joinExponent_pos s 1 d
  have hjoin := stable_join_power_bound s 1 d J hbound
  exact ⟨((joinExponent s 1 d : ℕ) : ℝ)⁻¹, by positivity,
    power_bound_to_spec (independentJoin s J) _ hD hjoin⟩


/-- Complementing a forbidden pattern preserves the same max-homogeneous
cardinal bound. -/
theorem cardinalBound_complement {U : Type*} (H : SimpleGraph U) (C d : ℕ)
    (hH : CardinalBound H C d) : CardinalBound Hᶜ C d := by
  intro n G hfree
  have hf : ¬ ∃ e : U ↪ Fin n, H = Gᶜ.comap e := by
    have hh := free_complement Hᶜ G hfree
    simpa only [compl_compl] using hh
  have h := hH n Gᶜ hf
  simpa only [SimpleGraph.indepNum_compl, SimpleGraph.cliqueNum_compl, max_comm] using h

/-- Complementation turns an independent join into a disjoint clique union. -/
theorem complement_independentJoin {U : Type*} (s : ℕ) (J : SimpleGraph U) :
    (independentJoin s J)ᶜ = cliqueUnion s Jᶜ := by
  simp [independentJoin, graphJoin, cliqueUnion, SimpleGraph.completeGraph_eq_top]

/-- Dual all-orders closure: a disjoint fixed clique component. -/
theorem clique_union_power_bound {U : Type*}
    (s C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d) :
    CardinalBound (cliqueUnion s J) 1 (joinExponent s C d) := by
  have hJc : CardinalBound Jᶜ C d := cardinalBound_complement J C d hJ
  have h := stable_join_power_bound s C d Jᶜ hJc
  have hc := cardinalBound_complement (independentJoin s Jᶜ) 1 _ h
  simpa only [complement_independentJoin, compl_compl] using hc

/-- The explicit reciprocal exponent also works for a disjoint clique. -/
theorem clique_union_formal_lower_bound {U : Type*} [Fintype U] [DecidableEq U]
    (s C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d) :
    Erdos61.IsErdosHajnalLowerBound (cliqueUnion s J)
      (fun n : ℕ => (n : ℝ) ^ ((joinExponent s C d : ℝ)⁻¹)) :=
  power_bound_to_spec _ _ (joinExponent_pos s C d) (clique_union_power_bound s C d J hJ)

/-- Dual closure stated in the exact eventual predicate of `Submission.Spec`. -/
theorem clique_union_erdos_hajnal {U : Type*} [Fintype U] [DecidableEq U]
    (s : ℕ) (J : SimpleGraph U)
    (hJ : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound J
      (fun n : ℕ => (n : ℝ) ^ c)) :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (cliqueUnion s J)
      (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨d, _, hbound⟩ := (spec_iff_cardinal_power J).mp hJ
  have hD : 0 < joinExponent s 1 d := joinExponent_pos s 1 d
  have hjoin := clique_union_power_bound s 1 d J hbound
  exact ⟨((joinExponent s 1 d : ℕ) : ℝ)⁻¹, by positivity,
    power_bound_to_spec (cliqueUnion s J) _ hD hjoin⟩


/- ## Fixed complete multipartite patterns -/

/-- Vertex type for a list of parts.  Empty parts and the empty list are allowed. -/
def PartVertices : List ℕ → Type :=
  List.foldr (fun s tail => Fin s ⊕ tail) (Fin 0)

instance partVerticesFintype (ss : List ℕ) : Fintype (PartVertices ss) := by
  induction ss with
  | nil => change Fintype (Fin 0); infer_instance
  | cons s ss ih =>
    change Fintype (Fin s ⊕ PartVertices ss)
    letI := ih
    infer_instance

instance partVerticesDecidableEq (ss : List ℕ) : DecidableEq (PartVertices ss) := by
  induction ss with
  | nil => change DecidableEq (Fin 0); infer_instance
  | cons s ss ih =>
    change DecidableEq (Fin s ⊕ PartVertices ss)
    letI := ih
    infer_instance

/-- Iterated independent join, i.e. the complete multipartite graph with the
specified part sizes. -/
def completeMultipartite : (ss : List ℕ) → SimpleGraph (PartVertices ss) :=
  List.rec (motive := fun ss => SimpleGraph (PartVertices ss))
    (⊥ : SimpleGraph (Fin 0)) (fun s _ graph => independentJoin s graph)

/-- An explicit recursive exponent for complete multipartite patterns. -/
def multipartiteExponent : List ℕ → ℕ :=
  List.foldr (fun s tail => joinExponent s 1 tail) 1

/-- Forbidding the zero-vertex graph is impossible, even for an empty host. -/
theorem empty_pattern_power_bound : CardinalBound (⊥ : SimpleGraph (Fin 0)) 1 1 := by
  intro n G hfree
  exfalso
  apply hfree
  refine ⟨Function.Embedding.ofIsEmpty, ?_⟩
  ext x
  exact Fin.elim0 x

/-- The multipartite exponent is positive for every list, including `[]`. -/
theorem multipartiteExponent_pos (ss : List ℕ) : 0 < multipartiteExponent ss := by
  cases ss with
  | nil => simp [multipartiteExponent]
  | cons s ss => simp [multipartiteExponent, joinExponent, joinDegree, joinCoefficient]

/-- Every fixed complete multipartite pattern has an all-orders integer
power bound, with a recursively explicit exponent. -/
theorem multipartite_power_bound (ss : List ℕ) :
    CardinalBound (completeMultipartite ss) 1 (multipartiteExponent ss) := by
  induction ss with
  | nil => exact empty_pattern_power_bound
  | cons s ss ih =>
    exact stable_join_power_bound s 1 (multipartiteExponent ss) (completeMultipartite ss) ih

/-- The same all-orders bound for a disjoint union of cliques. -/
theorem multipartite_complement_power_bound (ss : List ℕ) :
    CardinalBound (completeMultipartite ss)ᶜ 1 (multipartiteExponent ss) :=
  cardinalBound_complement _ _ _ (multipartite_power_bound ss)

/-- The complete multipartite pattern satisfies the exact specification
predicate at every order, with reciprocal of `multipartiteExponent`. -/
theorem multipartite_spec (ss : List ℕ) :
    Erdos61.IsErdosHajnalLowerBound (completeMultipartite ss)
      (fun n : ℕ => (n : ℝ) ^ ((multipartiteExponent ss : ℝ)⁻¹)) :=
  power_bound_to_spec _ _ (multipartiteExponent_pos ss) (multipartite_power_bound ss)

/-- The complementary disjoint union of cliques satisfies the same predicate. -/
theorem multipartite_complement_spec (ss : List ℕ) :
    Erdos61.IsErdosHajnalLowerBound (completeMultipartite ss)ᶜ
      (fun n : ℕ => (n : ℝ) ^ ((multipartiteExponent ss : ℝ)⁻¹)) :=
  power_bound_to_spec _ _ (multipartiteExponent_pos ss) (multipartite_complement_power_bound ss)

/-- The same positive exponent simultaneously satisfies the exact predicate
for a complete multipartite pattern and its complement. -/
theorem multipartite_and_complement_erdos_hajnal (ss : List ℕ) :
    ∃ c > (0 : ℝ),
      Erdos61.IsErdosHajnalLowerBound (completeMultipartite ss)
        (fun n : ℕ => (n : ℝ) ^ c) ∧
      Erdos61.IsErdosHajnalLowerBound (completeMultipartite ss)ᶜ
        (fun n : ℕ => (n : ℝ) ^ c) := by
  have hpos : 0 < (multipartiteExponent ss : ℝ) := by
    exact_mod_cast multipartiteExponent_pos ss
  exact ⟨(multipartiteExponent ss : ℝ)⁻¹, inv_pos.mpr hpos,
    multipartite_spec ss, multipartite_complement_spec ss⟩

/-- The part number of a vertex in the iterated join. -/
def partLabel : (ss : List ℕ) → PartVertices ss → ℕ :=
  List.rec (motive := fun ss => PartVertices ss → ℕ)
    Fin.elim0 (fun _ _ tail => Sum.elim (fun _ => 0) (fun v => tail v + 1))

/-- Its edges are exactly the pairs belonging to different parts. -/
theorem completeMultipartite_adj_iff (ss : List ℕ) (v w : PartVertices ss) :
    (completeMultipartite ss).Adj v w ↔ partLabel ss v ≠ partLabel ss w := by
  classical
  induction ss with
  | nil => exact Fin.elim0 v
  | cons s ss ih =>
    cases v with
    | inl a =>
      cases w with
      | inl b =>
        by_cases h : a = b
        · subst b; simp [completeMultipartite, independentJoin, graphJoin, partLabel]
        · simp [completeMultipartite, independentJoin, graphJoin, partLabel, h]
      | inr b => simp [completeMultipartite, independentJoin, graphJoin, partLabel]
    | inr a =>
      cases w with
      | inl b => simp [completeMultipartite, independentJoin, graphJoin, partLabel]
      | inr b =>
        have hg : (independentJoin s (completeMultipartite ss)).Adj (Sum.inr a) (Sum.inr b) ↔
            (completeMultipartite ss).Adj a b :=
          graphJoin_inr_adj_iff (⊥ : SimpleGraph (Fin s)) (completeMultipartite ss) a b
        change (independentJoin s (completeMultipartite ss)).Adj (Sum.inr a) (Sum.inr b) ↔
          partLabel ss a + 1 ≠ partLabel ss b + 1
        rw [hg, ih a b]
        simp


/-- A bound for `K` implies the same bound for an induced subpattern `H`. -/
theorem cardinalBound_of_induced {U W : Type*} (H : SimpleGraph U) (K : SimpleGraph W)
    (C d : ℕ) (e : U ↪ W) (he : H = K.comap e)
    (hK : CardinalBound K C d) : CardinalBound H C d := by
  intro n G hfree
  apply hK n G
  rintro ⟨f, hf⟩
  apply hfree
  refine ⟨e.trans f, ?_⟩
  calc
    H = K.comap e := he
    _ = (G.comap f).comap e := by rw [hf]
    _ = G.comap (e.trans f) := rfl

/-- A vertex's position within its own part. -/
def partPosition : (ss : List ℕ) → PartVertices ss → ℕ :=
  List.rec (motive := fun ss => PartVertices ss → ℕ)
    Fin.elim0 (fun _ _ tail => Sum.elim (fun a => a.val) tail)

/-- Place the `a`-th vertex into part `i` of a balanced multipartite graph. -/
def balancedCode : (k n : ℕ) → Fin k → Fin n →
    PartVertices (List.replicate k n) :=
  Nat.rec (motive := fun k => (n : ℕ) → Fin k → Fin n → PartVertices (List.replicate k n))
    (fun _ i _ => Fin.elim0 i)
    (fun _ tail n i a => Fin.cases (Sum.inl a) (fun j => Sum.inr (tail n j a)) i)

/-- The code records the part label. -/
theorem balancedCode_label (k n : ℕ) (i : Fin k) (a : Fin n) :
    partLabel (List.replicate k n) (balancedCode k n i a) = i.val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change partLabel (List.replicate k n) (balancedCode k n j a) + 1 = j.val + 1
      rw [ih j]

/-- The code records the position within a part. -/
theorem balancedCode_position (k n : ℕ) (i : Fin k) (a : Fin n) :
    partPosition (List.replicate k n) (balancedCode k n i a) = a.val := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change partPosition (List.replicate k n) (balancedCode k n j a) = a.val
      exact ih j

/-- Any finite graph whose edges are exactly the pairs of differently colored
vertices is an induced subgraph of a balanced complete multipartite graph. -/
theorem embeds_into_balanced_multipartite {U : Type*} [Fintype U]
    (H : SimpleGraph U) (k : ℕ) (color : U → Fin k)
    (hcolor : ∀ x y, H.Adj x y ↔ color x ≠ color y) :
    ∃ e : U ↪ PartVertices (List.replicate k (Fintype.card U)),
      H = (completeMultipartite (List.replicate k (Fintype.card U))).comap e := by
  classical
  let f : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let e : U ↪ PartVertices (List.replicate k (Fintype.card U)) := {
    toFun := fun x => balancedCode k (Fintype.card U) (color x) (f x)
    inj' := by
      intro x y h
      apply f.injective
      apply Fin.ext
      have hh := congrArg (partPosition (List.replicate k (Fintype.card U))) h
      simpa only [balancedCode_position] using hh
  }
  refine ⟨e, ?_⟩
  ext x y
  change H.Adj x y ↔ (completeMultipartite _).Adj (e x) (e y)
  rw [hcolor x y, completeMultipartite_adj_iff]
  change color x ≠ color y ↔
    partLabel _ (balancedCode _ _ (color x) (f x)) ≠
      partLabel _ (balancedCode _ _ (color y) (f y))
  rw [balancedCode_label, balancedCode_label]
  constructor
  · intro h heq
    exact h (Fin.ext heq)
  · intro h heq
    exact h (congrArg Fin.val heq)

/-- Every complete multipartite graph, on any finite vertex type and with any
specified finite coloring, has an explicit all-orders power bound. -/
theorem colored_multipartite_power_bound {U : Type*} [Fintype U]
    (H : SimpleGraph U) (k : ℕ) (color : U → Fin k)
    (hcolor : ∀ x y, H.Adj x y ↔ color x ≠ color y) :
    CardinalBound H 1 (multipartiteExponent (List.replicate k (Fintype.card U))) := by
  obtain ⟨e, he⟩ := embeds_into_balanced_multipartite H k color hcolor
  exact cardinalBound_of_induced H _ 1 _ e he (multipartite_power_bound _)

/-- The same all-orders power bound for the complement of an arbitrary
complete multipartite pattern. -/
theorem colored_multipartite_complement_power_bound {U : Type*} [Fintype U]
    (H : SimpleGraph U) (k : ℕ) (color : U → Fin k)
    (hcolor : ∀ x y, H.Adj x y ↔ color x ≠ color y) :
    CardinalBound Hᶜ 1 (multipartiteExponent (List.replicate k (Fintype.card U))) :=
  cardinalBound_complement H 1 _ (colored_multipartite_power_bound H k color hcolor)

/-- The exact predicate for an arbitrarily labeled complete multipartite graph. -/
theorem colored_multipartite_spec {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (k : ℕ) (color : U → Fin k)
    (hcolor : ∀ x y, H.Adj x y ↔ color x ≠ color y) :
    Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^
        ((multipartiteExponent (List.replicate k (Fintype.card U)) : ℝ)⁻¹)) :=
  power_bound_to_spec H _ (multipartiteExponent_pos _) (colored_multipartite_power_bound H k color hcolor)

/-- The exact predicate for an arbitrarily labeled disjoint union of cliques. -/
theorem colored_multipartite_complement_spec {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (k : ℕ) (color : U → Fin k)
    (hcolor : ∀ x y, H.Adj x y ↔ color x ≠ color y) :
    Erdos61.IsErdosHajnalLowerBound Hᶜ
      (fun n : ℕ => (n : ℝ) ^
        ((multipartiteExponent (List.replicate k (Fintype.card U)) : ℝ)⁻¹)) :=
  power_bound_to_spec Hᶜ _ (multipartiteExponent_pos _)
    (colored_multipartite_complement_power_bound H k color hcolor)

/-- Every arbitrarily labeled complete multipartite graph and its complement
satisfy the exact existential conclusion, with the same positive exponent. -/
theorem colored_multipartite_and_complement_erdos_hajnal
    {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (k : ℕ) (color : U → Fin k)
    (hcolor : ∀ x y, H.Adj x y ↔ color x ≠ color y) :
    ∃ c > (0 : ℝ),
      Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) ∧
      Erdos61.IsErdosHajnalLowerBound Hᶜ (fun n : ℕ => (n : ℝ) ^ c) := by
  have hpos : 0 < (multipartiteExponent (List.replicate k (Fintype.card U)) : ℝ) := by
    exact_mod_cast multipartiteExponent_pos (List.replicate k (Fintype.card U))
  exact ⟨(multipartiteExponent (List.replicate k (Fintype.card U)) : ℝ)⁻¹,
    inv_pos.mpr hpos, colored_multipartite_spec H k color hcolor,
    colored_multipartite_complement_spec H k color hcolor⟩

/-- Equivalently, a graph whose same-color classes are cliques with no edges
between them satisfies the exact specification predicate. -/
theorem colored_clique_union_spec {U : Type*} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) (k : ℕ) (color : U → Fin k)
    (hcolor : ∀ x y, H.Adj x y ↔ x ≠ y ∧ color x = color y) :
    Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^
        ((multipartiteExponent (List.replicate k (Fintype.card U)) : ℝ)⁻¹)) := by
  have hc : ∀ x y, Hᶜ.Adj x y ↔ color x ≠ color y := by
    intro x y
    rw [SimpleGraph.compl_adj, hcolor x y]
    constructor
    · rintro ⟨hxy, hnot⟩ heq
      exact hnot ⟨hxy, heq⟩
    · intro hdiff
      have hxy : x ≠ y := fun h => hdiff (congrArg color h)
      exact ⟨hxy, fun h => hdiff h.2⟩
  have h := colored_multipartite_complement_spec Hᶜ k color hc
  simpa only [compl_compl] using h


/-- An edgeless summand with any finite vertex type is induced in the
canonical stable join on the same number of vertices. -/
theorem edgeless_join_embeds_fin {L U : Type*} [Fintype L] (J : SimpleGraph U) :
    ∃ e : (L ⊕ U) ↪ (Fin (Fintype.card L) ⊕ U),
      graphJoin (⊥ : SimpleGraph L) J =
        (independentJoin (Fintype.card L) J).comap e := by
  classical
  let f : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  let e : L ⊕ U ↪ Fin (Fintype.card L) ⊕ U :=
    (f.sumCongr (Equiv.refl U)).toEmbedding
  refine ⟨e, ?_⟩
  ext x y
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      by_cases h : a = b
      · subst b; simp [graphJoin, independentJoin, e]
      · have hf : f a ≠ f b := f.injective.ne h
        simp [graphJoin, independentJoin, e, h, hf]
    | inr b => simp [graphJoin, independentJoin, e]
  | inr a =>
    cases y with
    | inl b => simp [graphJoin, independentJoin, e]
    | inr b =>
      by_cases h : a = b
      · subst b; simp [graphJoin, independentJoin, e]
      · simp [graphJoin, independentJoin, e, h]

/-- All-orders closure for the join of `J` with an independent graph on an
arbitrary fixed finite type `L`. -/
theorem edgeless_join_power_bound {L U : Type*} [Fintype L]
    (C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d) :
    CardinalBound (graphJoin (⊥ : SimpleGraph L) J) 1
      (joinExponent (Fintype.card L) C d) := by
  obtain ⟨e, he⟩ := edgeless_join_embeds_fin (L := L) J
  exact cardinalBound_of_induced _ _ 1 _ e he
    (stable_join_power_bound (Fintype.card L) C d J hJ)

/-- Exact predicate closure for the join of `J` with an arbitrary finite
independent graph, assuming only the established predicate for `J`. -/
theorem edgeless_join_erdos_hajnal {L U : Type*} [Fintype L] [DecidableEq L]
    [Fintype U] [DecidableEq U] (J : SimpleGraph U)
    (hJ : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound J
      (fun n : ℕ => (n : ℝ) ^ c)) :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound
      (graphJoin (⊥ : SimpleGraph L) J) (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨d, _, hbound⟩ := (spec_iff_cardinal_power J).mp hJ
  have hD : 0 < joinExponent (Fintype.card L) 1 d := joinExponent_pos _ _ _
  have hj := edgeless_join_power_bound (L := L) 1 d J hbound
  exact ⟨((joinExponent (Fintype.card L) 1 d : ℕ) : ℝ)⁻¹, by positivity,
    power_bound_to_spec _ _ hD hj⟩

/-- An arbitrary finite clique component has the same explicit closure. -/
theorem clique_component_power_bound {L U : Type*} [Fintype L]
    (C d : ℕ) (J : SimpleGraph U) (hJ : CardinalBound J C d) :
    CardinalBound (SimpleGraph.completeGraph L ⊕g J) 1
      (joinExponent (Fintype.card L) C d) := by
  have hJc := cardinalBound_complement J C d hJ
  have hj := edgeless_join_power_bound (L := L) C d Jᶜ hJc
  have hc := cardinalBound_complement (graphJoin (⊥ : SimpleGraph L) Jᶜ) 1 _ hj
  simpa only [graphJoin, compl_compl, SimpleGraph.completeGraph_eq_top, compl_bot] using hc

/-- Exact predicate closure under adjoining a disjoint finite clique component. -/
theorem clique_component_erdos_hajnal {L U : Type*} [Fintype L] [DecidableEq L]
    [Fintype U] [DecidableEq U] (J : SimpleGraph U)
    (hJ : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound J
      (fun n : ℕ => (n : ℝ) ^ c)) :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound
      (SimpleGraph.completeGraph L ⊕g J) (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨d, _, hbound⟩ := (spec_iff_cardinal_power J).mp hJ
  have hD : 0 < joinExponent (Fintype.card L) 1 d := joinExponent_pos _ _ _
  have hj := clique_component_power_bound (L := L) 1 d J hbound
  exact ⟨((joinExponent (Fintype.card L) 1 d : ℕ) : ℝ)⁻¹, by positivity,
    power_bound_to_spec _ _ hD hj⟩


/- ## An explicit non-multipartite remainder -/

/-- P4 cannot be represented with edges exactly between distinct color
classes: its nonadjacency relation is not transitive. -/
theorem p4_has_no_multipartite_coloring (k : ℕ) (c : Fin 4 → Fin k) :
    ¬ ∀ x y, (SimpleGraph.pathGraph 4).Adj x y ↔ c x ≠ c y := by
  intro h
  have hadj : (SimpleGraph.pathGraph 4).Adj (0 : Fin 4) 1 := by
    norm_num [SimpleGraph.pathGraph_adj]
  have h03 : ¬ (SimpleGraph.pathGraph 4).Adj (0 : Fin 4) 3 := by
    norm_num [SimpleGraph.pathGraph_adj]
  have h31 : ¬ (SimpleGraph.pathGraph 4).Adj (3 : Fin 4) 1 := by
    norm_num [SimpleGraph.pathGraph_adj]
  have hc03 : c 0 = c 3 := by
    by_contra hn
    exact h03 ((h 0 3).mpr hn)
  have hc31 : c 3 = c 1 := by
    by_contra hn
    exact h31 ((h 3 1).mpr hn)
  exact ((h 0 1).mp hadj) (hc03.trans hc31)

/-- Every stable join with P4 contains P4 inducedly, so it is not itself a
complete multipartite pattern. -/
theorem stable_join_p4_not_multipartite (s k : ℕ) :
    ¬ ∃ c : (Fin s ⊕ Fin 4) → Fin k,
      ∀ x y, (independentJoin s (SimpleGraph.pathGraph 4)).Adj x y ↔ c x ≠ c y := by
  rintro ⟨c, hc⟩
  apply p4_has_no_multipartite_coloring k (fun x => c (Sum.inr x))
  intro x y
  exact (graphJoin_inr_adj_iff (⊥ : SimpleGraph (Fin s)) (SimpleGraph.pathGraph 4) x y).symm.trans
    (hc (Sum.inr x) (Sum.inr y))

/-- The established P4 product inequality gives a constant-one square bound. -/
theorem p4_cardinal_bound : CardinalBound (SimpleGraph.pathGraph 4) 1 2 := by
  intro n G hfree
  let m := max G.indepNum G.cliqueNum
  have hprod : G.indepNum * G.cliqueNum ≤ m ^ 2 := by
    calc
      G.indepNum * G.cliqueNum ≤ m * m := Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
      _ = m ^ 2 := (pow_two m).symm
  have h := (p4_card_bound G hfree).trans hprod
  simpa only [Fintype.card_fin, one_mul] using h

/-- A join with an independent set and a P4 remainder, for every part size. -/
theorem stable_join_p4_spec (s : ℕ) :
    Erdos61.IsErdosHajnalLowerBound (independentJoin s (SimpleGraph.pathGraph 4))
      (fun n : ℕ => (n : ℝ) ^ ((joinExponent s 1 2 : ℝ)⁻¹)) :=
  stable_join_formal_lower_bound s 1 2 _ p4_cardinal_bound

/-- Its clique-component dual, with the same explicit exponent. -/
theorem clique_union_p4_spec (s : ℕ) :
    Erdos61.IsErdosHajnalLowerBound (cliqueUnion s (SimpleGraph.pathGraph 4))
      (fun n : ℕ => (n : ℝ) ^ ((joinExponent s 1 2 : ℝ)⁻¹)) :=
  clique_union_formal_lower_bound s 1 2 _ p4_cardinal_bound

/-- A fully numerical all-orders bound for the six-vertex join of `P4` and
an independent pair: `|V(G)| ≤ max(α(G), ω(G))^48`. -/
theorem stable_join_two_p4_power_bound :
    CardinalBound (independentJoin 2 (SimpleGraph.pathGraph 4)) 1 48 := by
  simpa [joinExponent, joinDegree, joinCoefficient] using
    stable_join_power_bound 2 1 2 (SimpleGraph.pathGraph 4) p4_cardinal_bound

/-- A six-vertex non-multipartite example: `independentJoin 2 P4` has
an all-orders EH exponent `1/48`. -/
theorem stable_join_two_p4_spec :
    Erdos61.IsErdosHajnalLowerBound (independentJoin 2 (SimpleGraph.pathGraph 4))
      (fun n : ℕ => (n : ℝ) ^ ((48 : ℝ)⁻¹)) := by
  simpa [joinExponent, joinDegree, joinCoefficient] using stable_join_p4_spec 2

end Erdos61Join

/- Kernel axiom audit of every named declaration in this module. -/
#print axioms Erdos61Join.graphJoin
#print axioms Erdos61Join.graphJoin_inr_adj_iff
#print axioms Erdos61Join.independentJoin
#print axioms Erdos61Join.cliqueUnion
#print axioms Erdos61Join.CardinalBound
#print axioms Erdos61Join.cardinalBound_on
#print axioms Erdos61Join.join_embedding
#print axioms Erdos61Join.common_neighborhood_free
#print axioms Erdos61Join.trace
#print axioms Erdos61Join.traceCell
#print axioms Erdos61Join.traceCell_alpha_le
#print axioms Erdos61Join.omegaOn_le
#print axioms Erdos61Join.alphaOn_le
#print axioms Erdos61Join.traceCell_card_le
#print axioms Erdos61Join.sum_choose_le_pow
#print axioms Erdos61Join.lowTraceIndices
#print axioms Erdos61Join.low_and_anchor_count
#print axioms Erdos61Join.common_card_le
#print axioms Erdos61Join.stable_join_trace_cover
#print axioms Erdos61Join.stable_join_card_explicit
#print axioms Erdos61Join.joinCoefficient
#print axioms Erdos61Join.joinDegree
#print axioms Erdos61Join.joinExponent
#print axioms Erdos61Join.joinExponent_pos
#print axioms Erdos61Join.trace_estimate_polynomial
#print axioms Erdos61Join.max_homogeneous_pos
#print axioms Erdos61Join.max_homogeneous_ge_two
#print axioms Erdos61Join.stable_join_polynomial_bound
#print axioms Erdos61Join.absorb_cardinal_coefficient
#print axioms Erdos61Join.stable_join_power_bound
#print axioms Erdos61Join.spec_implies_power_bound
#print axioms Erdos61Join.power_bound_all_orders
#print axioms Erdos61Join.power_bound_to_spec
#print axioms Erdos61Join.stable_join_formal_lower_bound
#print axioms Erdos61Join.spec_iff_cardinal_power
#print axioms Erdos61Join.independent_join_erdos_hajnal
#print axioms Erdos61Join.cardinalBound_complement
#print axioms Erdos61Join.complement_independentJoin
#print axioms Erdos61Join.clique_union_power_bound
#print axioms Erdos61Join.clique_union_formal_lower_bound
#print axioms Erdos61Join.clique_union_erdos_hajnal
#print axioms Erdos61Join.PartVertices
#print axioms Erdos61Join.partVerticesFintype
#print axioms Erdos61Join.partVerticesDecidableEq
#print axioms Erdos61Join.completeMultipartite
#print axioms Erdos61Join.multipartiteExponent
#print axioms Erdos61Join.empty_pattern_power_bound
#print axioms Erdos61Join.multipartiteExponent_pos
#print axioms Erdos61Join.multipartite_power_bound
#print axioms Erdos61Join.multipartite_complement_power_bound
#print axioms Erdos61Join.multipartite_spec
#print axioms Erdos61Join.multipartite_complement_spec
#print axioms Erdos61Join.multipartite_and_complement_erdos_hajnal
#print axioms Erdos61Join.partLabel
#print axioms Erdos61Join.completeMultipartite_adj_iff
#print axioms Erdos61Join.cardinalBound_of_induced
#print axioms Erdos61Join.partPosition
#print axioms Erdos61Join.balancedCode
#print axioms Erdos61Join.balancedCode_label
#print axioms Erdos61Join.balancedCode_position
#print axioms Erdos61Join.embeds_into_balanced_multipartite
#print axioms Erdos61Join.colored_multipartite_power_bound
#print axioms Erdos61Join.colored_multipartite_complement_power_bound
#print axioms Erdos61Join.colored_multipartite_spec
#print axioms Erdos61Join.colored_multipartite_complement_spec
#print axioms Erdos61Join.colored_multipartite_and_complement_erdos_hajnal
#print axioms Erdos61Join.colored_clique_union_spec
#print axioms Erdos61Join.edgeless_join_embeds_fin
#print axioms Erdos61Join.edgeless_join_power_bound
#print axioms Erdos61Join.edgeless_join_erdos_hajnal
#print axioms Erdos61Join.clique_component_power_bound
#print axioms Erdos61Join.clique_component_erdos_hajnal
#print axioms Erdos61Join.p4_has_no_multipartite_coloring
#print axioms Erdos61Join.stable_join_p4_not_multipartite
#print axioms Erdos61Join.p4_cardinal_bound
#print axioms Erdos61Join.stable_join_p4_spec
#print axioms Erdos61Join.clique_union_p4_spec
#print axioms Erdos61Join.stable_join_two_p4_power_bound
#print axioms Erdos61Join.stable_join_two_p4_spec
