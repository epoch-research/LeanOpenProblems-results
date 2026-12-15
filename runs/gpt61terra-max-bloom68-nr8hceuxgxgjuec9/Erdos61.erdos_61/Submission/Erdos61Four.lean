import Submission.Erdos61Partial
import Mathlib.Logic.Embedding.Set

/-!
# Erdős–Hajnal for patterns on at most four vertices

For every finite forbidden graph `H` with at most four vertices and every
finite `H`-free host `G`, we prove `|V(G)| ≤ max(α(G), ω(G))^3`.  Consequently
the exact lower-bound predicate of `Submission.Spec` holds for `c = 1/3` at
every order, and hence its existential conclusion holds for all such `H`.
The host-order theorem also allows vertex types in arbitrary universes.

The argument is elementary. A kernel-checked Boolean enumeration classifies
labeled four-vertex graphs into those with a universal or isolated vertex,
`P4`, `C4`, and `2K2`, up to isomorphism. Three-vertex remainders are complete,
empty, or induced subgraphs of `P4`. Universal-root lifting, elementary
Ramsey recurrences, and the already-proved `P4` product bound handle the root
cases. For `C4`, a maximum independent set and its unordered pairs index a
cover by cliques; complements give `2K2`. An arbitrary small forbidden graph
is embedded inducedly into a graph on `Fin 4`.

Only `Submission.Erdos61Partial` is used from the submission, and the proof
is independent of the admitted declarations in its specification import. The
finite enumeration uses `decide`, not native evaluation or an external oracle.
The root-lifting and neighborhood-cover kernels are adapted from the archived
independently checked helpers; the unordered-pair cover follows the elementary
argument in `/workspace/eh_perfect_obstructions/REPORT.md`, §3A. No form of
the strong perfect graph theorem is used.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.haveILetI false

open Filter Finset SimpleGraph
open Erdos61Partial Combinatorics.Diagonal
universe u
namespace Erdos61Four

/-- Finite neighborhood, independent of a caller-supplied decidability instance. -/
noncomputable def neighborhood {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset V := by
  classical
  exact G.neighborFinset v

@[simp] theorem mem_neighborhood {V : Type*} [Fintype V] (G : SimpleGraph V) (v x : V) :
    x ∈ neighborhood G v ↔ G.Adj v x := by
  classical
  exact SimpleGraph.mem_neighborFinset G v x

/-- Closed finite neighborhood. -/
noncomputable def closedNeighborhood {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset V := by
  classical
  exact insert v (neighborhood G v)

/-- In every neighborhood, adjoining the center makes any clique one larger. -/
theorem neighborhood_clique_le {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    omegaOn G (neighborhood G v) + 1 ≤ G.cliqueNum := by
  classical
  obtain ⟨T, hTsub, hTclique, hTc⟩ := exists_clique_on G (neighborhood G v)
  have hvT : v ∉ T := by
    intro hv
    have hadj : G.Adj v v := (mem_neighborhood G v v).mp (hTsub hv)
    exact G.irrefl hadj
  have hIns : G.IsClique ((insert v T : Finset V) : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem (by simpa using hvT)]
    refine ⟨hTclique, ?_⟩
    intro x hx
    exact (mem_neighborhood G v x).mp (hTsub hx)
  have hle := hIns.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hvT, hTc] at hle
  omega

/-- A largest independent set dominates all vertices, giving the standard degree cover bound. -/
theorem card_le_indep_mul_closed {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hD : ∀ v, (closedNeighborhood G v).card ≤ D) :
    Fintype.card V ≤ G.indepNum * D := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hdom (x : V) : x ∈ S ∨ ∃ y ∈ S, G.Adj y x := by
    by_contra hn
    push Not at hn
    have hind : G.IsIndepSet ((insert x S : Finset V) : Set V) := by
      intro p hp q hq hpq hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hp hq
      rcases hp with rfl | hp
      · rcases hq with rfl | hq
        · exact G.irrefl hadj
        · exact hn.2 q hq hadj.symm
      · rcases hq with rfl | hq
        · exact hn.2 p hp hadj
        · exact hS.isIndepSet hp hq hpq hadj
    have hle := hind.card_le_indepNum
    rw [Finset.card_insert_of_notMem hn.1, hS.card_eq] at hle
    omega
  let U := S.biUnion (closedNeighborhood G)
  have hcover : (Finset.univ : Finset V) ⊆ U := by
    intro x hx
    rcases hdom x with hxS | ⟨y, hyS, hadj⟩
    · exact Finset.mem_biUnion.mpr ⟨x, hxS, by simp [closedNeighborhood]⟩
    · exact Finset.mem_biUnion.mpr ⟨y, hyS, by simp [closedNeighborhood, hadj]⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ ≤ U.card := Finset.card_le_card hcover
    _ ≤ S.card * D := Finset.card_biUnion_le_card_mul S _ D (fun v _ => hD v)
    _ = G.indepNum * D := by rw [hS.card_eq]

/-- Add one vertex adjacent to every old vertex. -/
def cone {U : Type*} (H : SimpleGraph U) : SimpleGraph (Option U) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => H.Adj a b
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro x
    cases x with
    | none => simp
    | some a => exact H.irrefl⟩

/-- The exact two-parameter cardinal bound for every finite H-free graph. -/
def InducedPowerBound {U : Type u} (H : SimpleGraph U) (a b : ℕ) : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (¬ ∃ e : U ↪ V, H = G.comap e) →
      Fintype.card V ≤ G.indepNum ^ a * G.cliqueNum ^ b

/-- A cone-free graph has an H-free induced graph in each vertex neighborhood. -/
theorem cone_free_neighborhood {U V : Type*} [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) (v : V)
    (hfree : ¬ ∃ e : Option U ↪ V, cone H = G.comap e) :
    ¬ ∃ f : U ↪ {x // x ∈ neighborhood G v},
      H = (G.induce (neighborhood G v : Set V)).comap f := by
  classical
  rintro ⟨f, hf⟩
  let f' : U ↪ V := f.trans (Function.Embedding.subtype (fun x => x ∈ neighborhood G v))
  have hv : v ∉ Set.range f' := by
    rintro ⟨i, hi⟩
    have hn : G.Adj v (f' i) := (mem_neighborhood G v (f' i)).mp (f i).property
    rw [hi] at hn
    exact G.irrefl hn
  let e : Option U ↪ V := f'.optionElim v hv
  apply hfree
  refine ⟨e, ?_⟩
  ext x y
  cases x with
  | none =>
    cases y with
    | none => simp [cone, e, Function.Embedding.optionElim]
    | some b =>
      have hn : G.Adj v (f' b) := (mem_neighborhood G v (f' b)).mp (f b).property
      simpa [cone, e, Function.Embedding.optionElim] using hn
  | some a =>
    cases y with
    | none =>
      have hn : G.Adj (f' a) v := ((mem_neighborhood G v (f' a)).mp (f a).property).symm
      simpa [cone, e, Function.Embedding.optionElim] using hn
    | some b =>
      have hab : H.Adj a b ↔ G.Adj (f' a) (f' b) := by
        rw [hf]
        rfl
      simpa [cone, e, Function.Embedding.optionElim] using hab

/--
Universal-root lifting.  The strict drop of the neighborhood clique number
absorbs the added root, which is why `b > 0` is required.
-/
theorem cone_power_bound {U : Type u} (H : SimpleGraph U) (a b : ℕ)
    (hb : 0 < b) (hH : InducedPowerBound H a b) :
    InducedPowerBound (cone H) (a + 1) b := by
  classical
  intro V inst G hfree
  have hcover : Fintype.card V ≤
      G.indepNum * (G.indepNum ^ a * G.cliqueNum ^ b) := by
    apply card_le_indep_mul_closed G
    intro v
    let S := neighborhood G v
    let G₀ := G.induce (S : Set V)
    have hfree₀ : ¬ ∃ e : U ↪ {x // x ∈ S}, H = G₀.comap e := by
      exact cone_free_neighborhood H G v hfree
    have hlocal := hH {x // x ∈ S} G₀ hfree₀
    have hsize : S.card ≤ G₀.indepNum ^ a * G₀.cliqueNum ^ b := by
      simpa only [Fintype.card_coe] using hlocal
    have hi : G₀.indepNum ≤ G.indepNum := by
      obtain ⟨T, hTs, hTi, hTc⟩ := exists_indep_on G S
      have ht := hTi.card_le_indepNum
      change T.card = G₀.indepNum at hTc
      omega
    have hw : G₀.cliqueNum < G.cliqueNum := by
      have ht := neighborhood_clique_le G v
      change G₀.cliqueNum + 1 ≤ G.cliqueNum at ht
      omega
    have hind : G.IsIndepSet (({v} : Finset V) : Set V) := by
      intro x hx y hy hxy hadj
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      subst x
      subst y
      exact G.irrefl hadj
    have ha : 0 < G.indepNum := by
      have ht := hind.card_le_indepNum
      simp only [Finset.card_singleton] at ht
      omega
    have hapow : 1 ≤ G.indepNum ^ a := Nat.one_le_pow a G.indepNum ha
    have hwpow : G₀.cliqueNum ^ b + 1 ≤ G.cliqueNum ^ b := by
      have ht := Nat.pow_lt_pow_left hw (by omega : b ≠ 0)
      omega
    have hN : S.card ≤ G.indepNum ^ a * G₀.cliqueNum ^ b :=
      hsize.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi a))
    have hv : v ∉ S := by simp [S]
    rw [closedNeighborhood, Finset.card_insert_of_notMem hv]
    calc
      S.card + 1 ≤ G.indepNum ^ a * G₀.cliqueNum ^ b + 1 := by omega
      _ ≤ G.indepNum ^ a * G₀.cliqueNum ^ b + G.indepNum ^ a := by omega
      _ = G.indepNum ^ a * (G₀.cliqueNum ^ b + 1) := by ring
      _ ≤ G.indepNum ^ a * G.cliqueNum ^ b := Nat.mul_le_mul_left _ hwpow
  calc
    Fintype.card V ≤ G.indepNum * (G.indepNum ^ a * G.cliqueNum ^ b) := hcover
    _ = G.indepNum ^ (a + 1) * G.cliqueNum ^ b := by
      rw [Nat.pow_succ]
      ac_rfl

/-- Complementation exchanges the two exponents of a hereditary power bound. -/
theorem power_bound_complement {U : Type u} (H : SimpleGraph U) (a b : ℕ)
    (hH : InducedPowerBound H a b) : InducedPowerBound Hᶜ b a := by
  classical
  intro V inst G hfree
  have hf : ¬ ∃ e : U ↪ V, H = Gᶜ.comap e := by
    rintro ⟨e, he⟩
    have hcontained : H ⊴ Gᶜ :=
      SimpleGraph.isIndContained_iff_exists_comap_eq.mpr ⟨e, he.symm⟩
    have hcontained' : Hᶜ ⊴ G := by
      simpa only [compl_compl] using hcontained.compl
    obtain ⟨e', he'⟩ := SimpleGraph.isIndContained_iff_exists_comap_eq.mp hcontained'
    exact hfree ⟨e', he'.symm⟩
  have h := hH V Gᶜ hf
  simpa only [SimpleGraph.indepNum_compl, SimpleGraph.cliqueNum_compl, Nat.mul_comm] using h

/-- Six bits encode the six unordered pairs of four labeled vertices. -/
def fourEdges (a b c d e f : Bool) (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1 ∧ a = true) ∨ (i = 0 ∧ j = 2 ∧ b = true) ∨
  (i = 0 ∧ j = 3 ∧ c = true) ∨ (i = 1 ∧ j = 2 ∧ d = true) ∨
  (i = 1 ∧ j = 3 ∧ e = true) ∨ (i = 2 ∧ j = 3 ∧ f = true)

def graph4 (a b c d e f : Bool) : SimpleGraph (Fin 4) where
  Adj i j := fourEdges a b c d e f i j ∨ fourEdges a b c d e f j i
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i; fin_cases i <;> simp [fourEdges]⟩

instance (a b c d e f : Bool) : DecidableRel (graph4 a b c d e f).Adj :=
  fun i j => by
    change Decidable (fourEdges a b c d e f i j ∨ fourEdges a b c d e f j i)
    unfold fourEdges
    infer_instance

/-- Labeled path and complete bipartite square. -/
def codePath : SimpleGraph (Fin 4) := graph4 true false false true false true
def square : SimpleGraph (Fin 4) := graph4 false true true true true false
def twoEdges : SimpleGraph (Fin 4) := graph4 true false false false false true
instance : DecidableRel codePath.Adj := inferInstanceAs (DecidableRel (graph4 _ _ _ _ _ _).Adj)
instance : DecidableRel square.Adj := inferInstanceAs (DecidableRel (graph4 _ _ _ _ _ _).Adj)
instance : DecidableRel twoEdges.Adj := inferInstanceAs (DecidableRel (graph4 _ _ _ _ _ _).Adj)

def permutations4 : List (Equiv.Perm (Fin 4)) :=
  ([0, 1, 2, 3] : List (Fin 4)).flatMap fun i =>
  ([1, 2, 3] : List (Fin 4)).flatMap fun j =>
  ([2, 3] : List (Fin 4)).map fun k =>
    (Equiv.swap 0 i).trans ((Equiv.swap 1 j).trans (Equiv.swap 2 k))

def relabelTest (G K : SimpleGraph (Fin 4)) [DecidableRel G.Adj] [DecidableRel K.Adj] : Bool :=
  permutations4.any fun e => decide (∀ i j, G.Adj i j ↔ K.Adj (e i) (e j))

def codeClass (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] : Prop :=
  (∃ v, ∀ w, v ≠ w → G.Adj v w) ∨
  (∃ v, ∀ w, ¬ G.Adj v w) ∨
  relabelTest G codePath = true ∨ relabelTest G square = true ∨
  relabelTest G twoEdges = true

theorem code_classified (a b c d e f : Bool) : codeClass (graph4 a b c d e f) := by
  unfold codeClass
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- Decoded adjacency determines every labeled graph. -/
theorem graph4_encoding (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    G = graph4 (decide (G.Adj 0 1)) (decide (G.Adj 0 2))
      (decide (G.Adj 0 3)) (decide (G.Adj 1 2))
      (decide (G.Adj 1 3)) (decide (G.Adj 2 3)) := by
  classical
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graph4, fourEdges, G.adj_comm] <;> exact G.adj_comm _ _

theorem codePath_eq_pathGraph : codePath = SimpleGraph.pathGraph 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [codePath, graph4, fourEdges, SimpleGraph.pathGraph_adj]

theorem twoEdges_eq_compl_square : twoEdges = squareᶜ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoEdges, square, graph4, fourEdges, SimpleGraph.compl_adj]

/-- A successful finite relabeling test gives an actual graph isomorphism. -/
theorem iso_of_relabelTest (G K : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    [DecidableRel K.Adj] (h : relabelTest G K = true) : Nonempty (G ≃g K) := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  have hp' : ∀ i j, G.Adj i j ↔ K.Adj (p i) (p j) := of_decide_eq_true hp
  have heq : G = K.comap p := by
    ext i j
    exact hp' i j
  rw [heq]
  exact ⟨SimpleGraph.Iso.comap p K⟩

/-- Up to relabeling, a four-vertex graph either has a universal/isolated
vertex, or is the path, the square, or the complement of the square. -/
theorem classify_fin4 (G : SimpleGraph (Fin 4)) :
    (∃ v, ∀ w, v ≠ w → G.Adj v w) ∨
    (∃ v, ∀ w, ¬ G.Adj v w) ∨
    Nonempty (G ≃g SimpleGraph.pathGraph 4) ∨
    Nonempty (G ≃g square) ∨ Nonempty (G ≃g squareᶜ) := by
  classical
  let a := decide (G.Adj 0 1)
  let b := decide (G.Adj 0 2)
  let c := decide (G.Adj 0 3)
  let d := decide (G.Adj 1 2)
  let e := decide (G.Adj 1 3)
  let f := decide (G.Adj 2 3)
  let H := graph4 a b c d e f
  have hGH : G = H := graph4_encoding G
  have hc := code_classified a b c d e f
  change codeClass H at hc
  unfold codeClass at hc
  rcases hc with h | h | h | h | h
  · left
    simpa only [hGH] using h
  · right; left
    simpa only [hGH] using h
  · right; right; left
    have ht := iso_of_relabelTest H codePath h
    simpa only [hGH, codePath_eq_pathGraph] using ht
  · right; right; right; left
    have ht := iso_of_relabelTest H square h
    simpa only [hGH] using ht
  · right; right; right; right
    have ht := iso_of_relabelTest H twoEdges h
    simpa only [hGH, twoEdges_eq_compl_square] using ht


/-- Three-bit encoding for the induced three-vertex remainder. -/
def threeEdges (a b c : Bool) (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1 ∧ a = true) ∨ (i = 0 ∧ j = 2 ∧ b = true) ∨
  (i = 1 ∧ j = 2 ∧ c = true)

def graph3 (a b c : Bool) : SimpleGraph (Fin 3) where
  Adj i j := threeEdges a b c i j ∨ threeEdges a b c j i
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i; fin_cases i <;> simp [threeEdges]⟩

instance (a b c : Bool) : DecidableRel (graph3 a b c).Adj :=
  fun i j => by
    change Decidable (threeEdges a b c i j ∨ threeEdges a b c j i)
    unfold threeEdges
    infer_instance

/-- Six embeddings realize all nonempty, noncomplete three-vertex patterns in P4. -/
def threeEmbeddings : List (Fin 3 ↪ Fin 4) :=
  [⟨![0,1,2], by decide⟩, ⟨![1,0,2], by decide⟩,
   ⟨![0,2,1], by decide⟩, ⟨![0,1,3], by decide⟩,
   ⟨![0,3,1], by decide⟩, ⟨![3,0,1], by decide⟩]

def threeTest (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] : Bool :=
  threeEmbeddings.any fun e => decide (∀ i j, G.Adj i j ↔ codePath.Adj (e i) (e j))

def threeCodeClass (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] : Prop :=
  (∀ i j, i ≠ j → G.Adj i j) ∨ (∀ i j, ¬ G.Adj i j) ∨ threeTest G = true

theorem three_code_classified (a b c : Bool) : threeCodeClass (graph3 a b c) := by
  unfold threeCodeClass
  cases a <;> cases b <;> cases c <;> decide

theorem graph3_encoding (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj] :
    G = graph3 (decide (G.Adj 0 1)) (decide (G.Adj 0 2))
      (decide (G.Adj 1 2)) := by
  classical
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graph3, threeEdges, G.adj_comm] <;> exact G.adj_comm _ _

theorem classify_fin3 (G : SimpleGraph (Fin 3)) :
    G = completeGraph (Fin 3) ∨ G = ⊥ ∨
      ∃ e : Fin 3 ↪ Fin 4, G = (SimpleGraph.pathGraph 4).comap e := by
  classical
  let a := decide (G.Adj 0 1)
  let b := decide (G.Adj 0 2)
  let c := decide (G.Adj 1 2)
  let H := graph3 a b c
  have hGH : G = H := graph3_encoding G
  have hc := three_code_classified a b c
  change threeCodeClass H at hc
  unfold threeCodeClass at hc
  rcases hc with h | h | h
  · left
    rw [hGH]
    ext x y
    change H.Adj x y ↔ x ≠ y
    exact ⟨fun ht => ht.ne, h x y⟩
  · right; left
    rw [hGH]
    ext x y
    change H.Adj x y ↔ False
    exact ⟨h x y, False.elim⟩
  · right; right
    obtain ⟨e, _, he⟩ := List.any_eq_true.mp h
    have he' : ∀ i j, H.Adj i j ↔ codePath.Adj (e i) (e j) := of_decide_eq_true he
    refine ⟨e, ?_⟩
    rw [hGH, ← codePath_eq_pathGraph]
    ext i j
    exact he' i j

/-- Every graph on three arbitrary vertices is complete, empty, or an
induced subgraph of P4; the conclusion includes relabeling. -/
theorem classify_three {U : Type*} [Fintype U] (H : SimpleGraph U)
    (hU : Fintype.card U = 3) :
    H = completeGraph U ∨ H = ⊥ ∨
      ∃ e : U ↪ Fin 4, H = (SimpleGraph.pathGraph 4).comap e := by
  classical
  let e : U ≃ Fin 3 := (Fintype.equivFin U).trans (finCongr hU)
  let J : SimpleGraph (Fin 3) := H.comap e.symm
  have he : H = J.comap e := by
    ext x y
    simp [J]
  rcases classify_fin3 J with h | h | ⟨f, hf⟩
  · left
    rw [he, h, SimpleGraph.comap_top e.injective]
  · right; left
    rw [he, h, SimpleGraph.comap_bot]
  · right; right
    refine ⟨e.toEmbedding.trans f, ?_⟩
    calc
      H = J.comap e := he
      _ = ((SimpleGraph.pathGraph 4).comap f).comap e := by rw [hf]
      _ = (SimpleGraph.pathGraph 4).comap (e.toEmbedding.trans f) := rfl

/-- The absence of an induced complete graph bounds clique number, for any finite host. -/
theorem complete_free_clique_lt {U V : Type*} [Fintype U] [Fintype V]
    (G : SimpleGraph V)
    (hfree : ¬ ∃ g : U ↪ V, completeGraph U = G.comap g) :
    G.cliqueNum < Fintype.card U := by
  classical
  by_contra hnot
  have hcard : Fintype.card U ≤ G.cliqueNum := by omega
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  have hcardS : Fintype.card U ≤ S.card := by simpa [hS.card_eq] using hcard
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hcardS
  apply hfree
  refine ⟨g, ?_⟩
  ext x y
  change (x ≠ y) ↔ G.Adj (g x) (g y)
  constructor
  · intro hxy
    apply hS.isClique (hg (Set.mem_range_self x)) (hg (Set.mem_range_self y))
    exact g.injective.ne hxy
  · intro hadj hxy
    subst y
    exact G.irrefl hadj

/-- Triangle-free hosts obey n ≤ α²ω, without an asymptotic threshold. -/
theorem triangle_free_power {U : Type u} [Fintype U] (hU : Fintype.card U = 3) :
    InducedPowerBound (completeGraph U) 2 1 := by
  classical
  intro V inst G hfree
  have hBlt : G.cliqueNum < 3 := by
    simpa only [hU] using complete_free_clique_lt G hfree
  have hNind (v : V) : G.IsIndepSet ((neighborhood G v : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    have hsub : ({x,y} : Finset V) ⊆ neighborhood G v := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hx, hy⟩
    have hc : G.IsClique (({x,y} : Finset V) : Set V) := by
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => hadj
    have hlocal := card_le_omegaOn G (neighborhood G v) {x,y} hsub hc
    have hcenter := neighborhood_clique_le G v
    rw [Finset.card_pair hxy] at hlocal
    omega
  by_cases hv : Nonempty V
  · letI : Nonempty V := hv
    obtain ⟨v⟩ := hv
    have ha : 1 ≤ G.indepNum := SimpleGraph.indepNum_pos
    have hb : 1 ≤ G.cliqueNum := by
      have hc : G.IsClique (({v} : Finset V) : Set V) := by simp
      simpa using hc.card_le_cliqueNum
    have hcover : Fintype.card V ≤ G.indepNum * (G.indepNum + 1) := by
      apply card_le_indep_mul_closed G
      intro x
      have h := (hNind x).card_le_indepNum
      have hx : x ∉ neighborhood G x := by simp
      rw [closedNeighborhood, Finset.card_insert_of_notMem hx]
      omega
    by_cases hb2 : 2 ≤ G.cliqueNum
    · have hcmp : G.indepNum + 1 ≤ G.indepNum * G.cliqueNum := by
        have hm := Nat.mul_le_mul_left G.indepNum hb2
        nlinarith
      calc
        Fintype.card V ≤ G.indepNum * (G.indepNum + 1) := hcover
        _ ≤ G.indepNum * (G.indepNum * G.cliqueNum) := Nat.mul_le_mul_left _ hcmp
        _ = G.indepNum ^ 2 * G.cliqueNum ^ 1 := by ring
    · have hb1 : G.cliqueNum = 1 := by omega
      have hEmpty : G.IsIndepSet ((Finset.univ : Finset V) : Set V) := by
        intro x hx y hy hxy hadj
        have hc : G.IsClique (({x,y} : Finset V) : Set V) := by
          rw [Finset.coe_pair, SimpleGraph.isClique_pair]
          exact fun _ => hadj
        have hh := hc.card_le_cliqueNum
        rw [Finset.card_pair hxy, hb1] at hh
        omega
      have hn : Fintype.card V ≤ G.indepNum := by simpa using hEmpty.card_le_indepNum
      have hs : G.indepNum ≤ G.indepNum ^ 2 := by
        have hh := Nat.mul_le_mul_left G.indepNum ha
        nlinarith
      simpa [hb1] using hn.trans hs
  · have hzero : Fintype.card V = 0 :=
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hv)
    simp [hzero]

/-- Induced subpatterns inherit any hereditary cardinal bound. -/
theorem power_bound_of_induced {U W : Type u} (H : SimpleGraph U) (K : SimpleGraph W)
    (e : U ↪ W) (he : H = K.comap e) (a b : ℕ)
    (hK : InducedPowerBound K a b) : InducedPowerBound H a b := by
  intro V inst G hfree
  apply hK V G
  rintro ⟨f, hf⟩
  apply hfree
  refine ⟨e.trans f, ?_⟩
  calc
    H = K.comap e := he
    _ = (G.comap f).comap e := by rw [hf]
    _ = G.comap (e.trans f) := rfl

/-- Isomorphic forbidden patterns have the same off-diagonal power bounds. -/
theorem power_bound_of_iso {U W : Type u} (H : SimpleGraph U) (K : SimpleGraph W)
    (e : H ≃g K) (a b : ℕ) (hH : InducedPowerBound H a b) :
    InducedPowerBound K a b := by
  intro V inst G hfree
  apply hH V G
  rintro ⟨g, hg⟩
  have hHsub : H ⊴ G := SimpleGraph.isIndContained_iff_exists_comap_eq.mpr ⟨g, hg.symm⟩
  have hKsub : K ⊴ G := e.symm.isIndContained.trans hHsub
  obtain ⟨g', hg'⟩ := SimpleGraph.isIndContained_iff_exists_comap_eq.mp hKsub
  exact hfree ⟨g', hg'.symm⟩

/-- The product bound transfers to every induced subgraph of P4. -/
theorem sub_p4_power {U : Type u} (H : SimpleGraph U)
    (hsub : ∃ e : U ↪ Fin 4, H = (SimpleGraph.pathGraph 4).comap e) :
    InducedPowerBound H 1 1 := by
  intro V inst G hfree
  have hP : ¬ ∃ e : Fin 4 ↪ V, SimpleGraph.pathGraph 4 = G.comap e := by
    rintro ⟨e, he⟩
    obtain ⟨f, hf⟩ := hsub
    apply hfree
    refine ⟨f.trans e, ?_⟩
    calc
      H = (SimpleGraph.pathGraph 4).comap f := hf
      _ = (G.comap e).comap f := by rw [he]
      _ = G.comap (f.trans e) := rfl
  simpa only [pow_one] using p4_card_bound G hP

/-- Isomorphic forbidden patterns have identical formal lower-bound predicates. -/
theorem lower_bound_of_iso {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (H : SimpleGraph U) (K : SimpleGraph W)
    (e : H ≃g K) (f : ℕ → ℝ)
    (h : Erdos61.IsErdosHajnalLowerBound H f) :
    Erdos61.IsErdosHajnalLowerBound K f := by
  unfold Erdos61.IsErdosHajnalLowerBound at h ⊢
  filter_upwards [h] with n hn
  intro G hfree
  apply hn G
  rintro ⟨g, hg⟩
  have hH : H ⊴ G := SimpleGraph.isIndContained_iff_exists_comap_eq.mpr ⟨g, hg.symm⟩
  have hK : K ⊴ G := e.symm.isIndContained.trans hH
  obtain ⟨g', hg'⟩ := SimpleGraph.isIndContained_iff_exists_comap_eq.mp hK
  exact hfree ⟨g', hg'.symm⟩

/-- Every lower bound transfers down to induced subpatterns. -/
theorem lower_bound_of_induced {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (H : SimpleGraph U) (K : SimpleGraph W)
    (e : U ↪ W) (he : H = K.comap e) (f : ℕ → ℝ)
    (h : Erdos61.IsErdosHajnalLowerBound K f) :
    Erdos61.IsErdosHajnalLowerBound H f := by
  unfold Erdos61.IsErdosHajnalLowerBound at h ⊢
  filter_upwards [h] with n hn
  intro G hfree
  apply hn G
  rintro ⟨g, hg⟩
  apply hfree
  refine ⟨e.trans g, ?_⟩
  calc
    H = K.comap e := he
    _ = (G.comap g).comap e := by rw [hg]
    _ = G.comap (e.trans g) := rfl

/-- Isomorphism is an exact equivalence of the formal lower-bound predicate. -/
theorem lower_bound_iso_iff {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (H : SimpleGraph U) (K : SimpleGraph W)
    (e : H ≃g K) (f : ℕ → ℝ) :
    Erdos61.IsErdosHajnalLowerBound H f ↔ Erdos61.IsErdosHajnalLowerBound K f :=
  ⟨lower_bound_of_iso H K e f, lower_bound_of_iso K H e.symm f⟩

/-- The same transfer stated directly for an arbitrary relabeling equivalence. -/
theorem lower_bound_comap_equiv {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (K : SimpleGraph W) (e : U ≃ W) (f : ℕ → ℝ) :
    Erdos61.IsErdosHajnalLowerBound (K.comap e) f ↔ Erdos61.IsErdosHajnalLowerBound K f :=
  lower_bound_iso_iff (K.comap e) K (SimpleGraph.Iso.comap e K) f

/-- Complementation transfers induced-freeness. -/
theorem free_complement {U V : Type*} (H : SimpleGraph U) (G : SimpleGraph V)
    (hfree : ¬ ∃ e : U ↪ V, H = G.comap e) :
    ¬ ∃ e : U ↪ V, Hᶜ = Gᶜ.comap e := by
  rintro ⟨e, he⟩
  have hh : Hᶜ ⊴ Gᶜ := SimpleGraph.isIndContained_iff_exists_comap_eq.mpr ⟨e, he.symm⟩
  have hh' : H ⊴ G := by simpa only [compl_compl] using hh.compl
  obtain ⟨f, hf⟩ := SimpleGraph.isIndContained_iff_exists_comap_eq.mp hh'
  exact hfree ⟨f, hf.symm⟩

/-- Induced-freeness transfers from a pattern to any isomorphic pattern. -/
theorem free_of_iso {U W V : Type*} (H : SimpleGraph U) (K : SimpleGraph W)
    (e : H ≃g K) (G : SimpleGraph V)
    (hfree : ¬ ∃ f : U ↪ V, H = G.comap f) :
    ¬ ∃ f : W ↪ V, K = G.comap f := by
  rintro ⟨f, hf⟩
  have hK : K ⊴ G := SimpleGraph.isIndContained_iff_exists_comap_eq.mpr ⟨f, hf.symm⟩
  have hH : H ⊴ G := e.isIndContained.trans hK
  obtain ⟨g, hg⟩ := SimpleGraph.isIndContained_iff_exists_comap_eq.mp hH
  exact hfree ⟨g, hg.symm⟩

/-- Four distinct vertices with exactly the four cross edges form an induced square. -/
theorem induced_square_of_biclique {V : Type*} (G : SimpleGraph V) (i j x y : V)
    (hij : i ≠ j) (hxy : x ≠ y) (hij0 : ¬ G.Adj i j) (hxy0 : ¬ G.Adj x y)
    (hix : G.Adj i x) (hiy : G.Adj i y) (hjx : G.Adj j x) (hjy : G.Adj j y) :
    ∃ e : Fin 4 ↪ V, square = G.comap e := by
  classical
  have hix_ne : i ≠ x := hix.ne
  have hiy_ne : i ≠ y := hiy.ne
  have hjx_ne : j ≠ x := hjx.ne
  have hjy_ne : j ≠ y := hjy.ne
  have hji0 : ¬ G.Adj j i := fun h => hij0 h.symm
  have hyx0 : ¬ G.Adj y x := fun h => hxy0 h.symm
  let f : Fin 4 → V := ![i,j,x,y]
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f, eq_comm]
  let e : Fin 4 ↪ V := ⟨f, hf⟩
  refine ⟨e, ?_⟩
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [square, graph4, fourEdges, e, f, hij0, hji0, hxy0, hyx0,
      hix, hix.symm, hiy, hiy.symm, hjx, hjx.symm, hjy, hjy.symm]

/-- Maximum independent-set exchange: if S sees I only inside X, then |S|≤|X|. -/
theorem stable_neighborhood_deficit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (I X S : Finset V)
    (hI : G.IsMaximumIndepSet I) (hX : X ⊆ I)
    (hSI : Disjoint S I) (hS : G.IsIndepSet (S : Set V))
    (hcross : ∀ u ∈ S, ∀ v ∈ I \ X, ¬ G.Adj u v) :
    S.card ≤ X.card := by
  have hInd : G.IsIndepSet (((I \ X) ∪ S : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hI.isIndepSet (Finset.mem_sdiff.mp ha).1 (Finset.mem_sdiff.mp hb).1 hab
    · intro hadj
      exact hcross b hb a ha hadj.symm
    · exact hcross a ha b hb
    · exact hS ha hb hab
  have hd : Disjoint (I \ X) S := by
    apply Finset.disjoint_left.mpr
    intro z hz hzS
    exact (Finset.disjoint_left.mp hSI) hzS (Finset.mem_sdiff.mp hz).1
  have hbound := hI.maximum ((I \ X) ∪ S) hInd
  rw [Finset.card_union_of_disjoint hd] at hbound
  have hcard := Finset.card_sdiff_add_card_eq_card hX
  omega

/-- Vertices outside I whose only neighbor in I is i. -/
noncomputable def uniqueNeighborPart {V : Type*} [Fintype V]
    (G : SimpleGraph V) (I : Finset V) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x ∉ I ∧ G.Adj i x ∧
    ∀ j ∈ I, G.Adj j x → j = i)

/-- Common neighbors, empty if the two labels coincide. -/
noncomputable def commonPart {V : Type*} [Fintype V]
    (G : SimpleGraph V) (i j : V) : Finset V := by
  classical
  exact if i = j then ∅ else Finset.univ.filter (fun x => G.Adj i x ∧ G.Adj j x)

/-- The unique-neighbor part is a clique by a maximum-independent-set exchange. -/
theorem unique_part_clique {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) (hI : G.IsMaximumIndepSet I) (i : V) (hi : i ∈ I) :
    G.IsClique (uniqueNeighborPart G I i : Set V) := by
  classical
  intro x hx y hy hxy
  have hx' : x ∉ I ∧ G.Adj i x ∧ ∀ j ∈ I, G.Adj j x → j = i := by
    simpa [uniqueNeighborPart] using hx
  have hy' : y ∉ I ∧ G.Adj i y ∧ ∀ j ∈ I, G.Adj j y → j = i := by
    simpa [uniqueNeighborPart] using hy
  by_contra hnon
  let S : Finset V := {x,y}
  have hSI : Disjoint S I := by
    simp [S, Finset.disjoint_insert_left, hx'.1, hy'.1]
  have hind : G.IsIndepSet (S : Set V) := by
    intro u hu v hv huv hadj
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.irrefl hadj
    · exact hnon hadj
    · exact hnon hadj.symm
    · exact G.irrefl hadj
  have hcross : ∀ u ∈ S, ∀ v ∈ I \ ({i} : Finset V), ¬ G.Adj u v := by
    intro u hu v hv hadj
    have hvI : v ∈ I := (Finset.mem_sdiff.mp hv).1
    have hvne : v ≠ i := by simpa using (Finset.mem_sdiff.mp hv).2
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hvne (hx'.2.2 v hvI hadj.symm)
    · exact hvne (hy'.2.2 v hvI hadj.symm)
  have hdef := stable_neighborhood_deficit G I {i} S hI (by simp [hi]) hSI hind hcross
  have hcard : S.card = 2 := by simp [S, hxy]
  simp [hcard] at hdef

/-- In a square-free graph, common neighbors of distinct nonadjacent vertices form a clique. -/
theorem common_part_clique {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, square = G.comap e)
    (i j : V) (hij : i ≠ j) (hij0 : ¬ G.Adj i j) :
    G.IsClique (commonPart G i j : Set V) := by
  classical
  intro x hx y hy hxy
  have hx' : G.Adj i x ∧ G.Adj j x := by simpa [commonPart, hij] using hx
  have hy' : G.Adj i y ∧ G.Adj j y := by simpa [commonPart, hij] using hy
  by_contra hxy0
  exact hfree (induced_square_of_biclique G i j x y hij hxy hij0 hxy0
    hx'.1 hy'.1 hx'.2 hy'.2)

/-- A maximum independent set dominates every vertex. -/
theorem maximum_indep_dominates {V : Type*} [Fintype V] (G : SimpleGraph V)
    (I : Finset V) (hI : G.IsMaximumIndepSet I) (x : V) :
    x ∈ I ∨ ∃ i ∈ I, G.Adj i x := by
  classical
  by_contra hn
  push Not at hn
  have hind : G.IsIndepSet ((insert x I : Finset V) : Set V) := by
    intro p hp q hq hpq hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hp hq
    rcases hp with rfl | hp
    · rcases hq with rfl | hq
      · exact G.irrefl hadj
      · exact hn.2 q hq hadj.symm
    · rcases hq with rfl | hq
      · exact hn.2 p hp hadj
      · exact hI.isIndepSet hp hq hpq hadj
  have hle := hI.maximum (insert x I) hind
  rw [Finset.card_insert_of_notMem hn.1] at hle
  omega

/-- If both homogeneous-set numbers are at most one, there is at most one vertex. -/
theorem card_le_one_of_both_numbers {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ha : G.indepNum ≤ 1) (hb : G.cliqueNum ≤ 1) : Fintype.card V ≤ 1 := by
  classical
  apply Fintype.card_le_one_iff.mpr
  intro x y
  by_contra hxy
  by_cases hadj : G.Adj x y
  · have hc : G.IsClique (({x,y} : Finset V) : Set V) := by
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => hadj
    have h := hc.card_le_cliqueNum
    rw [Finset.card_pair hxy] at h
    omega
  · have hc : Gᶜ.IsClique (({x,y} : Finset V) : Set V) := by
      rw [Finset.coe_pair, SimpleGraph.isClique_pair]
      intro _
      exact (SimpleGraph.compl_adj G x y).mpr ⟨hxy, hadj⟩
    have h := hc.card_le_cliqueNum
    rw [Finset.card_pair hxy, SimpleGraph.cliqueNum_compl] at h
    omega

/-- Common neighborhood of a finite set of vertices. -/
noncomputable def commonOfSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∀ i ∈ S, G.Adj i x)

/-- Covering estimate indexed by unordered pairs. -/
theorem square_card_choose {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, square = G.comap e) :
    Fintype.card V ≤ G.indepNum +
      (G.indepNum + Nat.choose G.indepNum 2) * G.cliqueNum := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  have hIcard := G.maximumIndepSet_card_eq_indepNum I hI
  let U := I.biUnion (uniqueNeighborPart G I)
  let P := I.powersetCard 2
  let W := P.biUnion (commonOfSet G)
  have hU : U.card ≤ I.card * G.cliqueNum := by
    apply Finset.card_biUnion_le_card_mul
    intro i hi
    exact (unique_part_clique G I hI i hi).card_le_cliqueNum
  have hW : W.card ≤ (Nat.choose I.card 2) * G.cliqueNum := by
    have hW' : W.card ≤ P.card * G.cliqueNum := by
      apply Finset.card_biUnion_le_card_mul
      intro S hSP
      have hs : S ⊆ I ∧ S.card = 2 := Finset.mem_powersetCard.mp hSP
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs.2
      have hi : i ∈ I := hs.1 (by simp)
      have hj : j ∈ I := hs.1 (by simp)
      have hij0 : ¬ G.Adj i j := hI.isIndepSet hi hj hij
      have hpart : G.IsClique (commonOfSet G {i,j} : Set V) := by
        intro x hx y hy hxy
        have hx' : G.Adj i x ∧ G.Adj j x := by simpa [commonOfSet] using hx
        have hy' : G.Adj i y ∧ G.Adj j y := by simpa [commonOfSet] using hy
        have hx'' : x ∈ commonPart G i j := by simp [commonPart, hij, hx'.1, hx'.2]
        have hy'' : y ∈ commonPart G i j := by simp [commonPart, hij, hy'.1, hy'.2]
        exact common_part_clique G hfree i j hij hij0 hx'' hy'' hxy
      exact hpart.card_le_cliqueNum
    simpa [P, Finset.card_powersetCard] using hW'
  have hcover : (Finset.univ : Finset V) ⊆ I ∪ (U ∪ W) := by
    intro x hx
    rcases maximum_indep_dominates G I hI x with hxI | ⟨i, hi, hix⟩
    · exact Finset.mem_union_left _ hxI
    · by_cases hxI : x ∈ I
      · exact Finset.mem_union_left _ hxI
      · by_cases hj : ∃ j ∈ I, j ≠ i ∧ G.Adj j x
        · obtain ⟨j, hjI, hji, hjx⟩ := hj
          have hij : i ≠ j := hji.symm
          have hpairP : ({i,j} : Finset V) ∈ P := by
            apply Finset.mem_powersetCard.mpr
            constructor
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hi
              · exact hjI
            · exact Finset.card_pair hij
          have hxpart : x ∈ commonOfSet G {i,j} := by simp [commonOfSet, hix, hjx]
          have hxW : x ∈ W := Finset.mem_biUnion.mpr ⟨{i,j}, hpairP, hxpart⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ hxW)
        · have hunique : ∀ j ∈ I, G.Adj j x → j = i := by
            intro j hjI hjx
            by_contra hne
            exact hj ⟨j, hjI, hne, hjx⟩
          have hxpart : x ∈ uniqueNeighborPart G I i := by
            simp [uniqueNeighborPart, hxI, hix]
            exact hunique
          have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨i, hi, hxpart⟩
          exact Finset.mem_union_right _ (Finset.mem_union_left _ hxU)
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ ≤ (I ∪ (U ∪ W)).card := Finset.card_le_card hcover
    _ ≤ I.card + (U.card + W.card) := by
      have h1 := Finset.card_union_le I (U ∪ W)
      have h2 := Finset.card_union_le U W
      omega
    _ ≤ I.card + (I.card * G.cliqueNum + Nat.choose I.card 2 * G.cliqueNum) := by omega
    _ = G.indepNum + (G.indepNum + Nat.choose G.indepNum 2) * G.cliqueNum := by
      rw [hIcard]; ring

/-- The simple numerical inequality behind the sharp cubic square bound. -/
theorem square_cover_le_cube (m : ℕ) (hm : 2 ≤ m) :
    m + (m + Nat.choose m 2) * m ≤ m ^ 3 := by
  have hdiv : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
  have hc : 2 * Nat.choose m 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' hdiv
  have hs : m * (m - 1) + m = m * m := by
    calc
      _ = m * ((m - 1) + 1) := by ring
      _ = m * m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have heq : 2 * (m + Nat.choose m 2) = m * m + m := by nlinarith
  have hmul := congrArg (fun t : ℕ => m * t) heq
  have hq : m + 2 ≤ m * m := by
    have hh := Nat.mul_le_mul_right m hm
    nlinarith
  have hq' := Nat.mul_le_mul_left m hq
  nlinarith

/-- Every square-free graph satisfies the constant-one cubic order bound. -/
theorem square_card_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, square = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  classical
  let m := max G.indepNum G.cliqueNum
  have ha : G.indepNum ≤ m := le_max_left _ _
  have hb : G.cliqueNum ≤ m := le_max_right _ _
  change Fintype.card V ≤ m ^ 3
  by_cases hv : Nonempty V
  · letI : Nonempty V := hv
    have hm : 0 < m := lt_of_lt_of_le SimpleGraph.indepNum_pos ha
    by_cases hm2 : 2 ≤ m
    · have hc : Nat.choose G.indepNum 2 ≤ Nat.choose m 2 := Nat.choose_le_choose 2 ha
      have hmul : (G.indepNum + Nat.choose G.indepNum 2) * G.cliqueNum ≤
          (m + Nat.choose m 2) * m := Nat.mul_le_mul (Nat.add_le_add ha hc) hb
      have hcover := square_card_choose G hfree
      have hnum := square_cover_le_cube m hm2
      omega
    · have hm1 : m = 1 := by omega
      have hcard : Fintype.card V ≤ 1 := card_le_one_of_both_numbers G (by omega) (by omega)
      simpa [hm1] using hcard
  · have hzero : Fintype.card V = 0 :=
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hv)
    simp [hzero]

/-- The same cubic bound for the complementary two-edge pattern. -/
theorem two_edges_card_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : Fin 4 ↪ V, squareᶜ = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  classical
  have hf : ¬ ∃ e : Fin 4 ↪ V, square = Gᶜ.comap e := by
    rintro ⟨e, he⟩
    have hh : square ⊴ Gᶜ := SimpleGraph.isIndContained_iff_exists_comap_eq.mpr ⟨e, he.symm⟩
    have hh' : squareᶜ ⊴ G := by simpa only [compl_compl] using hh.compl
    obtain ⟨f, hf⟩ := SimpleGraph.isIndContained_iff_exists_comap_eq.mp hh'
    exact hfree ⟨f, hf.symm⟩
  have h := square_card_three Gᶜ hf
  simpa only [SimpleGraph.cliqueNum_compl, SimpleGraph.indepNum_compl, max_comm] using h

/-- Clique number is invariant under arbitrary graph isomorphism. -/
theorem cliqueNum_le_of_iso {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) : H.cliqueNum ≤ G.cliqueNum := by
  classical
  obtain ⟨S, hS⟩ := H.exists_isNClique_cliqueNum
  let T : Finset V := S.map e.toEquiv.toEmbedding
  have hT : G.IsClique (T : Set V) := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg e h)
    exact e.map_adj_iff.mpr (hS.isClique hi hj hij)
  have hh := hT.card_le_cliqueNum
  simpa only [T, Finset.card_map, hS.card_eq] using hh

theorem cliqueNum_eq_of_iso {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) : H.cliqueNum = G.cliqueNum :=
  le_antisymm (cliqueNum_le_of_iso e) (cliqueNum_le_of_iso e.symm)

/-- Independence number is invariant under arbitrary graph isomorphism. -/
theorem indepNum_le_of_iso {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) : H.indepNum ≤ G.indepNum := by
  classical
  obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum
  let T : Finset V := S.map e.toEquiv.toEmbedding
  have hT : G.IsIndepSet (T : Set V) := by
    intro x hx y hy hxy hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg e h)
    exact hS.isIndepSet hi hj hij (e.map_adj_iff.mp hadj)
  have hh := hT.card_le_indepNum
  simpa only [T, Finset.card_map, hS.card_eq] using hh

theorem indepNum_eq_of_iso {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (e : H ≃g G) : H.indepNum = G.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

/-- Elementary off-diagonal Ramsey estimate R(2,b) ≤ b. -/
theorem ramsey_two (b : ℕ) : HasRamseyProperty b 2 b := by
  induction b with
  | zero => exact hasRamseyProperty_zero_right 0 2
  | succ b ih =>
    have h : HasRamseyProperty (1 + b) 2 (b + 1) :=
      HasRamseyProperty.step (hasRamseyProperty_one_left (b + 1)) ih (by norm_num)
    intro m c W hW
    exact h c W (by omega)

/-- Elementary off-diagonal Ramsey estimate R(3,b) ≤ b². -/
theorem ramsey_three (b : ℕ) : HasRamseyProperty (b ^ 2) 3 b := by
  induction b with
  | zero =>
    change HasRamseyProperty 0 3 0
    exact hasRamseyProperty_zero_right 0 3
  | succ b ih =>
    have hb : HasRamseyProperty (b + 1) 2 (b + 1) := ramsey_two (b + 1)
    have h : HasRamseyProperty ((b + 1) + b ^ 2) 3 (b + 1) :=
      HasRamseyProperty.step hb ih (by omega : 1 ≤ b + 1)
    have hle : (b + 1) + b ^ 2 ≤ (b + 1) ^ 2 := by nlinarith
    intro m c W hW
    exact h c W (hle.trans hW)

/-- Ramsey property is symmetric under swapping the two colors. -/
theorem ramsey_symm {N s t : ℕ} (h : HasRamseyProperty N s t) :
    HasRamseyProperty N t s := by
  intro m c W hW
  rcases h (fun e => !(c e)) W hW with ⟨T, hTW, hTc, hmono⟩ | ⟨T, hTW, hTc, hmono⟩
  · right
    refine ⟨T, hTW, hTc, ?_⟩
    intro e he hc
    have heq := hmono e he hc
    simpa using heq
  · left
    refine ⟨T, hTW, hTc, ?_⟩
    intro e he hc
    have heq := hmono e he hc
    simpa using heq

/-- R(4, a+1) ≤ a³+1 for a≥3. -/
theorem ramsey_four_cubic (a : ℕ) (ha : 3 ≤ a) :
    HasRamseyProperty (a ^ 3 + 1) 4 (a + 1) := by
  induction a, ha using Nat.le_induction with
  | base =>
    have h23 : HasRamseyProperty 3 2 3 := ramsey_two 3
    have h32 : HasRamseyProperty 3 3 2 := ramsey_symm h23
    have h33 : HasRamseyProperty 6 3 3 :=
      HasRamseyProperty.step h23 h32 (by norm_num)
    have h42 : HasRamseyProperty 4 4 2 := ramsey_symm (ramsey_two 4)
    have h43 : HasRamseyProperty 10 4 3 :=
      HasRamseyProperty.step h33 h42 (by norm_num)
    have h34 : HasRamseyProperty 16 3 4 := by
      exact ramsey_three 4
    have h44 : HasRamseyProperty 26 4 4 :=
      HasRamseyProperty.step h34 h43 (by norm_num)
    intro m c W hW
    apply h44 c W
    norm_num at hW ⊢
    omega
  | succ a ha ih =>
    have hl : HasRamseyProperty ((a + 2) ^ 2) 3 (a + 2) := ramsey_three (a + 2)
    have hh : HasRamseyProperty ((a + 2) ^ 2 + (a ^ 3 + 1)) 4 (a + 2) :=
      HasRamseyProperty.step hl ih (Nat.one_le_pow _ _ (by omega))
    have hle : (a + 2) ^ 2 + (a ^ 3 + 1) ≤ (a + 1) ^ 3 + 1 := by
      nlinarith
    intro m c W hW
    exact hh c W (hle.trans hW)

/-- An off-diagonal Ramsey property on an arbitrary finite host. -/
theorem ramsey_global {V : Type*} [Fintype V] (G : SimpleGraph V)
    {N s t : ℕ} (hR : HasRamseyProperty N s t) (hsize : N ≤ Fintype.card V) :
    s ≤ G.indepNum ∨ t ≤ G.cliqueNum := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have hiso : G' ≃g G := SimpleGraph.Iso.comap e.symm G
  have h := ramsey_indep_or_clique G' hR hsize
  simpa only [indepNum_eq_of_iso hiso, cliqueNum_eq_of_iso hiso] using h

/-- The same alternative inside any induced finite vertex set. -/
theorem ramsey_on {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) {N s t : ℕ} (hR : HasRamseyProperty N s t) (hsize : N ≤ S.card) :
    s ≤ alphaOn G S ∨ t ≤ omegaOn G S := by
  classical
  change s ≤ (G.induce (S : Set V)).indepNum ∨ t ≤ (G.induce (S : Set V)).cliqueNum
  apply ramsey_global (G.induce (S : Set V)) hR
  change N ≤ Fintype.card {x // x ∈ S}
  simpa only [Fintype.card_coe] using hsize

/-- A cone over three independent vertices forces n≤αω². -/
theorem claw_cone_power {U : Type u} [Fintype U] (hU : Fintype.card U = 3) :
    InducedPowerBound (cone (⊥ : SimpleGraph U)) 1 2 := by
  classical
  intro V inst G hfree
  simp only [pow_one]
  apply card_le_indep_mul_closed G
  intro v
  let S := neighborhood G v
  let G₀ := G.induce (S : Set V)
  have hfree₀ : ¬ ∃ e : U ↪ {x // x ∈ S},
      (⊥ : SimpleGraph U) = G₀.comap e := by
    exact cone_free_neighborhood (⊥ : SimpleGraph U) G v hfree
  have hc := free_complement (⊥ : SimpleGraph U) G₀ hfree₀
  have he : (⊥ : SimpleGraph U)ᶜ = completeGraph U := by simp
  rw [he] at hc
  have ha : alphaOn G S < 3 := by
    have hh := complete_free_clique_lt G₀ᶜ hc
    simpa only [hU, SimpleGraph.cliqueNum_compl, alphaOn] using hh
  have hw : omegaOn G S + 1 ≤ G.cliqueNum := neighborhood_clique_le G v
  have hlt : S.card < G.cliqueNum ^ 2 := by
    by_contra hn
    have hh := ramsey_on G S (ramsey_three G.cliqueNum) (by omega)
    omega
  have hv : v ∉ S := by simp [S]
  rw [closedNeighborhood, Finset.card_insert_of_notMem hv]
  omega

/-- If the independence number is below |U|, no independent U-pattern occurs. -/
theorem empty_free_of_indep_lt {U V : Type*} [Fintype U] [Fintype V]
    (G : SimpleGraph V) (hlt : G.indepNum < Fintype.card U) :
    ¬ ∃ e : U ↪ V, (⊥ : SimpleGraph U) = G.comap e := by
  classical
  rintro ⟨e, he⟩
  let S : Finset V := Finset.univ.map e
  have hS : G.IsIndepSet (S : Set V) := by
    intro x hx y hy hxy hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    have hn : ¬ (⊥ : SimpleGraph U).Adj i j := by simp
    rw [he] at hn
    exact hn hadj
  have hc := hS.card_le_indepNum
  simp only [S, Finset.card_map, Finset.card_univ] at hc
  omega

/-- Any total exponent at most three yields the constant-one cubic bound. -/
theorem max_three_of_power {U : Type u} (H : SimpleGraph U) (a b : ℕ)
    (hsum : a + b ≤ 3) (hH : InducedPowerBound H a b)
    {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : U ↪ V, H = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  classical
  let m := max G.indepNum G.cliqueNum
  by_cases hv : Nonempty V
  · letI : Nonempty V := hv
    have hm : 0 < m := lt_of_lt_of_le (SimpleGraph.indepNum_pos) (le_max_left _ _)
    calc
      Fintype.card V ≤ G.indepNum ^ a * G.cliqueNum ^ b := hH V G hfree
      _ ≤ m ^ a * m ^ b := Nat.mul_le_mul
        (Nat.pow_le_pow_left (le_max_left _ _) a) (Nat.pow_le_pow_left (le_max_right _ _) b)
      _ = m ^ (a + b) := (Nat.pow_add _ _ _).symm
      _ ≤ m ^ 3 := Nat.pow_le_pow_right hm hsum
  · have hzero : Fintype.card V = 0 :=
      Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hv)
    simp [hzero]

/-- Complete four-vertex forbidden patterns satisfy n≤M³. -/
theorem complete_four_card_three {U : Type} [Fintype U] (hU : Fintype.card U = 4)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : U ↪ V, completeGraph U = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  classical
  have hb : G.cliqueNum < 4 := by simpa [hU] using complete_free_clique_lt G hfree
  by_cases ha : 3 ≤ G.indepNum
  · have hR : HasRamseyProperty (G.indepNum ^ 3 + 1) (G.indepNum + 1) 4 :=
      ramsey_symm (ramsey_four_cubic G.indepNum ha)
    have hn : Fintype.card V ≤ G.indepNum ^ 3 := by
      by_contra hnot
      have hsize : G.indepNum ^ 3 + 1 ≤ Fintype.card V := by omega
      have hh := ramsey_global G hR hsize
      omega
    exact hn.trans (Nat.pow_le_pow_left (le_max_left _ _) 3)
  · have hsmall : G.indepNum < Fintype.card (Fin 3) := by simp; omega
    have hfree₀ := empty_free_of_indep_lt (U := Fin 3) G hsmall
    have hp := power_bound_complement (completeGraph (Fin 3)) 2 1
      (triangle_free_power (by simp))
    have he : (completeGraph (Fin 3))ᶜ = (⊥ : SimpleGraph (Fin 3)) := by simp
    rw [he] at hp
    exact max_three_of_power (⊥ : SimpleGraph (Fin 3)) 1 2 (by omega) hp G hfree₀

/-- A cone over a complete graph is complete. -/
theorem cone_complete {U : Type*} :
    cone (completeGraph U) = completeGraph (Option U) := by
  ext x y
  cases x <;> cases y <;> simp [cone]

/-- Universal-root four-vertex patterns satisfy the cubic order bound. -/
theorem universal_four_card_three {T : Type} [Fintype T] (H : SimpleGraph T)
    (hT : Fintype.card T = 4) (v : T) (hv : ∀ w, v ≠ w → H.Adj v w)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : T ↪ V, H = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  classical
  let U := {x : T // x ≠ v}
  let e : Option U ≃ T := Equiv.optionSubtypeNe v
  let J : SimpleGraph U := H.comap (fun x : U => x.val)
  have hU : Fintype.card U = 3 := by
    have he := Fintype.card_congr e
    simp only [Fintype.card_option, hT] at he
    omega
  have hgraph : cone J = H.comap e := by
    ext x y
    cases x with
    | none =>
      cases y with
      | none => simp [cone, e]
      | some b =>
        have h := hv b.val b.property.symm
        change True ↔ H.Adj v b.val
        exact ⟨fun _ => h, fun _ => trivial⟩
    | some a =>
      cases y with
      | none =>
        have h := (hv a.val a.property.symm).symm
        change True ↔ H.Adj a.val v
        exact ⟨fun _ => h, fun _ => trivial⟩
      | some b => rfl
  have hiso : cone J ≃g H := by
    rw [hgraph]
    exact SimpleGraph.Iso.comap e H
  rcases classify_three J hU with hcomp | hEmpty | hP
  · have hfreeJ : ¬ ∃ f : Option U ↪ V, cone J = G.comap f :=
      free_of_iso H (cone J) hiso.symm G hfree
    rw [hcomp, cone_complete] at hfreeJ
    have hOption : Fintype.card (Option U) = 4 := by simp [hU]
    exact complete_four_card_three hOption G hfreeJ
  · have hp : InducedPowerBound (cone J) 1 2 := by
      rw [hEmpty]
      exact claw_cone_power hU
    have hp' := power_bound_of_iso (cone J) H hiso 1 2 hp
    exact max_three_of_power H 1 2 (by omega) hp' G hfree
  · have hp : InducedPowerBound J 1 1 := sub_p4_power J hP
    have hp' := cone_power_bound J 1 1 (by omega) hp
    have hp'' := power_bound_of_iso (cone J) H hiso 2 1 hp'
    exact max_three_of_power H 2 1 (by omega) hp'' G hfree

/-- Isolated-root four-vertex patterns satisfy the cubic bound by complementation. -/
theorem isolated_four_card_three {T : Type} [Fintype T] (H : SimpleGraph T)
    (hT : Fintype.card T = 4) (v : T) (hv : ∀ w, ¬ H.Adj v w)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : T ↪ V, H = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  have hv' : ∀ w, v ≠ w → Hᶜ.Adj v w := by
    intro w hne
    exact (SimpleGraph.compl_adj H v w).mpr ⟨hne, hv w⟩
  have h := universal_four_card_three Hᶜ hT v hv' Gᶜ (free_complement H G hfree)
  simpa only [SimpleGraph.cliqueNum_compl, SimpleGraph.indepNum_compl, max_comm] using h

/-- Uniform cubic order bound for every forbidden graph on Fin 4. -/
theorem fin4_card_three (H : SimpleGraph (Fin 4)) {V : Type} [Fintype V]
    (G : SimpleGraph V) (hfree : ¬ ∃ e : Fin 4 ↪ V, H = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  classical
  rcases classify_fin4 H with h | h | h | h | h
  · obtain ⟨v, hv⟩ := h
    exact universal_four_card_three H (by simp) v hv G hfree
  · obtain ⟨v, hv⟩ := h
    exact isolated_four_card_three H (by simp) v hv G hfree
  · obtain ⟨e⟩ := h
    have hp : InducedPowerBound (SimpleGraph.pathGraph 4) 1 1 := by
      intro W inst F hf
      simpa only [pow_one] using p4_card_bound F hf
    have hp' := power_bound_of_iso (SimpleGraph.pathGraph 4) H e.symm 1 1 hp
    exact max_three_of_power H 1 1 (by omega) hp' G hfree
  · obtain ⟨e⟩ := h
    exact square_card_three G (free_of_iso H square e G hfree)
  · obtain ⟨e⟩ := h
    exact two_edges_card_three G (free_of_iso H squareᶜ e G hfree)

/-- Cubic order bound for every forbidden graph on at most four vertices,
with arbitrary finite type and arbitrary finite small-universe host. -/
theorem four_card_three_small {α : Type*} [Fintype α] (H : SimpleGraph α)
    (hcard : Fintype.card α ≤ 4) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ∃ e : α ↪ V, H = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  classical
  have hecard : Fintype.card α ≤ (Finset.univ : Finset (Fin 4)).card := by simpa using hcard
  obtain ⟨e, _⟩ := Function.Embedding.exists_of_card_le_finset hecard
  let K : SimpleGraph (Fin 4) := H.map e
  have he : H = K.comap e := by
    simpa only [K] using (SimpleGraph.comap_map_eq e H).symm
  have hfreeK : ¬ ∃ f : Fin 4 ↪ V, K = G.comap f := by
    rintro ⟨f, hf⟩
    apply hfree
    refine ⟨e.trans f, ?_⟩
    calc
      H = K.comap e := he
      _ = (G.comap f).comap e := by rw [hf]
      _ = G.comap (e.trans f) := rfl
  exact fin4_card_three K G hfreeK

/-- Explicit lower bound, valid for every order, for all forbidden patterns
on at most four vertices. -/
theorem four_all_orders {α : Type*} [Fintype α] (H : SimpleGraph α)
    (hcard : Fintype.card α ≤ 4) (n : ℕ) (G : SimpleGraph (Fin n))
    (hfree : ¬ ∃ e : α ↪ Fin n, H = G.comap e) :
    (n : ℝ) ^ ((3 : ℝ)⁻¹) ≤ G.indepNum ∨
      (n : ℝ) ^ ((3 : ℝ)⁻¹) ≤ G.cliqueNum := by
  let m := max G.indepNum G.cliqueNum
  have hn : n ≤ m ^ 3 := by
    simpa only [Fintype.card_fin] using four_card_three_small H hcard G hfree
  have hr : (n : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hn
  have hroot := Real.rpow_le_rpow (Nat.cast_nonneg n) hr
    (by positivity : (0 : ℝ) ≤ ((3 : ℝ)⁻¹))
  have hpow : ((m : ℝ) ^ 3) ^ ((3 : ℝ)⁻¹) = (m : ℝ) := by
    simpa only [Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (x := (m : ℝ)) (n := 3) (by positivity) (by norm_num))
  rw [hpow] at hroot
  simpa only [m, Nat.cast_max, le_max_iff] using hroot

/-- The specification's lower-bound predicate with the uniform exponent 1/3. -/
theorem four_formal_lower_bound {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hcard : Fintype.card α ≤ 4) :
    Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ)⁻¹)) := by
  unfold Erdos61.IsErdosHajnalLowerBound
  apply Filter.Eventually.of_forall
  intro n G hfree
  exact four_all_orders H hcard n G hfree

/-- Exact existential Erdős–Hajnal conclusion for every graph on at most four
vertices. This is a finite-order partial theorem, not the general conjecture. -/
theorem erdos_hajnal_le_four {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) (hcard : Fintype.card α ≤ 4) :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ c) :=
  ⟨(3 : ℝ)⁻¹, by norm_num, four_formal_lower_bound H hcard⟩

/-- The cubic order bound holds for every finite host type, in any universe. -/
theorem four_card_bound {α V : Type*} [Fintype α] [Fintype V] (H : SimpleGraph α)
    (hcard : Fintype.card α ≤ 4) (G : SimpleGraph V)
    (hfree : ¬ ∃ e : α ↪ V, H = G.comap e) :
    Fintype.card V ≤ (max G.indepNum G.cliqueNum) ^ 3 := by
  classical
  let f : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap f.symm
  have hiso : G' ≃g G := SimpleGraph.Iso.comap f.symm G
  have hfree' : ¬ ∃ e : α ↪ Fin (Fintype.card V), H = G'.comap e := by
    rintro ⟨e, he⟩
    apply hfree
    refine ⟨e.trans f.symm.toEmbedding, ?_⟩
    calc
      H = G'.comap e := he
      _ = G.comap (e.trans f.symm.toEmbedding) := rfl
  have hh := four_card_three_small H hcard G' hfree'
  simpa only [Fintype.card_fin, cliqueNum_eq_of_iso hiso, indepNum_eq_of_iso hiso] using hh

end Erdos61Four

/- Kernel axiom audit of each explicitly named declaration. -/
#print axioms Erdos61Four.neighborhood
#print axioms Erdos61Four.mem_neighborhood
#print axioms Erdos61Four.closedNeighborhood
#print axioms Erdos61Four.neighborhood_clique_le
#print axioms Erdos61Four.card_le_indep_mul_closed
#print axioms Erdos61Four.cone
#print axioms Erdos61Four.InducedPowerBound
#print axioms Erdos61Four.cone_free_neighborhood
#print axioms Erdos61Four.cone_power_bound
#print axioms Erdos61Four.power_bound_complement
#print axioms Erdos61Four.fourEdges
#print axioms Erdos61Four.graph4
#print axioms Erdos61Four.codePath
#print axioms Erdos61Four.square
#print axioms Erdos61Four.twoEdges
#print axioms Erdos61Four.permutations4
#print axioms Erdos61Four.relabelTest
#print axioms Erdos61Four.codeClass
#print axioms Erdos61Four.code_classified
#print axioms Erdos61Four.graph4_encoding
#print axioms Erdos61Four.codePath_eq_pathGraph
#print axioms Erdos61Four.twoEdges_eq_compl_square
#print axioms Erdos61Four.iso_of_relabelTest
#print axioms Erdos61Four.classify_fin4
#print axioms Erdos61Four.threeEdges
#print axioms Erdos61Four.graph3
#print axioms Erdos61Four.threeEmbeddings
#print axioms Erdos61Four.threeTest
#print axioms Erdos61Four.threeCodeClass
#print axioms Erdos61Four.three_code_classified
#print axioms Erdos61Four.graph3_encoding
#print axioms Erdos61Four.classify_fin3
#print axioms Erdos61Four.classify_three
#print axioms Erdos61Four.complete_free_clique_lt
#print axioms Erdos61Four.triangle_free_power
#print axioms Erdos61Four.power_bound_of_induced
#print axioms Erdos61Four.power_bound_of_iso
#print axioms Erdos61Four.sub_p4_power
#print axioms Erdos61Four.lower_bound_of_iso
#print axioms Erdos61Four.lower_bound_of_induced
#print axioms Erdos61Four.lower_bound_iso_iff
#print axioms Erdos61Four.lower_bound_comap_equiv
#print axioms Erdos61Four.free_complement
#print axioms Erdos61Four.free_of_iso
#print axioms Erdos61Four.induced_square_of_biclique
#print axioms Erdos61Four.stable_neighborhood_deficit
#print axioms Erdos61Four.uniqueNeighborPart
#print axioms Erdos61Four.commonPart
#print axioms Erdos61Four.unique_part_clique
#print axioms Erdos61Four.common_part_clique
#print axioms Erdos61Four.maximum_indep_dominates
#print axioms Erdos61Four.card_le_one_of_both_numbers
#print axioms Erdos61Four.commonOfSet
#print axioms Erdos61Four.square_card_choose
#print axioms Erdos61Four.square_cover_le_cube
#print axioms Erdos61Four.square_card_three
#print axioms Erdos61Four.two_edges_card_three
#print axioms Erdos61Four.cliqueNum_le_of_iso
#print axioms Erdos61Four.cliqueNum_eq_of_iso
#print axioms Erdos61Four.indepNum_le_of_iso
#print axioms Erdos61Four.indepNum_eq_of_iso
#print axioms Erdos61Four.ramsey_two
#print axioms Erdos61Four.ramsey_three
#print axioms Erdos61Four.ramsey_symm
#print axioms Erdos61Four.ramsey_four_cubic
#print axioms Erdos61Four.ramsey_global
#print axioms Erdos61Four.ramsey_on
#print axioms Erdos61Four.claw_cone_power
#print axioms Erdos61Four.empty_free_of_indep_lt
#print axioms Erdos61Four.max_three_of_power
#print axioms Erdos61Four.complete_four_card_three
#print axioms Erdos61Four.cone_complete
#print axioms Erdos61Four.universal_four_card_three
#print axioms Erdos61Four.isolated_four_card_three
#print axioms Erdos61Four.fin4_card_three
#print axioms Erdos61Four.four_card_three_small
#print axioms Erdos61Four.four_all_orders
#print axioms Erdos61Four.four_formal_lower_bound
#print axioms Erdos61Four.erdos_hajnal_le_four
#print axioms Erdos61Four.four_card_bound
#print axioms Erdos61Four.instDecidableRelFinOfNatNatAdjGraph4
#print axioms Erdos61Four.instDecidableRelFinOfNatNatAdjCodePath
#print axioms Erdos61Four.instDecidableRelFinOfNatNatAdjSquare
#print axioms Erdos61Four.instDecidableRelFinOfNatNatAdjTwoEdges
#print axioms Erdos61Four.instDecidableRelFinOfNatNatAdjGraph3
