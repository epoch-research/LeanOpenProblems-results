import Submission.Erdos61Join
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log

/-!
# Induced Erdős–Hajnal closure under substitution

For fixed finite patterns `F` and `B`, replacing an arbitrary vertex of `F`
by `B` preserves the exact eventual predicate in `Submission.Spec`. The proof
is noncircular: it assumes the predicate only for `F` and `B`. All embeddings
are induced.

For the explicit all-orders bound put `f = |F|`, `L = 2f+2`, and
`K = L + 2^f f! L^f`. If the inputs have cardinal bounds with exponents
`D,E`, the output satisfies `n ≤ K M^((f-1)D+E)`, where
`M=max(α(G),ω(G))`. The coefficient is absorbed by `ceil(log₂ K)` extra
powers, treating host orders zero and one separately.

The deterministic counting proof bounds each exact root-trace fiber using
`B`-freeness. In any set of size `k`, deleting one selected vertex from each
actual copy set leaves an `F`-free set; this yields a multiplicity-sensitive
subset double count. No disjointness or independence of overlapping copies is
assumed. A separate weighted packing lemma constructs pairwise disjoint actual
copies under a hereditary weighted-free-set cap; it is not a premise of the
closure theorem. The singleton outer pattern and empty inside pattern are
allowed. This closure theorem does not prove the unrestricted conjecture.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option linter.style.haveILetI false

open Finset SimpleGraph
open Erdos61Partial Erdos61Four Erdos61Join
open scoped BigOperators

namespace Erdos61Substitution

/-- Replace the vertex `none` of a rooted graph by `B`. -/
def substitute {U W : Type*} (F : SimpleGraph (Option U)) (B : SimpleGraph W) :
    SimpleGraph (U ⊕ W) where
  Adj x y := match x, y with
    | .inl a, .inl b => F.Adj (some a) (some b)
    | .inl a, .inr _ => F.Adj (some a) none
    | .inr _, .inl b => F.Adj none (some b)
    | .inr a, .inr b => B.Adj a b
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨by
    intro x
    cases x <;> simp [SimpleGraph.irrefl]⟩

/-- Decidable input adjacencies give decidable adjacency after substitution. -/
instance substitute_decidableAdj {U W : Type*} (F : SimpleGraph (Option U))
    (B : SimpleGraph W) [DecidableRel F.Adj] [DecidableRel B.Adj] :
    DecidableRel (substitute F B).Adj := by
  intro x y
  cases x <;> cases y <;> dsimp only [substitute] <;> infer_instance

/-- An induced labeled copy of the root-deleted graph, represented by a function. -/
def Anchor {U V : Type*} (F : SimpleGraph (Option U)) (G : SimpleGraph V)
    (a : U → V) : Prop :=
  Function.Injective a ∧ ∀ i j, F.Adj (some i) (some j) ↔ G.Adj (a i) (a j)

/-- The *exact*, disjoint trace fiber, empty if the anchor is not induced. -/
noncomputable def traceFiber {U V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph (Option U)) (G : SimpleGraph V) (a : U → V) : Finset V := by
  classical
  exact univ.filter fun x => Anchor F G a ∧ ∀ i, x ≠ a i ∧
    (F.Adj none (some i) ↔ G.Adj x (a i))

@[simp] theorem mem_traceFiber {U V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph (Option U)) (G : SimpleGraph V) (a : U → V) (x : V) :
    x ∈ traceFiber F G a ↔ Anchor F G a ∧ ∀ i, x ≠ a i ∧
      (F.Adj none (some i) ↔ G.Adj x (a i)) := by
  classical
  simp [traceFiber]

/-- With an explicitly induced anchor, its exact fiber is B-free. -/
theorem fiber_free_of_anchor {U W V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph (Option U)) (B : SimpleGraph W) (G : SimpleGraph V)
    (a : U → V) (ha : Anchor F G a)
    (hfree : ¬ ∃ e : U ⊕ W ↪ V, substitute F B = G.comap e) :
    ¬ ∃ e : W ↪ {x // x ∈ traceFiber F G a},
      B = (G.induce (traceFiber F G a : Set V)).comap e := by
  classical
  rintro ⟨e, he⟩
  let b : W → V := fun x => (e x).val
  have hb : Function.Injective b := fun x y h => e.injective (Subtype.ext h)
  have htrace (x : W) (i : U) : b x ≠ a i ∧
      (F.Adj none (some i) ↔ G.Adj (b x) (a i)) :=
    ((mem_traceFiber F G a (b x)).mp (e x).property).2 i
  let g : U ⊕ W ↪ V := {
    toFun := Sum.elim a b
    inj' := by
      intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (ha.1 h)
        | inr j => exact False.elim ((htrace j i).1 h.symm)
      | inr i =>
        cases y with
        | inl j => exact False.elim ((htrace i j).1 h)
        | inr j => exact congrArg Sum.inr (hb h)
  }
  apply hfree
  refine ⟨g, ?_⟩
  ext x y
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      change F.Adj (some i) (some j) ↔ G.Adj (a i) (a j)
      exact ha.2 i j
    | inr j =>
      change F.Adj (some i) none ↔ G.Adj (a i) (b j)
      simpa only [SimpleGraph.adj_comm] using (htrace j i).2
  | inr i =>
    cases y with
    | inl j =>
      change F.Adj none (some j) ↔ G.Adj (b i) (a j)
      exact (htrace i j).2
    | inr j =>
      have ht : B.Adj i j ↔ G.Adj (b i) (b j) := by rw [he]; rfl
      change B.Adj i j ↔ G.Adj (b i) (b j)
      exact ht

/-- Every trace fiber is bounded by the global homogeneous number. -/
theorem fiber_card_le {U W V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph (Option U)) (B : SimpleGraph W) (G : SimpleGraph V)
    (a : U → V) (E : ℕ) (hB : CardinalBound B 1 E)
    (hfree : ¬ ∃ e : U ⊕ W ↪ V, substitute F B = G.comap e) :
    (traceFiber F G a).card ≤ (max G.indepNum G.cliqueNum) ^ E := by
  classical
  by_cases ha : Anchor F G a
  · have hbfree := fiber_free_of_anchor F B G a ha hfree
    have h := cardinalBound_on B 1 E hB (G.induce (traceFiber F G a : Set V)) hbfree
    have hm : max (alphaOn G (traceFiber F G a)) (omegaOn G (traceFiber F G a)) ≤
        max G.indepNum G.cliqueNum :=
      max_le_max (alphaOn_le G _) (omegaOn_le G _)
    have hp := Nat.pow_le_pow_left hm E
    simp only [one_mul] at h
    change Fintype.card {x // x ∈ traceFiber F G a} ≤
      max (alphaOn G (traceFiber F G a)) (omegaOn G (traceFiber F G a)) ^ E at h
    rw [Fintype.card_coe] at h
    exact h.trans hp
  · have hz : traceFiber F G a = ∅ := by
      ext x
      simp [mem_traceFiber, ha]
    simp [hz]

/-- Labeled induced copies whose vertices lie in `S`. -/
def CopyIn {X V : Type*} (F : SimpleGraph X) (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ e : X ↪ V, (∀ x, e x ∈ S) ∧ F = G.comap e

/-- A supplied all-orders bound transfers to every induced subset. -/
theorem subset_card_of_free {X V : Type*} [Fintype V]
    (F : SimpleGraph X) (G : SimpleGraph V) (S : Finset V)
    (D : ℕ) (hF : CardinalBound F 1 D) (hfree : ¬ CopyIn F G S) :
    S.card ≤ (max G.indepNum G.cliqueNum) ^ D := by
  classical
  have hf : ¬ ∃ e : X ↪ {x // x ∈ S},
      F = (G.induce (S : Set V)).comap e := by
    rintro ⟨e, he⟩
    apply hfree
    let e' : X ↪ V := e.trans (Function.Embedding.subtype (fun x => x ∈ S))
    refine ⟨e', fun x => (e x).property, ?_⟩
    exact he
  have h := cardinalBound_on F 1 D hF (G.induce (S : Set V)) hf
  simp only [one_mul] at h
  change Fintype.card {x // x ∈ S} ≤ max (alphaOn G S) (omegaOn G S) ^ D at h
  rw [Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_left
    (max_le_max (alphaOn_le G S) (omegaOn_le G S)) D)

/-- Distinct vertex sets carrying an induced copy of the rooted pattern. -/
noncomputable def copySets {X V : Type*} [Fintype X] [Fintype V]
    (F : SimpleGraph X) (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard (Fintype.card X)).filter (CopyIn F G)

@[simp] theorem mem_copySets {X V : Type*} [Fintype X] [Fintype V]
    (F : SimpleGraph X) (G : SimpleGraph V) (S : Finset V) :
    S ∈ copySets F G ↔ S.card = Fintype.card X ∧ CopyIn F G S := by
  classical
  simp [copySets]

/-- The number of copy vertex sets is at most the number of anchors times
    the largest exact fiber. No automorphism factor is needed. -/
theorem copySets_card_le {U W V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph (Option U)) (B : SimpleGraph W) (G : SimpleGraph V)
    (E : ℕ) (hB : CardinalBound B 1 E)
    (hfree : ¬ ∃ e : U ⊕ W ↪ V, substitute F B = G.comap e) :
    (copySets F G).card ≤ (Fintype.card V) ^ (Fintype.card U) *
      (max G.indepNum G.cliqueNum) ^ E := by
  classical
  let cover : Finset (Finset V) :=
    (univ : Finset (U → V)).biUnion fun a =>
      (traceFiber F G a).image fun x => insert x (univ.image a)
  have hcover : copySets F G ⊆ cover := by
    intro S hS
    obtain ⟨hScard, e, heS, he⟩ := (mem_copySets F G S).mp hS
    let a : U → V := fun i => e (some i)
    have hedges (x y : Option U) : F.Adj x y ↔ G.Adj (e x) (e y) := by
      rw [he]
      rfl
    have ha : Anchor F G a := by
      constructor
      · intro i j hij
        exact Option.some.inj (e.injective hij)
      · intro i j
        exact hedges (some i) (some j)
    have hx : e none ∈ traceFiber F G a := by
      rw [mem_traceFiber]
      refine ⟨ha, ?_⟩
      intro i
      refine ⟨?_, hedges none (some i)⟩
      intro h
      have hh : (none : Option U) = some i := e.injective h
      cases hh
    have himage : (univ : Finset (Option U)).image e =
        insert (e none) (univ.image a) := by
      ext z
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨x, rfl⟩
        cases x with
        | none => exact Or.inl rfl
        | some i => exact Or.inr ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some i, rfl⟩
    have hES : (univ : Finset (Option U)).image e ⊆ S := by
      intro x hx'
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx'
      exact heS z
    have heq : (univ : Finset (Option U)).image e = S := by
      apply Finset.eq_of_subset_of_card_le hES
      rw [card_image_of_injective _ e.injective, card_univ, hScard]
    change S ∈ (univ : Finset (U → V)).biUnion _
    refine mem_biUnion.mpr ⟨a, mem_univ _, ?_⟩
    refine mem_image.mpr ⟨e none, hx, ?_⟩
    exact himage.symm.trans heq
  calc
    (copySets F G).card ≤ cover.card := card_le_card hcover
    _ ≤ (univ : Finset (U → V)).card * (max G.indepNum G.cliqueNum) ^ E := by
      apply card_biUnion_le_card_mul
      intro a _
      exact (card_image_le).trans (fiber_card_le F B G a E hB hfree)
    _ = (Fintype.card V) ^ (Fintype.card U) *
          (max G.indepNum G.cliqueNum) ^ E := by
      simp

/-- An induced copy gives an actual copy vertex set contained in `S`. -/
theorem copyIn_vertexSet {X V : Type*} [Fintype X] [Fintype V]
    (F : SimpleGraph X) (G : SimpleGraph V) (S : Finset V) (hcopy : CopyIn F G S) :
    ∃ A ∈ copySets F G, A ⊆ S := by
  classical
  obtain ⟨e, heS, he⟩ := hcopy
  let A := (univ : Finset X).image e
  have hAs : A ⊆ S := by
    intro x hx
    obtain ⟨z, _, rfl⟩ := mem_image.mp hx
    exact heS z
  have hAcard : A.card = Fintype.card X := by
    simp [A, card_image_of_injective _ e.injective]
  refine ⟨A, (mem_copySets F G A).mpr ⟨hAcard, ?_⟩, hAs⟩
  refine ⟨e, ?_, he⟩
  intro x
  exact mem_image.mpr ⟨x, mem_univ x, rfl⟩

/-- If every pattern-free subset of `S` has weight at most `q`, and every
    vertex has weight at most `cap`, enough mass packs `k+1` actual induced
    copies with pairwise disjoint vertex sets. Each deletion costs at most
    `|X|*cap`; the input is a hereditary cap, not an EH conclusion for the
    larger forbidden graph. -/
theorem weighted_disjoint_copy_packing {X V : Type*} [Fintype X] [Nonempty X] [Fintype V]
    (F : SimpleGraph X) (G : SimpleGraph V) (S : Finset V) (w : V → ℝ) (q cap : ℝ)
    (hcap : 0 ≤ cap) (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ cap)
    (hfree : ∀ R ⊆ S, ¬ CopyIn F G R → ∑ x ∈ R, w x ≤ q)
    (k : ℕ) (R : Finset V) (hRS : R ⊆ S)
    (hlarge : q + (k : ℝ) * ((Fintype.card X : ℝ) * cap) < ∑ x ∈ R, w x) :
    ∃ P : Finset (Finset V), P.card = k + 1 ∧
      (∀ C ∈ P, C ∈ copySets F G ∧ C ⊆ R) ∧
      (∀ C ∈ P, ∀ A ∈ P, C ≠ A → Disjoint C A) := by
  classical
  let cost : ℝ := (Fintype.card X : ℝ) * cap
  have hcost : 0 ≤ cost := mul_nonneg (Nat.cast_nonneg _) hcap
  have first (R : Finset V) (hRS : R ⊆ S) (hbig : q < ∑ x ∈ R, w x) :
      ∃ C ∈ copySets F G, C ⊆ R ∧ (∑ x ∈ C, w x) ≤ cost := by
    have hcopy : CopyIn F G R := by
      by_contra hf
      have ht := hfree R hRS hf
      linarith
    obtain ⟨C, hC, hCR⟩ := copyIn_vertexSet F G R hcopy
    have hcard : C.card = Fintype.card X := ((mem_copySets F G C).mp hC).1
    have hcostC : (∑ x ∈ C, w x) ≤ cost := by
      calc
        (∑ x ∈ C, w x) ≤ ∑ _x ∈ C, cap := by
          apply Finset.sum_le_sum
          intro x hx
          exact (hw x (hRS (hCR hx))).2
        _ = cost := by simp [cost, hcard]
    exact ⟨C, hC, hCR, hcostC⟩
  induction k generalizing R with
  | zero =>
    have hbig : q < ∑ x ∈ R, w x := by simpa [cost] using hlarge
    obtain ⟨C, hC, hCR, _⟩ := first R hRS hbig
    refine ⟨{C}, by simp, ?_, ?_⟩
    · intro A hA
      have : A = C := by simpa using hA
      subst A
      exact ⟨hC, hCR⟩
    · intro A hA B hB hne
      have hA' : A = C := by simpa using hA
      have hB' : B = C := by simpa using hB
      exact False.elim (hne (hA'.trans hB'.symm))
  | succ k ih =>
    have hlarge' : q + ((k : ℝ) + 1) * cost < ∑ x ∈ R, w x := by
      simpa [cost, Nat.cast_succ] using hlarge
    have hbig : q < ∑ x ∈ R, w x := by
      have hnonneg : 0 ≤ ((k : ℝ) + 1) * cost := by positivity
      linarith
    obtain ⟨C, hC, hCR, hCcost⟩ := first R hRS hbig
    have hsplit := Finset.sum_sdiff hCR (f := w)
    have hrest : q + (k : ℝ) * ((Fintype.card X : ℝ) * cap) <
        ∑ x ∈ R \ C, w x := by
      dsimp [cost] at hlarge' hCcost
      linarith
    obtain ⟨P, hPcard, hP, hPdisj⟩ := ih (R \ C) (sdiff_subset.trans hRS) hrest
    have hCnonempty : C.Nonempty := by
      apply Finset.card_pos.mp
      rw [((mem_copySets F G C).mp hC).1]
      exact Fintype.card_pos
    have hnot : C ∉ P := by
      intro hmem
      obtain ⟨x, hx⟩ := hCnonempty
      have hx' := (hP C hmem).2 hx
      exact (mem_sdiff.mp hx').2 hx
    have hdisj (A : Finset V) (hA : A ∈ P) : Disjoint C A := by
      apply Finset.disjoint_left.mpr
      intro x hxC hxA
      exact (mem_sdiff.mp ((hP A hA).2 hxA)).2 hxC
    refine ⟨insert C P, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hnot, hPcard]
    · intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact ⟨hC, hCR⟩
      · exact ⟨(hP A hA).1, (hP A hA).2.trans sdiff_subset⟩
    · intro A hA B hB hne
      rcases mem_insert.mp hA with hAC | hAP
      · rcases mem_insert.mp hB with hBC | hBP
        · exact False.elim (hne (hAC.trans hBC.symm))
        · subst A
          exact hdisj B hBP
      · rcases mem_insert.mp hB with hBC | hBP
        · subst B
          exact (hdisj A hAP).symm
        · exact hPdisj A hAP B hBP hne


/-- If every F-free subset has order at most q, each S contains at least
    `|S|-q` distinct F-copy vertex sets: delete one selected vertex from
    each copy, not an entire (possibly overlapping) copy. -/
theorem copySets_hit_count {X V : Type*} [Fintype X] [Nonempty X] [Fintype V] [DecidableEq V]
    (F : SimpleGraph X) (G : SimpleGraph V) (S : Finset V)
    (D : ℕ) (hF : CardinalBound F 1 D) :
    S.card ≤ (max G.indepNum G.cliqueNum) ^ D +
      ((copySets F G).filter (· ⊆ S)).card := by
  classical
  let T : Finset (Finset V) := (copySets F G).filter (· ⊆ S)
  have hTnonempty (A : {A // A ∈ T}) : A.val.Nonempty := by
    have hAcopy : A.val ∈ copySets F G := (mem_filter.mp A.property).1
    have hcard := ((mem_copySets F G A.val).mp hAcopy).1
    apply Finset.card_pos.mp
    rw [hcard]
    exact Fintype.card_pos
  let pick : {A // A ∈ T} → V := fun A => (hTnonempty A).choose
  have hpick (A : {A // A ∈ T}) : pick A ∈ A.val := (hTnonempty A).choose_spec
  let hit : Finset V := (univ : Finset {A // A ∈ T}).image pick
  have hhit : hit.card ≤ T.card := by
    calc
      hit.card ≤ (univ : Finset {A // A ∈ T}).card := card_image_le
      _ = T.card := by simp
  have hfree : ¬ CopyIn F G (S \ hit) := by
    intro hcopy
    obtain ⟨A, hA, hAS⟩ := copyIn_vertexSet F G (S \ hit) hcopy
    have hAT : A ∈ T := mem_filter.mpr ⟨hA, hAS.trans sdiff_subset⟩
    let a : {A // A ∈ T} := ⟨A, hAT⟩
    have hp : pick a ∈ A := hpick a
    have hphit : pick a ∈ hit := mem_image.mpr ⟨a, mem_univ _, rfl⟩
    exact (mem_sdiff.mp (hAS hp)).2 hphit
  have hres := subset_card_of_free F G (S \ hit) D hF hfree
  have hsplit := card_le_card_sdiff_add_card (s := S) (t := hit)
  dsimp [T] at hhit
  omega

/-- Multiplicity-sensitive version of the finite subset double count. -/
theorem covering_choose_weighted {V : Type*} [Fintype V] [DecidableEq V]
    (T : Finset (Finset V)) (f k w : ℕ)
    (hfk : f ≤ k) (hkn : k ≤ Fintype.card V)
    (hsized : ∀ A ∈ T, A.card = f)
    (hcover : ∀ S ∈ (univ : Finset V).powersetCard k,
      w ≤ (T.filter (· ⊆ S)).card) :
    w * (Fintype.card V).choose f ≤ T.card * k.choose f := by
  classical
  let U : Finset (Finset V) := (univ : Finset V).powersetCard k
  let r : Finset V → Finset V → Prop := fun S A => A ⊆ S
  have hm : ∀ S ∈ U, w ≤ (T.bipartiteAbove r S).card := by
    intro S hS
    exact hcover S hS
  have hb : ∀ A ∈ T, (U.bipartiteBelow r A).card ≤
      (Fintype.card V - f).choose (k - f) := by
    intro A hA
    have hcard := hsized A hA
    have hf : A.card ≤ k := by omega
    have h := card_filter_powersetCard_subset A (univ : Finset V) k (subset_univ A) hf
    simpa [U, r, Finset.bipartiteBelow, hcard] using h.le
  have hdc : U.card * w ≤ T.card * (Fintype.card V - f).choose (k - f) :=
    card_mul_le_card_mul r hm hb
  have hpos : 0 < (Fintype.card V - f).choose (k - f) := by
    apply Nat.choose_pos
    omega
  have hmul : (w * (Fintype.card V).choose f) *
      (Fintype.card V - f).choose (k - f) ≤
        (T.card * k.choose f) * (Fintype.card V - f).choose (k - f) := by
    calc
      _ = w * ((Fintype.card V).choose f *
            (Fintype.card V - f).choose (k - f)) := by ring
      _ = w * ((Fintype.card V).choose k * k.choose f) := by
        rw [Nat.choose_mul hfk]
      _ = ((Fintype.card V).choose k * w) * k.choose f := by ring
      _ ≤ (T.card * (Fintype.card V - f).choose (k - f)) * k.choose f := by
        apply Nat.mul_le_mul_right
        simpa [U] using hdc
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos


/-- Numerical extraction from a multiplicity-sensitive subset count. -/
theorem card_le_of_weighted_cover (n k s t c q L : ℕ)
    (hn2 : 2 * (s + 1) ≤ n) (hq : 0 < q)
    (hc : q * n.choose (s + 1) ≤ c * k.choose (s + 1))
    (hcopy : c ≤ n ^ s * t) (hk : k ≤ L * q) :
    n ≤ 2 ^ (s + 1) * (s + 1).factorial * L ^ (s + 1) * q ^ s * t := by
  let f := s + 1
  have hn : 0 < n := by omega
  have hbase : n ≤ 2 * (n + 1 - f) := by omega
  have hpow : n ^ f ≤ 2 ^ f * (n + 1 - f) ^ f := by
    have h := Nat.pow_le_pow_left hbase f
    simpa only [mul_pow] using h
  have hdesc : (n + 1 - f) ^ f ≤ f.factorial * n.choose f := by
    simpa only [Nat.descFactorial_eq_factorial_mul_choose] using n.pow_sub_le_descFactorial f
  have hchoosek : k.choose f ≤ k ^ f := Nat.choose_le_pow k f
  have hc' : q * n.choose f ≤ c * k.choose f := hc
  have hkpow : k ^ f ≤ L ^ f * q ^ f := by
    have hp := Nat.pow_le_pow_left hk f
    simpa only [mul_pow] using hp
  have hcalc : q * n ^ f ≤ 2 ^ f * f.factorial * (n ^ s * t) * (L ^ f * q ^ f) := by
    calc
      q * n ^ f ≤ q * (2 ^ f * (n + 1 - f) ^ f) := Nat.mul_le_mul_left _ hpow
      _ ≤ q * (2 ^ f * (f.factorial * n.choose f)) := by gcongr
      _ = 2 ^ f * f.factorial * (q * n.choose f) := by ring
      _ ≤ 2 ^ f * f.factorial * (c * k.choose f) := by gcongr
      _ ≤ 2 ^ f * f.factorial * ((n ^ s * t) * k ^ f) := by gcongr
      _ ≤ 2 ^ f * f.factorial * ((n ^ s * t) * (L ^ f * q ^ f)) := by gcongr
      _ = _ := by ring
  have hcalc' : (q * n ^ s) * n ≤
      (q * n ^ s) * (2 ^ f * f.factorial * L ^ f * q ^ s * t) := by
    calc
      (q * n ^ s) * n = q * n ^ f := by dsimp [f]; rw [pow_succ]; ring
      _ ≤ 2 ^ f * f.factorial * (n ^ s * t) * (L ^ f * q ^ f) := hcalc
      _ = (q * n ^ s) * (2 ^ f * f.factorial * L ^ f * q ^ s * t) := by
        dsimp [f]
        rw [pow_succ]
        ring
  have hres := Nat.le_of_mul_le_mul_left hcalc' (Nat.mul_pos hq (Nat.pow_pos hn))
  simpa [f] using hres


/-- Coefficient of the sharper polynomial obtained by counting copies with
    multiplicity in every sufficiently large subset. -/
def substitutionCoefficient (f : ℕ) : ℕ :=
  (2 * f + 2) + 2 ^ f * f.factorial * (2 * f + 2) ^ f

/-- The leading degree `(f-1)*D + E`. -/
def substitutionDegree (f D E : ℕ) : ℕ := (f - 1) * D + E

/-- The all-orders constant-one exponent after coefficient absorption. -/
def substitutionExponent (f D E : ℕ) : ℕ := substitutionDegree f D E + Nat.clog 2 (substitutionCoefficient f)

theorem substitutionCoefficient_pos (f : ℕ) : 0 < substitutionCoefficient f := by
  unfold substitutionCoefficient
  omega

theorem substitutionExponent_pos (f D E : ℕ) : 0 < substitutionExponent f D E := by
  have hcoeff : 1 < substitutionCoefficient f := by unfold substitutionCoefficient; omega
  have hlog : 0 < Nat.clog 2 (substitutionCoefficient f) := Nat.clog_pos (by omega) hcoeff
  unfold substitutionExponent
  omega

/-- Absorb a coefficient with `ceil(log₂ C)` extra powers.  Orders zero
    and one do not rely on the homogeneous-pair argument. -/
theorem absorb_cardinal_coefficient_log {X : Type*} (F : SimpleGraph X) (C d : ℕ)
    (hF : CardinalBound F C d) : CardinalBound F 1 (d + Nat.clog 2 C) := by
  intro n G hfree
  simp only [one_mul]
  let m := max G.indepNum G.cliqueNum
  by_cases hn0 : n = 0
  · simp [hn0]
  by_cases hn1 : n = 1
  · have hm : 1 ≤ m := max_homogeneous_pos G (by simp [hn1])
    have hp : 1 ≤ m ^ (d + Nat.clog 2 C) := Nat.one_le_pow _ _ (by omega)
    change n ≤ m ^ (d + Nat.clog 2 C)
    exact hn1.le.trans hp
  have hn2 : 2 ≤ n := by omega
  have hm2 : 2 ≤ m := max_homogeneous_ge_two G (by simpa using hn2)
  have hc : C ≤ m ^ Nat.clog 2 C :=
    (Nat.le_pow_clog (by omega) C).trans (Nat.pow_le_pow_left hm2 _)
  calc
    n ≤ C * m ^ d := hF n G hfree
    _ ≤ m ^ Nat.clog 2 C * m ^ d := Nat.mul_le_mul_right _ hc
    _ = m ^ (d + Nat.clog 2 C) := by rw [pow_add, Nat.mul_comm]

/-- Noncircular induced substitution closure with leading degree `(f-1)D+E`.
    The `f=1` case is handled separately by identifying the entire host
    with the unique trace fiber. -/
theorem substitution_polynomial_bound {U W V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph (Option U)) (B : SimpleGraph W) (G : SimpleGraph V)
    (D E : ℕ) (hF : CardinalBound F 1 D) (hB : CardinalBound B 1 E)
    (hfree : ¬ ∃ e : U ⊕ W ↪ V, substitute F B = G.comap e) :
    Fintype.card V ≤ substitutionCoefficient (Fintype.card (Option U)) *
      (max G.indepNum G.cliqueNum) ^ substitutionDegree (Fintype.card (Option U)) D E := by
  classical
  let n := Fintype.card V
  let m := max G.indepNum G.cliqueNum
  let s := Fintype.card U
  let f := s + 1
  have hfcard : Fintype.card (Option U) = f := by simp [f, s]
  change n ≤ substitutionCoefficient _ * m ^ substitutionDegree _ D E
  rw [hfcard]
  by_cases hn0 : n = 0
  · simp [hn0]
  have hnpos : 0 < n := by omega
  have hm : 1 ≤ m := max_homogeneous_pos G hnpos
  have hmpos : 0 < m := by omega
  by_cases hs0 : s = 0
  · letI : IsEmpty U := Fintype.card_eq_zero_iff.mp hs0
    let a : U → V := fun u => isEmptyElim u
    have ha : Anchor F G a := by
      refine ⟨?_, ?_⟩
      · intro i; exact isEmptyElim i
      · intro i; exact isEmptyElim i
    have hcell : traceFiber F G a = univ := by
      ext x
      simp only [mem_traceFiber, mem_univ, iff_true]
      exact ⟨ha, fun i => isEmptyElim i⟩
    have ht := fiber_card_le F B G a E hB hfree
    rw [hcell, card_univ] at ht
    have hd : substitutionDegree f D E = E := by simp [substitutionDegree, f, hs0]
    rw [hd]
    have hcoeff : 1 ≤ substitutionCoefficient f := substitutionCoefficient_pos f
    calc
      n ≤ m ^ E := ht
      _ = 1 * m ^ E := by simp
      _ ≤ substitutionCoefficient f * m ^ E := Nat.mul_le_mul_right _ hcoeff
  · have hs : 1 ≤ s := by omega
    let q := m ^ D
    let k := 2 * q + 2 * f
    let L := 2 * f + 2
    have hq : 1 ≤ q := by
      dsimp [q]
      exact Nat.one_le_pow D m hmpos
    have hfk : s + 1 ≤ k := by dsimp [k, f]; omega
    have hkbound : k ≤ L * q := by dsimp [k, L]; nlinarith
    have hDle : D ≤ substitutionDegree f D E := by
      unfold substitutionDegree
      dsimp [f]
      nlinarith
    have hpowD : m ^ D ≤ m ^ substitutionDegree f D E :=
      Nat.pow_le_pow_right hmpos hDle
    by_cases hkn : k ≤ n
    · have hcover : ∀ S ∈ (univ : Finset V).powersetCard k,
          q ≤ ((copySets F G).filter (· ⊆ S)).card := by
        intro S hS
        have hcard : S.card = k := (mem_powersetCard.mp hS).2
        have hcount := copySets_hit_count F G S D hF
        rw [hcard] at hcount
        change k ≤ q + ((copySets F G).filter (· ⊆ S)).card at hcount
        dsimp [k] at hcount
        omega
      have hsized : ∀ A ∈ copySets F G, A.card = s + 1 := by
        intro A hA
        simpa only [hfcard, f] using ((mem_copySets F G A).mp hA).1
      have hc : q * n.choose (s + 1) ≤ (copySets F G).card * k.choose (s + 1) := by
        exact covering_choose_weighted (copySets F G) (s + 1) k q hfk hkn hsized hcover
      have hcopies : (copySets F G).card ≤ n ^ s * m ^ E :=
        copySets_card_le F B G E hB hfree
      have hn2 : 2 * (s + 1) ≤ n := by dsimp [k, f] at *; omega
      have hnum := card_le_of_weighted_cover n k s (m ^ E) (copySets F G).card
        q L hn2 (by omega) hc hcopies hkbound
      have hco : 2 ^ f * f.factorial * L ^ f ≤ substitutionCoefficient f := by
        simp [substitutionCoefficient, L]
      calc
        n ≤ 2 ^ f * f.factorial * L ^ f * q ^ s * m ^ E := hnum
        _ = (2 ^ f * f.factorial * L ^ f) * m ^ substitutionDegree f D E := by
          have hqpow : q ^ s = m ^ (s * D) := by
            dsimp [q]
            rw [← pow_mul, Nat.mul_comm D s]
          have hd : substitutionDegree f D E = s * D + E := by simp [substitutionDegree, f]
          rw [hqpow, hd, pow_add]
          ring
        _ ≤ substitutionCoefficient f * m ^ substitutionDegree f D E := by gcongr
    · have hco : L ≤ substitutionCoefficient f := by simp [substitutionCoefficient, L]
      calc
        n ≤ k := by omega
        _ ≤ L * q := hkbound
        _ ≤ L * m ^ substitutionDegree f D E := Nat.mul_le_mul_left _ hpowD
        _ ≤ substitutionCoefficient f * m ^ substitutionDegree f D E := by gcongr

/-- The sharper explicit polynomial bound as an all-orders predicate. -/
theorem substitution_cardinal_bound {U W : Type*} [Fintype U]
    (F : SimpleGraph (Option U)) (B : SimpleGraph W) (D E : ℕ)
    (hF : CardinalBound F 1 D) (hB : CardinalBound B 1 E) :
    CardinalBound (substitute F B) (substitutionCoefficient (Fintype.card (Option U)))
      (substitutionDegree (Fintype.card (Option U)) D E) := by
  intro n G hfree
  simpa only [Fintype.card_fin] using
    substitution_polynomial_bound F B G D E hF hB hfree

/-- The sharper all-orders constant-one integer bound. -/
theorem substitution_power_bound {U W : Type*} [Fintype U]
    (F : SimpleGraph (Option U)) (B : SimpleGraph W) (D E : ℕ)
    (hF : CardinalBound F 1 D) (hB : CardinalBound B 1 E) :
    CardinalBound (substitute F B) 1 (substitutionExponent (Fintype.card (Option U)) D E) := by
  exact absorb_cardinal_coefficient_log _ _ _ (substitution_cardinal_bound F B D E hF hB)


/-- Substitution into an explicitly chosen vertex of an arbitrarily labeled
outer graph. The left summand consists of every old vertex except `v`. -/
def substituteAt {X W : Type*} [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) :
    SimpleGraph ({x : X // x ≠ v} ⊕ W) :=
  substitute (F.comap (Equiv.optionSubtypeNe v)) B

/-- Substitution at a vertex is decidable when both input adjacencies are. -/
instance substituteAt_decidableAdj {X W : Type*} [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W)
    [DecidableRel F.Adj] [DecidableRel B.Adj] : DecidableRel (substituteAt F v B).Adj :=
  substitute_decidableAdj (F.comap (Equiv.optionSubtypeNe v)) B

@[simp] theorem substituteAt_inl_inl {X W : Type*} [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) (x y : {x : X // x ≠ v}) :
    (substituteAt F v B).Adj (Sum.inl x) (Sum.inl y) ↔ F.Adj x.val y.val := Iff.rfl

@[simp] theorem substituteAt_inl_inr {X W : Type*} [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) (x : {x : X // x ≠ v}) (y : W) :
    (substituteAt F v B).Adj (Sum.inl x) (Sum.inr y) ↔ F.Adj x.val v := Iff.rfl

@[simp] theorem substituteAt_inr_inl {X W : Type*} [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) (x : W) (y : {x : X // x ≠ v}) :
    (substituteAt F v B).Adj (Sum.inr x) (Sum.inl y) ↔ F.Adj v y.val := Iff.rfl

@[simp] theorem substituteAt_inr_inr {X W : Type*} [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) (x y : W) :
    (substituteAt F v B).Adj (Sum.inr x) (Sum.inr y) ↔ B.Adj x y := Iff.rfl

/-- The inserted graph is an induced subpattern, even when it is empty. -/
theorem inserted_is_induced {X W : Type*} [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) :
    B = (substituteAt F v B).comap (Function.Embedding.inr : W ↪ _ ⊕ W) := by
  ext x y
  rfl

/-- Choose one vertex of the inserted graph as representative of the root. -/
def rootSelect {U W : Type*} (w : W) : Option U ↪ U ⊕ W where
  toFun := fun x => match x with
    | none => Sum.inr w
    | some x => Sum.inl x
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all

/-- Choosing any vertex from the inserted graph gives an induced copy of the
    original rooted graph, including all nonedges. -/
theorem root_is_induced {U W : Type*}
    (F : SimpleGraph (Option U)) (B : SimpleGraph W) (w : W) :
    F = (substitute F B).comap (rootSelect w) := by
  ext x y
  cases x with
  | none =>
    cases y with
    | none =>
      change F.Adj none none ↔ B.Adj w w
      simp
    | some y => rfl
  | some x =>
    cases y with
    | none => rfl
    | some y => rfl

/-- If the inserted graph is nonempty, the outer pattern remains induced. -/
theorem outer_is_induced {X W : Type*} [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) (w : W) :
    ∃ e : X ↪ ({x : X // x ≠ v} ⊕ W), F = (substituteAt F v B).comap e := by
  let e₀ : Option {x : X // x ≠ v} ≃ X := Equiv.optionSubtypeNe v
  let g := rootSelect (U := {x : X // x ≠ v}) w
  let e : X ↪ ({x : X // x ≠ v} ⊕ W) := e₀.symm.toEmbedding.trans g
  refine ⟨e, ?_⟩
  ext x y
  have hr := root_is_induced (F.comap e₀) B w
  have h : (F.comap e₀).Adj (e₀.symm x) (e₀.symm y) ↔
      (substitute (F.comap e₀) B).Adj (g (e₀.symm x)) (g (e₀.symm y)) := by
    rw [hr]
    rfl
  change (F.Adj (e₀ (e₀.symm x)) (e₀ (e₀.symm y)) ↔ _) at h
  simp only [Equiv.apply_symm_apply] at h
  exact h

/-- Substitution of an empty graph is exactly deletion of the marked vertex,
    up to an actual graph isomorphism. -/
theorem empty_insertion_is_deletion {X W : Type*} [DecidableEq X] [IsEmpty W]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) :
    Nonempty (substituteAt F v B ≃g F.induce {x : X | x ≠ v}) := by
  let e : ({x : X // x ≠ v} ⊕ W) ≃ {x : X // x ≠ v} := Equiv.sumEmpty _ _
  have he : substituteAt F v B = (F.induce {x : X | x ≠ v}).comap e := by
    ext x y
    cases x with
    | inl x =>
      cases y with
      | inl y => rfl
      | inr y => exact isEmptyElim y
    | inr x => exact isEmptyElim x
  rw [he]
  exact ⟨SimpleGraph.Iso.comap e _⟩

/-- If the outer pattern has only its marked vertex, substitution gives the
    inside graph, including when the inside is empty. -/
theorem singleton_outer_is_inside {X W : Type*} [Subsingleton X] [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) :
    Nonempty (substituteAt F v B ≃g B) := by
  letI : IsEmpty {x : X // x ≠ v} := ⟨fun x => x.property (Subsingleton.elim x.val v)⟩
  let e : ({x : X // x ≠ v} ⊕ W) ≃ W := Equiv.emptySum _ _
  have he : substituteAt F v B = B.comap e := by
    ext x y
    cases x with
    | inl x => exact isEmptyElim x
    | inr x =>
      cases y with
      | inl y => exact isEmptyElim y
      | inr y => rfl
  rw [he]
  exact ⟨SimpleGraph.Iso.comap e _⟩


/-- The rooted version, with the explicit reciprocal exponent, holds at
    every order and therefore satisfies the exact eventual predicate. -/
theorem substitution_formal_lower_bound {U W : Type*} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] (F : SimpleGraph (Option U)) (B : SimpleGraph W)
    (D E : ℕ) (hF : CardinalBound F 1 D) (hB : CardinalBound B 1 E) :
    Erdos61.IsErdosHajnalLowerBound (substitute F B)
      (fun n : ℕ => (n : ℝ) ^
        ((substitutionExponent (Fintype.card (Option U)) D E : ℝ)⁻¹)) := by
  exact power_bound_to_spec _ _ (substitutionExponent_pos _ _ _)
    (substitution_power_bound F B D E hF hB)

/-- At any chosen outer vertex, the polynomial coefficient and leading degree
    depend only on the sizes and bounds of the two fixed patterns. -/
theorem substitutionAt_cardinal_bound {X W : Type*} [Fintype X] [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) (D E : ℕ)
    (hF : CardinalBound F 1 D) (hB : CardinalBound B 1 E) :
    CardinalBound (substituteAt F v B) (substitutionCoefficient (Fintype.card X))
      (substitutionDegree (Fintype.card X) D E) := by
  let e : Option {x : X // x ≠ v} ≃ X := Equiv.optionSubtypeNe v
  have hF' : CardinalBound (F.comap e) 1 D :=
    cardinalBound_of_induced (F.comap e) F 1 D e.toEmbedding rfl hF
  have hcard : Fintype.card (Option {x : X // x ≠ v}) = Fintype.card X :=
    Fintype.card_congr e
  simpa only [substituteAt, hcard] using substitution_cardinal_bound (F.comap e) B D E hF' hB

/-- The polynomial bound also applies to any finite host type. -/
theorem substitutionAt_polynomial_bound {X W V : Type*}
    [Fintype X] [DecidableEq X] [Fintype V]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) (G : SimpleGraph V) (D E : ℕ)
    (hF : CardinalBound F 1 D) (hB : CardinalBound B 1 E)
    (hfree : ¬ ∃ e : {x : X // x ≠ v} ⊕ W ↪ V, substituteAt F v B = G.comap e) :
    Fintype.card V ≤ substitutionCoefficient (Fintype.card X) *
      (max G.indepNum G.cliqueNum) ^ substitutionDegree (Fintype.card X) D E := by
  exact cardinalBound_on _ _ _ (substitutionAt_cardinal_bound F v B D E hF hB) G hfree

/-- The same all-orders constant-one bound at any chosen outer vertex. -/
theorem substitutionAt_power_bound {X W : Type*} [Fintype X] [DecidableEq X]
    (F : SimpleGraph X) (v : X) (B : SimpleGraph W) (D E : ℕ)
    (hF : CardinalBound F 1 D) (hB : CardinalBound B 1 E) :
    CardinalBound (substituteAt F v B) 1 (substitutionExponent (Fintype.card X) D E) := by
  exact absorb_cardinal_coefficient_log _ _ _ (substitutionAt_cardinal_bound F v B D E hF hB)

/-- The explicit reciprocal exponent for substitution at any chosen vertex. -/
theorem substitutionAt_formal_lower_bound {X W : Type*} [Fintype X] [DecidableEq X]
    [Fintype W] [DecidableEq W] (F : SimpleGraph X) (v : X) (B : SimpleGraph W)
    (D E : ℕ) (hF : CardinalBound F 1 D) (hB : CardinalBound B 1 E) :
    Erdos61.IsErdosHajnalLowerBound (substituteAt F v B)
      (fun n : ℕ => (n : ℝ) ^ ((substitutionExponent (Fintype.card X) D E : ℝ)⁻¹)) := by
  exact power_bound_to_spec _ _ (substitutionExponent_pos _ _ _)
    (substitutionAt_power_bound F v B D E hF hB)

/-- Alon–Pach–Solymosi closure for the exact induced finite EH predicate:
    the two hypotheses concern only the two given fixed patterns. -/
theorem substitutionAt_erdos_hajnal {X W : Type*} [Fintype X] [DecidableEq X]
    [Fintype W] [DecidableEq W] (F : SimpleGraph X) (v : X) (B : SimpleGraph W)
    (hF : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound F
      (fun n : ℕ => (n : ℝ) ^ c))
    (hB : ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound B
      (fun n : ℕ => (n : ℝ) ^ c)) :
    ∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (substituteAt F v B)
      (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨D, _, hFD⟩ := (spec_iff_cardinal_power F).mp hF
  obtain ⟨E, _, hBE⟩ := (spec_iff_cardinal_power B).mp hB
  let d := substitutionExponent (Fintype.card X) D E
  have hd : 0 < d := substitutionExponent_pos _ _ _
  refine ⟨(d : ℝ)⁻¹, by positivity, ?_⟩
  exact substitutionAt_formal_lower_bound F v B D E hFD hBE



/-- Forbidding an independent pair forces the host to be complete, hence it
    has the optimal all-orders exponent one. -/
theorem emptyPair_power_bound : CardinalBound (⊥ : SimpleGraph (Fin 2)) 1 1 := by
  intro n G hfree
  have hind : G.indepNum < 2 := by
    simpa only [Fintype.card_fin] using indepNum_lt_of_empty_induced_free G hfree
  have h := ramsey_global G (ramsey_two n) (by simp)
  have hclique : n ≤ G.cliqueNum := by omega
  simpa only [one_mul, pow_one] using hclique.trans (le_max_right _ _)

/-- The complementary two-vertex pattern has the same bound. -/
theorem completePair_power_bound : CardinalBound (SimpleGraph.completeGraph (Fin 2)) 1 1 := by
  have h := cardinalBound_complement (⊥ : SimpleGraph (Fin 2)) 1 1 emptyPair_power_bound
  simpa using h

/-- Replace one endpoint of P4 by two nonadjacent twins (the fork). -/
def forkPattern : SimpleGraph ({x : Fin 4 // x ≠ (0 : Fin 4)} ⊕ Fin 2) :=
  substituteAt (SimpleGraph.pathGraph 4) 0 (⊥ : SimpleGraph (Fin 2))

/-- Replace that endpoint by two adjacent twins. -/
def adjacentTwinPattern : SimpleGraph ({x : Fin 4 // x ≠ (0 : Fin 4)} ⊕ Fin 2) :=
  substituteAt (SimpleGraph.pathGraph 4) 0 (SimpleGraph.completeGraph (Fin 2))

/-- The explicit general exponent specializes to 29 for P4 and a pair. -/
theorem p4_pair_exponent : substitutionExponent 4 2 1 = 29 := by
  norm_num [substitutionExponent, substitutionDegree, substitutionCoefficient]

/-- A concrete all-orders bound for the fork, proved without assuming EH for it. -/
theorem fork_power_bound : CardinalBound forkPattern 1 29 := by
  simpa only [forkPattern, Fintype.card_fin, p4_pair_exponent] using
    substitutionAt_power_bound (SimpleGraph.pathGraph 4) 0 (⊥ : SimpleGraph (Fin 2))
      2 1 p4_cardinal_bound emptyPair_power_bound

/-- The adjacent-twin example has the same explicit bound. -/
theorem adjacentTwin_power_bound : CardinalBound adjacentTwinPattern 1 29 := by
  simpa only [adjacentTwinPattern, Fintype.card_fin, p4_pair_exponent] using
    substitutionAt_power_bound (SimpleGraph.pathGraph 4) 0
      (SimpleGraph.completeGraph (Fin 2)) 2 1 p4_cardinal_bound completePair_power_bound

/-- The exact formal EH predicate for the fork, with exponent `1/29`. -/
theorem fork_formal_lower_bound :
    Erdos61.IsErdosHajnalLowerBound forkPattern
      (fun n : ℕ => (n : ℝ) ^ ((29 : ℝ)⁻¹)) :=
  power_bound_to_spec _ 29 (by omega) fork_power_bound

/-- The exact formal EH predicate for the adjacent-twin example. -/
theorem adjacentTwin_formal_lower_bound :
    Erdos61.IsErdosHajnalLowerBound adjacentTwinPattern
      (fun n : ℕ => (n : ℝ) ^ ((29 : ℝ)⁻¹)) :=
  power_bound_to_spec _ 29 (by omega) adjacentTwin_power_bound

/-- Both five-vertex examples have neither an isolated nor a universal vertex. -/
theorem twin_examples_no_extreme_vertex :
    (∀ x, ∃ y, forkPattern.Adj x y) ∧
    (∀ x, ∃ y, x ≠ y ∧ ¬ forkPattern.Adj x y) ∧
    (∀ x, ∃ y, adjacentTwinPattern.Adj x y) ∧
    (∀ x, ∃ y, x ≠ y ∧ ¬ adjacentTwinPattern.Adj x y) := by
  letI : DecidableRel (SimpleGraph.pathGraph 4).Adj := fun i j =>
    decidable_of_iff (i.val + 1 = j.val ∨ j.val + 1 = i.val) SimpleGraph.pathGraph_adj.symm
  letI : DecidableRel forkPattern.Adj :=
    substituteAt_decidableAdj (SimpleGraph.pathGraph 4) 0 (⊥ : SimpleGraph (Fin 2))
  letI : DecidableRel adjacentTwinPattern.Adj :=
    substituteAt_decidableAdj (SimpleGraph.pathGraph 4) 0 (SimpleGraph.completeGraph (Fin 2))
  exact ⟨by decide, by decide, by decide, by decide⟩

end Erdos61Substitution

/- Kernel axiom audit for the public declarations. -/
#print axioms Erdos61Substitution.substitute
#print axioms Erdos61Substitution.substitute_decidableAdj
#print axioms Erdos61Substitution.Anchor
#print axioms Erdos61Substitution.traceFiber
#print axioms Erdos61Substitution.mem_traceFiber
#print axioms Erdos61Substitution.fiber_free_of_anchor
#print axioms Erdos61Substitution.fiber_card_le
#print axioms Erdos61Substitution.CopyIn
#print axioms Erdos61Substitution.subset_card_of_free
#print axioms Erdos61Substitution.copySets
#print axioms Erdos61Substitution.mem_copySets
#print axioms Erdos61Substitution.copySets_card_le
#print axioms Erdos61Substitution.copyIn_vertexSet
#print axioms Erdos61Substitution.weighted_disjoint_copy_packing
#print axioms Erdos61Substitution.copySets_hit_count
#print axioms Erdos61Substitution.covering_choose_weighted
#print axioms Erdos61Substitution.card_le_of_weighted_cover
#print axioms Erdos61Substitution.substitutionCoefficient
#print axioms Erdos61Substitution.substitutionDegree
#print axioms Erdos61Substitution.substitutionExponent
#print axioms Erdos61Substitution.substitutionCoefficient_pos
#print axioms Erdos61Substitution.substitutionExponent_pos
#print axioms Erdos61Substitution.absorb_cardinal_coefficient_log
#print axioms Erdos61Substitution.substitution_polynomial_bound
#print axioms Erdos61Substitution.substitution_cardinal_bound
#print axioms Erdos61Substitution.substitution_power_bound
#print axioms Erdos61Substitution.substituteAt
#print axioms Erdos61Substitution.substituteAt_decidableAdj
#print axioms Erdos61Substitution.substituteAt_inl_inl
#print axioms Erdos61Substitution.substituteAt_inl_inr
#print axioms Erdos61Substitution.substituteAt_inr_inl
#print axioms Erdos61Substitution.substituteAt_inr_inr
#print axioms Erdos61Substitution.inserted_is_induced
#print axioms Erdos61Substitution.rootSelect
#print axioms Erdos61Substitution.root_is_induced
#print axioms Erdos61Substitution.outer_is_induced
#print axioms Erdos61Substitution.empty_insertion_is_deletion
#print axioms Erdos61Substitution.singleton_outer_is_inside
#print axioms Erdos61Substitution.substitution_formal_lower_bound
#print axioms Erdos61Substitution.substitutionAt_cardinal_bound
#print axioms Erdos61Substitution.substitutionAt_polynomial_bound
#print axioms Erdos61Substitution.substitutionAt_power_bound
#print axioms Erdos61Substitution.substitutionAt_formal_lower_bound
#print axioms Erdos61Substitution.substitutionAt_erdos_hajnal
#print axioms Erdos61Substitution.emptyPair_power_bound
#print axioms Erdos61Substitution.completePair_power_bound
#print axioms Erdos61Substitution.forkPattern
#print axioms Erdos61Substitution.adjacentTwinPattern
#print axioms Erdos61Substitution.p4_pair_exponent
#print axioms Erdos61Substitution.fork_power_bound
#print axioms Erdos61Substitution.adjacentTwin_power_bound
#print axioms Erdos61Substitution.fork_formal_lower_bound
#print axioms Erdos61Substitution.adjacentTwin_formal_lower_bound
#print axioms Erdos61Substitution.twin_examples_no_extreme_vertex
