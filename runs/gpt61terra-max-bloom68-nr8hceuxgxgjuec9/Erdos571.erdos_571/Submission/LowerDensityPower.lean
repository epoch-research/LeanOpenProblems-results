import Submission.LowerDensityCertificate
import Submission.TreeCountFamily

/-!
# A single concrete rooted-power graph

The density and padding argument already gives the stronger property that no
large collection of distinct labelled rooted copies exists.  Here we realize
one ordinary forbidden graph: the copies share all roots and have disjoint
nonroot vertices.  This is a lower-bound result only, not a matching upper
bound for that graph.
-/

open Finset
open scoped Classical
open E571Rooted E571TreeCount

namespace E571LowerDensity

variable {W V : Type*} [Fintype W] [DecidableEq W]

/-- The vertices of `p` disjoint nonroot copies with the roots identified. -/
abbrev StandardPowerVertex (U : Finset W) (p : ℕ) :=
  {w : W // w ∉ U} ⊕ (Fin p × ↥U)


/-- The identified-root power has `|roots| + p |nonroots|` vertices. -/
theorem standardPowerVertex_card (U : Finset W) (p : ℕ) :
    Fintype.card (StandardPowerVertex U p) = Fintype.card W - U.card + p * U.card := by
  simp only [StandardPowerVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_coe]

/-- The `i`th canonical injection of the original pattern into its power. -/
noncomputable def standardPowerCopy (U : Finset W) (p : ℕ) (i : Fin p) :
    W ↪ StandardPowerVertex U p where
  toFun w := if h : w ∈ U then Sum.inr (i, ⟨w, h⟩) else Sum.inl ⟨w, h⟩
  inj' := by
    intro x y hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · simp only [hx, hy, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq] at hxy
      exact hxy.2
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp only [hx, hy, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] at hxy
      exact hxy


@[simp] theorem standardPowerCopy_on_root (U : Finset W) (p : ℕ) (i : Fin p)
    (w : W) (hw : w ∉ U) :
    standardPowerCopy U p i w = Sum.inl ⟨w, hw⟩ := by
  change ((if h : w ∈ U then Sum.inr (i, ⟨w, h⟩) else Sum.inl ⟨w, h⟩) :
    StandardPowerVertex U p) = _
  simp [hw]

@[simp] theorem standardPowerCopy_on_nonroot (U : Finset W) (p : ℕ) (i : Fin p)
    (w : W) (hw : w ∈ U) :
    standardPowerCopy U p i w = Sum.inr (i, ⟨w, hw⟩) := by
  change ((if h : w ∈ U then Sum.inr (i, ⟨w, h⟩) else Sum.inl ⟨w, h⟩) :
    StandardPowerVertex U p) = _
  simp [hw]

/-- Root labels are literally identified in all the copies. -/
theorem standardPowerCopy_root (U : Finset W) (p : ℕ) (i j : Fin p) (w : W)
    (hw : w ∉ U) : standardPowerCopy U p i w = standardPowerCopy U p j w := by
  rw [standardPowerCopy_on_root U p i w hw, standardPowerCopy_on_root U p j w hw]

/-- One nonroot label suffices to distinguish the `p` labelled copies. -/
theorem standardPowerCopy_injective (U : Finset W) (p : ℕ) (hU : U.Nonempty) :
    Function.Injective (standardPowerCopy U p) := by
  obtain ⟨w, hw⟩ := hU
  intro i j hij
  have h := congrArg (fun e : W ↪ StandardPowerVertex U p => e w) hij
  simpa only [standardPowerCopy_on_nonroot U p i w hw,
    standardPowerCopy_on_nonroot U p j w hw, Sum.inr.injEq, Prod.mk.injEq,
    and_true] using h

/-- The single standard graph `T^p`: its edges are exactly the union of the
edges of the canonical copies. -/
noncomputable def standardPowerGraph (T : SimpleGraph W) (U : Finset W) (p : ℕ) :
    SimpleGraph (StandardPowerVertex U p) :=
  overlapGraph T (standardPowerCopy U p)


/-- Forget the copy tag and retain the original pattern vertex. -/
def standardPowerFold (U : Finset W) (p : ℕ) : StandardPowerVertex U p → W
  | .inl w => w.val
  | .inr iw => iw.2.val

@[simp] theorem standardPowerFold_copy (U : Finset W) (p : ℕ) (i : Fin p) (w : W) :
    standardPowerFold U p (standardPowerCopy U p i w) = w := by
  by_cases hw : w ∈ U
  · rw [standardPowerCopy_on_nonroot U p i w hw]
    rfl
  · rw [standardPowerCopy_on_root U p i w hw]
    rfl

/-- The power has a graph homomorphism back to the original graph. -/
noncomputable def standardPowerFoldHom (T : SimpleGraph W) (U : Finset W) (p : ℕ) :
    standardPowerGraph T U p →g T where
  toFun := standardPowerFold U p
  map_rel' := by
    rintro x y ⟨i, u, v, huv, rfl, rfl⟩
    simpa only [standardPowerFold_copy] using huv

/-- In particular, every standard power of a bipartite pattern is itself
bipartite, independently of any finite-field construction. -/
theorem standardPowerGraph_bipartite (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hT : T.IsBipartite) : (standardPowerGraph T U p).IsBipartite := by
  obtain ⟨color⟩ := hT
  exact ⟨color.comap (standardPowerFoldHom T U p)⟩

/-- A vertex belongs to at least one canonical copy when the power is positive. -/
theorem standardPowerCopy_covers (U : Finset W) (p : ℕ) (hp : 0 < p)
    (x : StandardPowerVertex U p) : ∃ i w, standardPowerCopy U p i w = x := by
  cases x with
  | inl x =>
    refine ⟨⟨0, hp⟩, x.val, ?_⟩
    rw [standardPowerCopy_on_root U p _ x.val x.property]
  | inr x =>
    rcases x with ⟨i, x⟩
    refine ⟨i, x.val, ?_⟩
    rw [standardPowerCopy_on_nonroot U p i x.val x.property]


/-- Positive standard powers inherit the absence of isolated vertices. -/
theorem standardPowerGraph_no_isolated (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (hno : ∀ w : W, ∃ w', T.Adj w w') :
    ∀ x, ∃ y, (standardPowerGraph T U p).Adj x y := by
  intro x
  obtain ⟨i, w, rfl⟩ := standardPowerCopy_covers U p hp x
  obtain ⟨w', hw⟩ := hno w
  exact ⟨standardPowerCopy U p i w', ⟨i, w, w', hw, rfl, rfl⟩⟩

/-- When `U` is nonempty this is one genuine union of `p` distinct copies,
with the prescribed roots and no extra vertices or edges. -/
theorem standardPowerGraph_isOverlapUnion (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (hU : U.Nonempty) :
    IsOverlapUnion T Uᶜ p (standardPowerGraph T U p) := by
  refine ⟨standardPowerCopy U p, standardPowerCopy_injective U p hU, ?_,
    standardPowerCopy_covers U p hp, rfl⟩
  intro i j w hw
  exact standardPowerCopy_root U p i j w (by simpa using hw)

/-- If the ambient graph has no `p` distinct rooted embeddings, it is free
of the single standard disjoint-nonroot power. -/
theorem standardPowerGraph_free_of_no_rootedPower
    [Fintype V] [DecidableEq V] (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (hU : U.Nonempty) (H : SimpleGraph V)
    (hfree : ¬ HasRootedPower T H U p) : (standardPowerGraph T U p).Free H := by
  classical
  rintro ⟨g⟩
  let i₀ : Fin p := ⟨0, hp⟩
  let maps : Fin p → W → V := fun i w => g (standardPowerCopy U p i w)
  let root : W → V := maps i₀
  apply hfree
  refine ⟨root, maps, ?_, ?_⟩
  · intro i j hij
    apply standardPowerCopy_injective U p hU
    apply Function.Embedding.ext
    intro w
    exact g.injective (congrFun hij w)
  · intro i
    apply (mem_rootedCopies T H U root (maps i)).mpr
    refine ⟨?_, ?_, ?_⟩
    · exact g.injective.comp (standardPowerCopy U p i).injective
    · intro u v huv
      apply g.toHom.map_adj
      exact ⟨i, u, v, huv, rfl, rfl⟩
    · intro w hw
      exact congrArg g (standardPowerCopy_root U p i i₀ w hw)

/-- For a balanced pattern with at least one nonroot and no isolated
vertices, a *single fixed* standard rooted-power graph is avoided by dense
bipartite graphs of every sufficiently large order. -/
theorem balanced_dense_fixed_power_all_n
    (T : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hdpos : 1 ≤ d)
    (hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1)
    (hsize : U.card < 2*b) (hU : U.Nonempty)
    (hno : ∀ w : W, ∃ w', T.Adj w w') :
    ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N, ∃ H : SimpleGraph (Fin n),
      H.IsBipartite ∧ (standardPowerGraph T U p).Free H ∧
      n^(2*b - U.card) ≤
        (2^b * (2^(b+1))^(2*b - U.card)) * (#H.edgeFinset)^b := by
  classical
  obtain ⟨P, N, hN⟩ := balanced_dense_no_rootedPower_all_n T U b d hbalanced hb
    hbpos hdpos hdegree hsize hno
  refine ⟨P+1, N, by omega, ?_⟩
  intro n hn
  obtain ⟨H, hbip, hfree, hedges⟩ := hN n hn
  refine ⟨H, hbip, ?_, hedges⟩
  exact standardPowerGraph_free_of_no_rootedPower T U (P+1) (by omega) hU H hfree


/-- The same padded graphs have one fixed uniform bound on the number of
labelled rooted copies at every root assignment. Copies may overlap. -/
theorem balanced_dense_uniform_root_fibres_all_n
    (T : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hdpos : 1 ≤ d)
    (hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1)
    (hsize : U.card < 2*b) (hno : ∀ w : W, ∃ w', T.Adj w w') :
    ∃ P N : ℕ, ∀ n ≥ N, ∃ H : SimpleGraph (Fin n),
      H.IsBipartite ∧
      (∀ root : W → Fin n, (E571Rooted.rootedCopies T H U root).card ≤ P) ∧
      n^(2*b - U.card) ≤
        (2^b * (2^(b+1))^(2*b - U.card)) * (#H.edgeFinset)^b := by
  obtain ⟨P, N, hN⟩ := balanced_dense_no_rootedPower_all_n T U b d hbalanced hb
    hbpos hdpos hdegree hsize hno
  refine ⟨P, N, ?_⟩
  intro n hn
  obtain ⟨H, hbip, hfree, hedges⟩ := hN n hn
  exact ⟨H, hbip, E571TreeCount.root_fibres_le_of_no_power T H U P hfree, hedges⟩

/-- The same lower bound stated directly for the extremal number of this
one fixed graph. This makes no claim about any matching upper bound. -/
theorem balanced_power_extremal_lower
    (T : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hdpos : 1 ≤ d)
    (hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1)
    (hsize : U.card < 2*b) (hU : U.Nonempty)
    (hno : ∀ w : W, ∃ w', T.Adj w w') :
    ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N,
      n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
        (SimpleGraph.extremalNumber n (standardPowerGraph T U p))^b := by
  classical
  obtain ⟨p, N, hp, hN⟩ := balanced_dense_fixed_power_all_n T U b d hbalanced hb
    hbpos hdpos hdegree hsize hU hno
  refine ⟨p, N, hp, ?_⟩
  intro n hn
  obtain ⟨H, hbip, hfree, hedges⟩ := hN n hn
  have hE := SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  rw [Fintype.card_fin] at hE
  apply hedges.trans
  apply Nat.mul_le_mul_left _
  apply Nat.pow_le_pow_left _ b
  convert hE using 1


/-- With at least one root and one edge, the lower theorem also applies at
exactly the degree `D = ((b*r+1)*b-1)` from Sections 4–5. -/
theorem balanced_power_extremal_lower_note_degree
    (T : SimpleGraph W) (U : Finset W) (b : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hroot : 0 < (E571LowerTrdeg.rootIndices U).card)
    (hsize : U.card < 2*b) (hU : U.Nonempty)
    (hno : ∀ w : W, ∃ w', T.Adj w w') :
    ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N,
      n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
        (SimpleGraph.extremalNumber n (standardPowerGraph T U p))^b := by
  let d := (b * (E571LowerTrdeg.rootIndices U).card + 1) * b - 1
  have hbr : 0 < b * (E571LowerTrdeg.rootIndices U).card := Nat.mul_pos hbpos hroot
  have hm : 2 * 1 ≤ (b * (E571LowerTrdeg.rootIndices U).card + 1) * b :=
    Nat.mul_le_mul (by omega) hbpos
  have hdpos : 1 ≤ d := by dsimp [d]; omega
  have hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1 := by
    dsimp [d]
    omega
  exact balanced_power_extremal_lower T U b d hbalanced hb hbpos hdpos hdegree hsize hU hno

/-- The auxiliary interpolation degree can always be chosen once and for
all; no explicit degree hypothesis is needed in the final lower bound. -/
theorem balanced_power_extremal_lower_exists_degree
    (T : SimpleGraph W) (U : Finset W) (b : ℕ)
    (hbalanced : E571Greedy.BalancedDensity T U) (hb : T.edgeFinset.card = b)
    (hbpos : 0 < b) (hsize : U.card < 2*b) (hU : U.Nonempty)
    (hno : ∀ w : W, ∃ w', T.Adj w w') :
    ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N,
      n^(2*b - U.card) ≤ (2^b * (2^(b+1))^(2*b - U.card)) *
        (SimpleGraph.extremalNumber n (standardPowerGraph T U p))^b := by
  let d := (b * (E571LowerTrdeg.rootIndices U).card + 1) * b
  have hdpos : 1 ≤ d := Nat.mul_pos (by omega) hbpos
  have hdegree : (b * (E571LowerTrdeg.rootIndices U).card + 1) * b ≤ d + 1 := by
    dsimp [d]
    omega
  exact balanced_power_extremal_lower T U b d hbalanced hb hbpos hdpos hdegree hsize hU hno

#print axioms standardPowerVertex_card
#print axioms standardPowerCopy
#print axioms standardPowerCopy_injective
#print axioms standardPowerFoldHom
#print axioms standardPowerGraph_bipartite
#print axioms standardPowerGraph_no_isolated
#print axioms standardPowerGraph_isOverlapUnion
#print axioms standardPowerGraph_free_of_no_rootedPower
#print axioms balanced_dense_fixed_power_all_n
#print axioms balanced_dense_uniform_root_fibres_all_n
#print axioms balanced_power_extremal_lower
#print axioms balanced_power_extremal_lower_note_degree
#print axioms balanced_power_extremal_lower_exists_degree

end E571LowerDensity
