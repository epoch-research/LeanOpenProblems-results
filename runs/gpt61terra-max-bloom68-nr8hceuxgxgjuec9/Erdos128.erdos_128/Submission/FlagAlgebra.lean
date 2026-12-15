import FormalConjecturesUtil

/-!
# Finite flag-algebra and sum-of-squares kernel

All samples in this file are *all maps*, not embeddings.  In particular two
sampled positions can be mapped to the same vertex.  The edge relation pulled
back along a map is still loopless and triangle-free.  No graphon, limit, or
statement from `Submission.Spec` is used.

The small configuration used by a certificate is a Boolean adjacency table
plus an arbitrary finite vertex-coloring.  A flag is any rational (or real)
function of such a table with a specified tuple of root and extension indices.
The concrete 7-vertex certificates in `triangle_half_new` average over all
permutations of the 7 positions: their two shapes are `3+2+2` and `5+1+1`.
The reindexing and decoupling lemmas below make this convention exact for
finite weighted graphs, including repeated vertices.

The general checker accepts separately verified local coefficient inequalities
and PSD matrices.  PSD can be supplied by a rational Gram decomposition or
by the exact `N Q_num Nᵀ / Q_den`, `R Q_num Rᵀ` diagonal-dominance format.
A rational coefficient check can be transported to real weights once PSD
is also proved over the target field.  We prove a kernel-checked Mantel
certificate, its exact finite SOS identity, its real-weighted form, and
`4 * |E| ≤ |V|²` for every finite triangle-free graph, including the empty one.

For compatibility with the supplied data, the file also transcribes and
verifies the PSD and flag nonnegativity of **one** actual seven-vertex block:
zero-based block 3 of `flag7_all_19over80.json` (SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`).
This is not a formal verification of the other 16 blocks, their combined
seven-vertex residual coefficients, or either complete seven-vertex inequality.
-/

namespace FiniteFlagAlgebra

open Finset
open scoped BigOperators

universe u v w

section Sampling

variable {V I J K L : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype K]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Weight of one ordered sample.  There is deliberately no injectivity test. -/
def mapWeight (wt : V → 𝕜) (s : I → V) : 𝕜 := ∏ i, wt (s i)

/-- Finite, independent, with-replacement sampling.  `wt` need not be normalized. -/
noncomputable def average (wt : V → 𝕜) (f : (I → V) → 𝕜) : 𝕜 := by
  classical
  exact ∑ s : I → V, mapWeight wt s * f s

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
@[simp] theorem average_zero (wt : V → 𝕜) :
    average wt (fun _ : I → V => 0) = 0 := by
  classical
  simp [average]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem average_congr (wt : V → 𝕜) {f g : (I → V) → 𝕜}
    (h : ∀ s, f s = g s) : average wt f = average wt g := by
  classical
  unfold average
  apply Finset.sum_congr rfl
  intro s hs
  rw [h]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem average_add (wt : V → 𝕜) (f g : (I → V) → 𝕜) :
    average wt (fun s => f s + g s) = average wt f + average wt g := by
  classical
  simp only [average, mul_add, Finset.sum_add_distrib]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem average_sub (wt : V → 𝕜) (f g : (I → V) → 𝕜) :
    average wt (fun s => f s - g s) = average wt f - average wt g := by
  classical
  simp only [average, mul_sub, Finset.sum_sub_distrib]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem average_const_mul (wt : V → 𝕜) (c : 𝕜) (f : (I → V) → 𝕜) :
    average wt (fun s => c * f s) = c * average wt f := by
  classical
  simp only [average, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  ring

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem average_sum (wt : V → 𝕜) (t : Finset L) (f : L → (I → V) → 𝕜) :
    average wt (fun s => ∑ l ∈ t, f l s) = ∑ l ∈ t, average wt (f l) := by
  classical
  simp only [average, Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype V] in
theorem mapWeight_nonneg (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v) (s : I → V) :
    0 ≤ mapWeight wt s := by
  exact Finset.prod_nonneg fun i hi => hwt (s i)

theorem average_nonneg (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v)
    (f : (I → V) → 𝕜) (hf : ∀ s, 0 ≤ f s) : 0 ≤ average wt f := by
  classical
  exact Finset.sum_nonneg fun s hs => mul_nonneg (mapWeight_nonneg wt hwt s) (hf s)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Reindexing all maps is a genuine bijection, even when maps are noninjective. -/
theorem average_equiv (wt : V → 𝕜) (e : I ≃ J) (f : (I → V) → 𝕜) :
    average wt f = average wt (fun s : J → V => f (fun i => s (e i))) := by
  classical
  unfold average mapWeight
  calc
    (∑ s : I → V, (∏ i, wt (s i)) * f s) =
        ∑ s : J → V, (∏ i, wt (s (e i))) * f (fun i => s (e i)) := by
          simpa [Equiv.arrowCongr, Function.comp_def] using
            ((Equiv.arrowCongr e.symm (Equiv.refl V)).sum_comp
              (fun s : I → V => (∏ i, wt (s i)) * f s)).symm
    _ = ∑ s : J → V, (∏ j, wt (s j)) * f (fun i => s (e i)) := by
      apply Finset.sum_congr rfl
      intro s hs
      congr 1
      exact e.prod_comp (fun j => wt (s j))

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Splitting the index set splits an all-map sample into two independent samples. -/
theorem average_sum_type (wt : V → 𝕜) (f : (I ⊕ J → V) → 𝕜) :
    average wt f = average wt (fun a : I → V =>
      average wt (fun b : J → V => f (Sum.elim a b))) := by
  classical
  let : DecidableEq (I ⊕ J) := Classical.decEq _
  unfold average mapWeight
  calc
    (∑ s : I ⊕ J → V, (∏ i, wt (s i)) * f s) =
        ∑ p : (I → V) × (J → V),
          ((∏ i, wt (p.1 i)) * (∏ j, wt (p.2 j))) * f (Sum.elim p.1 p.2) := by
      simpa [Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow, Function.comp_def] using
        ((Equiv.sumArrowEquivProdArrow I J V).symm.sum_comp
          (fun s : I ⊕ J → V => (∏ i, wt (s i)) * f s)).symm
    _ = ∑ a : I → V, (∏ i, wt (a i)) *
          ∑ b : J → V, (∏ j, wt (b j)) * f (Sum.elim a b) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Independence, with no normalization or nonemptiness hypothesis. -/
theorem average_mul_separate (wt : V → 𝕜) (f : (I → V) → 𝕜) (g : (J → V) → 𝕜) :
    average wt (fun s : I ⊕ J → V =>
      f (fun i => s (Sum.inl i)) * g (fun j => s (Sum.inr j))) =
      average wt f * average wt g := by
  classical
  rw [average_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp_rw [average_const_mul]
  unfold average
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Total mass of the all-map sample.  This also covers an empty vertex type. -/
theorem average_one (wt : V → 𝕜) :
    average wt (fun _ : I → V => 1) = (∑ v, wt v) ^ Fintype.card I := by
  classical
  simp only [average, mapWeight, mul_one]
  rw [← Fintype.prod_sum]
  simp

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Dropping independent padding is exact when the vertex weights sum to one. -/
theorem average_ignore_right (wt : V → 𝕜) (hwt : ∑ v, wt v = 1)
    (f : (I → V) → 𝕜) :
    average wt (fun s : I ⊕ J → V => f (fun i => s (Sum.inl i))) = average wt f := by
  have h := average_mul_separate wt f (fun _ : J → V => (1 : 𝕜))
  simpa [average_one, hwt] using h

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The exact product/flag identity: the two extension samples are independent
conditional on the root, but each may repeat vertices, including root vertices. -/
theorem average_shared_root (wt : V → 𝕜)
    (f g : (I ⊕ J → V) → 𝕜) :
    average wt (fun s : I ⊕ (J ⊕ J) → V =>
      f (Sum.elim (fun i => s (Sum.inl i))
        (fun j => s (Sum.inr (Sum.inl j)))) *
      g (Sum.elim (fun i => s (Sum.inl i))
        (fun j => s (Sum.inr (Sum.inr j))))) =
    average wt (fun r : I → V =>
      average wt (fun a : J → V => f (Sum.elim r a)) *
      average wt (fun b : J → V => g (Sum.elim r b))) := by
  rw [average_sum_type]
  apply average_congr
  intro r
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact average_mul_separate wt (fun a => f (Sum.elim r a)) (fun b => g (Sum.elim r b))

/-- A rooted flag square is nonnegative for every finite nonnegative weight. -/
theorem average_shared_root_square_nonneg (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v)
    (f : (I ⊕ J → V) → 𝕜) :
    0 ≤ average wt (fun s : I ⊕ (J ⊕ J) → V =>
      f (Sum.elim (fun i => s (Sum.inl i))
        (fun j => s (Sum.inr (Sum.inl j)))) *
      f (Sum.elim (fun i => s (Sum.inl i))
        (fun j => s (Sum.inr (Sum.inr j))))) := by
  rw [average_shared_root]
  exact average_nonneg wt hwt _ (fun r => mul_self_nonneg _)

end Sampling

namespace SamplingSanity

/-- Three positions sampled from a singleton have total mass one: all three
positions necessarily repeat the same vertex. -/
theorem singleton_triple_mass :
    average (fun _ : Fin 1 => (1 : ℚ)) (fun _ : Fin 3 → Fin 1 => 1) = 1 := by
  rw [average_one]
  norm_num

/-- In contrast there is no injection from these three positions into that
host; an injection-only interpretation would lose the entire mass. -/
theorem singleton_triple_not_injective :
    ¬ Function.Injective (fun _ : Fin 3 => (0 : Fin 1)) := by
  intro h
  have h01 : (0 : Fin 3) = 1 := h (show (0 : Fin 1) = 0 from rfl)
  exact (by decide : (0 : Fin 3) ≠ 1) h01

end SamplingSanity

section Configurations

/-- An adjacency table and vertex colors.  Validity is deliberately a
separate predicate: coefficient checkers may enumerate a compact encoding. -/
structure Configuration (I C : Type*) where
  edge : I → I → Bool
  color : I → C

namespace Configuration

variable {I J K C : Type*}

/-- Restriction/pullback along an arbitrary map, *not* just an injection. -/
def pull (H : Configuration J C) (s : I → J) : Configuration I C where
  edge i j := H.edge (s i) (s j)
  color i := H.color (s i)

@[simp] theorem pull_edge (H : Configuration J C) (s : I → J) (i j : I) :
    (H.pull s).edge i j = H.edge (s i) (s j) := rfl

@[simp] theorem pull_color (H : Configuration J C) (s : I → J) (i : I) :
    (H.pull s).color i = H.color (s i) := rfl

@[simp] theorem pull_pull (H : Configuration K C) (s : J → K) (t : I → J) :
    (H.pull s).pull t = H.pull (fun i => s (t i)) := rfl

/-- Adjacency is symmetric and irreflexive. -/
def Simple (H : Configuration I C) : Prop :=
  (∀ i, H.edge i i = false) ∧ (∀ i j, H.edge i j = H.edge j i)

/-- No three (possibly repeated) positions form a triangle. -/
def TriangleFree (H : Configuration I C) : Prop :=
  ∀ i j k, H.edge i j = true → H.edge i k = true → H.edge j k = false

theorem Simple.pull {H : Configuration J C} (h : H.Simple) (s : I → J) :
    (H.pull s).Simple := ⟨fun i => h.1 (s i), fun i j => h.2 (s i) (s j)⟩

theorem TriangleFree.pull {H : Configuration J C} (h : H.TriangleFree) (s : I → J) :
    (H.pull s).TriangleFree := fun i j k => h (s i) (s j) (s k)

/-- If two sample positions pick the same vertex, the edge between them is
exactly false; they have the same color and all the same incidences. -/
theorem pull_repeated_positions {H : Configuration J C} (hsimple : H.Simple)
    (s : I → J) {i j : I} (h : s i = s j) :
    (H.pull s).edge i j = false ∧ (H.pull s).color i = (H.pull s).color j ∧
      ∀ k, (H.pull s).edge i k = (H.pull s).edge j k := by
  constructor
  · simpa only [pull_edge, h] using hsimple.1 (s j)
  · constructor
    · simpa only [pull_color] using congrArg H.color h
    · intro k
      simp only [pull_edge, h]

/-- Turn any finite simple graph with vertex colors into a Boolean table. -/
def ofSimpleGraph (G : SimpleGraph I) [DecidableRel G.Adj] (color : I → C) :
    Configuration I C where
  edge i j := decide (G.Adj i j)
  color := color

theorem ofSimpleGraph_simple (G : SimpleGraph I) [DecidableRel G.Adj] (color : I → C) :
    (ofSimpleGraph G color).Simple := by
  constructor
  · intro i
    simp [ofSimpleGraph]
  · intro i j
    simp only [ofSimpleGraph]
    congr 1
    exact propext (G.adj_comm i j)

theorem ofSimpleGraph_triangleFree (G : SimpleGraph I) [DecidableRel G.Adj]
    (color : I → C) (h : G.CliqueFree 3) :
    (ofSimpleGraph G color).TriangleFree := by
  classical
  intro i j k hij hik
  simp only [ofSimpleGraph, decide_eq_true_eq] at hij hik
  simp only [ofSimpleGraph, decide_eq_false_iff_not]
  intro hjk
  exact h {i, j, k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij, hik, hjk⟩)

end Configuration

variable {V I C : Type*} [Fintype V] [Fintype I]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The density of a labeled configuration statistic in a finite weighted graph. -/
noncomputable def density (wt : V → 𝕜) (H : Configuration V C)
    (f : Configuration I C → 𝕜) : 𝕜 :=
  average wt (fun s : I → V => f (H.pull s))

/-- Average over all orderings of the *small* labeled configuration.  This is
how the coefficient tables in the supplied 7-vertex verifier are normalized.
It does not impose injectivity on the host sample. -/
def symmetrize [DecidableEq I] (f : Configuration I C → 𝕜)
    (H : Configuration I C) : 𝕜 :=
  (Fintype.card (Equiv.Perm I) : 𝕜)⁻¹ * ∑ σ : Equiv.Perm I, f (H.pull σ)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The host all-map sampling law is invariant under relabeling positions. -/
theorem density_pull_perm (wt : V → 𝕜) (H : Configuration V C)
    (f : Configuration I C → 𝕜) (σ : Equiv.Perm I) :
    density wt H (fun D => f (D.pull σ)) = density wt H f := by
  unfold density
  simpa only [Configuration.pull_pull] using
    (average_equiv wt σ (fun s : I → V => f (H.pull s))).symm

/-- Averaging small labeled coefficients over permutations does not change
what is sampled from a finite graph. -/
theorem density_symmetrize [DecidableEq I] (wt : V → 𝕜) (H : Configuration V C)
    (f : Configuration I C → 𝕜) : density wt H (symmetrize f) = density wt H f := by
  classical
  unfold density symmetrize
  rw [average_const_mul, average_sum]
  have hσ (σ : Equiv.Perm I) :
      average wt (fun s : I → V => f ((H.pull s).pull σ)) =
        average wt (fun s : I → V => f (H.pull s)) :=
    density_pull_perm wt H f σ
  simp_rw [hσ]
  have hc : (Fintype.card (Equiv.Perm I) : 𝕜) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm I) ≠ 0)
  simp [hc]

end Configurations


section RootedBlocks

variable {V I R E P A C : Type*}
variable [Fintype V] [Fintype I] [Fintype R] [Fintype E] [Fintype P] [Fintype A]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Locations of the roots and the first extension in a disjoint index split. -/
def firstFlagIndex (e : (R ⊕ (E ⊕ E)) ⊕ P ≃ I) : R ⊕ E → I :=
  Sum.elim (fun r => e (Sum.inl (Sum.inl r)))
    (fun a => e (Sum.inl (Sum.inr (Sum.inl a))))

/-- The roots are shared, but the second extension has fresh positions.
The sampled *vertices* need not be distinct. -/
def secondFlagIndex (e : (R ⊕ (E ⊕ E)) ⊕ P ≃ I) : R ⊕ E → I :=
  Sum.elim (fun r => e (Sum.inl (Sum.inl r)))
    (fun a => e (Sum.inl (Sum.inr (Sum.inr a))))

/-- The coefficient of a product of two rooted flags at one labeled graph. -/
def flagProduct (e : (R ⊕ (E ⊕ E)) ⊕ P ≃ I)
    (f g : Configuration (R ⊕ E) C → 𝕜) (D : Configuration I C) : 𝕜 :=
  f (D.pull (firstFlagIndex e)) * g (D.pull (secondFlagIndex e))

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Exact finite flag-product identity, including any unused padding positions.
Only positions are disjoint; their images can coincide with each other or roots. -/
theorem density_flagProduct (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) (e : (R ⊕ (E ⊕ E)) ⊕ P ≃ I)
    (f g : Configuration (R ⊕ E) C → 𝕜) :
    density wt H (flagProduct e f g) =
      average wt (fun r : R → V =>
        average wt (fun a : E → V => f (H.pull (Sum.elim r a))) *
        average wt (fun b : E → V => g (H.pull (Sum.elim r b)))) := by
  classical
  let F : (I → V) → 𝕜 := fun s => flagProduct e f g (H.pull s)
  let T : (R ⊕ (E ⊕ E) → V) → 𝕜 := fun s =>
    f (H.pull (Sum.elim (fun r => s (Sum.inl r))
      (fun a => s (Sum.inr (Sum.inl a))))) *
    g (H.pull (Sum.elim (fun r => s (Sum.inl r))
      (fun a => s (Sum.inr (Sum.inr a)))))
  calc
    density wt H (flagProduct e f g) =
        average wt (fun s : (R ⊕ (E ⊕ E)) ⊕ P → V => F (fun i => s (e.symm i))) := by
      exact average_equiv wt e.symm F
    _ = average wt (fun s : (R ⊕ (E ⊕ E)) ⊕ P → V =>
          T (fun i => s (Sum.inl i))) := by
      apply average_congr
      intro s
      have hfirst : (fun x : R ⊕ E => s (e.symm (firstFlagIndex e x))) =
          Sum.elim (fun r => s (Sum.inl (Sum.inl r)))
            (fun a => s (Sum.inl (Sum.inr (Sum.inl a)))) := by
        funext x
        cases x <;> simp [firstFlagIndex]
      have hsecond : (fun x : R ⊕ E => s (e.symm (secondFlagIndex e x))) =
          Sum.elim (fun r => s (Sum.inl (Sum.inl r)))
            (fun a => s (Sum.inl (Sum.inr (Sum.inr a)))) := by
        funext x
        cases x <;> simp [secondFlagIndex]
      simp only [F, T, flagProduct, Configuration.pull_pull, hfirst, hsecond]
    _ = average wt T := average_ignore_right wt hunit T
    _ = _ := by
      exact average_shared_root wt
        (fun s : R ⊕ E → V => f (H.pull s))
        (fun s : R ⊕ E → V => g (H.pull s))

/-- A general finite quadratic form, in the same `Qᵢⱼ` convention used by
an SDP certificate.  Symmetry is not needed for soundness, only this sign. -/
def quadratic (Q : A → A → 𝕜) (x : A → 𝕜) : 𝕜 :=
  ∑ i, ∑ j, Q i j * x i * x j

/-- The symmetrized local coefficient of a positive-semidefinite flag block. -/
def matrixFlagCoefficient [DecidableEq I] (e : (R ⊕ (E ⊕ E)) ⊕ P ≃ I)
    (flags : A → Configuration (R ⊕ E) C → 𝕜) (Q : A → A → 𝕜)
    (D : Configuration I C) : 𝕜 :=
  ∑ i, ∑ j, Q i j * symmetrize (flagProduct e (flags i) (flags j)) D

/-- The local matrix coefficient becomes exactly the quadratic form of the
conditional flag-density vector.  This is a finite identity, not a limit. -/
theorem density_matrixFlagCoefficient [DecidableEq I]
    (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) (e : (R ⊕ (E ⊕ E)) ⊕ P ≃ I)
    (flags : A → Configuration (R ⊕ E) C → 𝕜) (Q : A → A → 𝕜) :
    density wt H (matrixFlagCoefficient e flags Q) =
      average wt (fun r : R → V =>
        quadratic Q (fun i => average wt (fun a : E → V => flags i (H.pull (Sum.elim r a))))) := by
  classical
  calc
    density wt H (matrixFlagCoefficient e flags Q) =
        ∑ i, ∑ j, Q i j * density wt H (symmetrize (flagProduct e (flags i) (flags j))) := by
      unfold density matrixFlagCoefficient
      simp_rw [average_sum, average_const_mul]
    _ = ∑ i, ∑ j, Q i j * average wt (fun r : R → V =>
          average wt (fun a : E → V => flags i (H.pull (Sum.elim r a))) *
          average wt (fun b : E → V => flags j (H.pull (Sum.elim r b)))) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [density_symmetrize, density_flagProduct wt hunit]
    _ = _ := by
      simp only [quadratic, mul_assoc, average_sum, average_const_mul]

/-- A valid PSD block has nonnegative density on every weighted finite graph;
no simplicity, triangle-free, or color restriction is needed for this lemma. -/
theorem density_matrixFlagCoefficient_nonneg [DecidableEq I]
    (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) (e : (R ⊕ (E ⊕ E)) ⊕ P ≃ I)
    (flags : A → Configuration (R ⊕ E) C → 𝕜) (Q : A → A → 𝕜)
    (hQ : ∀ x : A → 𝕜, 0 ≤ quadratic Q x) :
    0 ≤ density wt H (matrixFlagCoefficient e flags Q) := by
  rw [density_matrixFlagCoefficient wt hunit]
  exact average_nonneg wt hwt _ (fun r => hQ _)

end RootedBlocks


section Certificate

variable (I C 𝕜 : Type*) [Fintype I] [DecidableEq I]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- One heterogeneous PSD block in a finite flag certificate.  A root-type
condition can be included in each flag (by returning zero when the type does
not match).  `matrix` may be an SDP matrix `Q`; a change of basis such as the
stored `N` is absorbed into the flag functions. -/
structure Block where
  roots : ℕ
  extension : ℕ
  padding : ℕ
  dimension : ℕ
  positions : (Fin roots ⊕ (Fin extension ⊕ Fin extension)) ⊕ Fin padding ≃ I
  flags : Fin dimension → Configuration (Fin roots ⊕ Fin extension) C → 𝕜
  matrix : Fin dimension → Fin dimension → 𝕜
  psd : ∀ x : Fin dimension → 𝕜, 0 ≤ quadratic matrix x

variable {I C 𝕜}

/-- The computable local coefficient of a certified block. -/
def Block.coefficient (b : Block I C 𝕜) : Configuration I C → 𝕜 :=
  matrixFlagCoefficient b.positions b.flags b.matrix

theorem Block.density_nonneg {V : Type*} [Fintype V] (b : Block I C 𝕜)
    (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) : 0 ≤ density wt H b.coefficient :=
  density_matrixFlagCoefficient_nonneg wt hwt hunit H b.positions b.flags b.matrix b.psd

/-- A finite sum of heterogeneous blocks remains nonnegative. -/
theorem density_blocks_nonneg {V B : Type*} [Fintype V] [Fintype B]
    (blocks : B → Block I C 𝕜) (wt : V → 𝕜)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) :
    0 ≤ density wt H (fun D => ∑ b, (blocks b).coefficient D) := by
  classical
  unfold density
  rw [average_sum]
  exact Finset.sum_nonneg fun b hb => (blocks b).density_nonneg wt hwt hunit H

/-- Certificate soundness for any sample-closed admissibility condition,
including extra vertex colors and other local forbidden patterns. -/
theorem certificate_sound {V B : Type*} [Fintype V] [Fintype B]
    (blocks : B → Block I C 𝕜) (target : Configuration I C → 𝕜)
    (admissible : Configuration I C → Prop)
    (hcheck : ∀ D, admissible D → (∑ b, (blocks b).coefficient D) ≤ target D)
    (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) (hH : ∀ s : I → V, admissible (H.pull s)) :
    0 ≤ density wt H target := by
  classical
  have hblocks := density_blocks_nonneg blocks wt hwt hunit H
  have hrem : 0 ≤ average wt (fun s : I → V =>
      target (H.pull s) - ∑ b, (blocks b).coefficient (H.pull s)) :=
    average_nonneg wt hwt _ (fun s => sub_nonneg.mpr (hcheck (H.pull s) (hH s)))
  rw [average_sub] at hrem
  change 0 ≤ density wt H target - density wt H (fun D => ∑ b, (blocks b).coefficient D) at hrem
  linarith

/-- The triangle-free specialization: repetitions are covered by pullback
of simplicity and of triangle-freeness along arbitrary maps. -/
theorem triangle_free_certificate {V B : Type*} [Fintype V] [Fintype B]
    (blocks : B → Block I C 𝕜) (target : Configuration I C → 𝕜)
    (hcheck : ∀ D : Configuration I C, D.Simple → D.TriangleFree →
      (∑ b, (blocks b).coefficient D) ≤ target D)
    (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) (hsimple : H.Simple) (htriangle : H.TriangleFree) :
    0 ≤ density wt H target := by
  apply certificate_sound blocks target (fun D => D.Simple ∧ D.TriangleFree)
    (fun D hD => hcheck D hD.1 hD.2) wt hwt hunit H
  intro s
  exact ⟨hsimple.pull s, htriangle.pull s⟩

end Certificate


section EncodedConfigurations

/-- A position for each unordered edge of `Fin n`.  This compact encoding has
`2^(n choose 2)` adjacency tables, rather than `2^(n*n)` arbitrary tables. -/
abbrev EdgePosition (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Labeled simple graphs with arbitrary finite vertex colors. -/
abbrev Encoded (n : ℕ) (C : Type*) := (EdgePosition n → Bool) × (Fin n → C)

namespace Encoded

/-- Decode the upper-triangular bit table to a loopless symmetric relation. -/
def decode {n : ℕ} {C : Type*} (p : Encoded n C) : Configuration (Fin n) C where
  edge i j := if h : i < j then p.1 ⟨(i, j), h⟩
    else if h : j < i then p.1 ⟨(j, i), h⟩ else false
  color := p.2

/-- Encode any table; `decode_encode` states when this is lossless. -/
def encode {n : ℕ} {C : Type*} (D : Configuration (Fin n) C) : Encoded n C :=
  (fun p => D.edge p.1.1 p.1.2, D.color)

theorem decode_simple {n : ℕ} {C : Type*} (p : Encoded n C) : (decode p).Simple := by
  constructor
  · intro i
    simp [decode]
  · intro i j
    by_cases h : i < j
    · have h' : ¬ j < i := not_lt_of_ge (le_of_lt h)
      simp [decode, h, h']
    · by_cases h' : j < i
      · simp [decode, h, h']
      · have hij : i = j := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
        subst j
        simp [decode]

/-- Every simple table is represented, including tables obtained by sampling
with repeated host vertices.  No classification or generator is trusted. -/
theorem decode_encode {n : ℕ} {C : Type*} (D : Configuration (Fin n) C)
    (hsimple : D.Simple) : decode (encode D) = D := by
  cases D with
  | mk edge color =>
    dsimp [Configuration.Simple] at hsimple
    unfold decode encode
    congr 1
    funext i j
    by_cases h : i < j
    · simp [h]
    · by_cases h' : j < i
      · simp [h, h', hsimple.2]
      · have hij : i = j := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
        subst j
        simp [hsimple.1]

end Encoded

/-- Simplicity of a finite Boolean table is also a decidable finite check. -/
instance {I C : Type*} [Fintype I] [DecidableEq I] (D : Configuration I C) :
    Decidable D.Simple := by
  unfold Configuration.Simple
  infer_instance

/-- Triangle-freeness of a small Boolean table is decidable by finite search. -/
instance {I C : Type*} [Fintype I] [DecidableEq I] (D : Configuration I C) :
    Decidable D.TriangleFree := by
  unfold Configuration.TriangleFree
  infer_instance

/-- A locally checked inequality on all compact codes is a sound certificate
for every finite colored triangle-free graph, with arbitrary rational or real
nonnegative normalized vertex weights. -/
theorem encoded_triangle_free_certificate
    {n : ℕ} {C 𝕜 V B : Type*} [Fintype V] [Fintype B]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (blocks : B → Block (Fin n) C 𝕜) (target : Configuration (Fin n) C → 𝕜)
    (hcheck : ∀ p : Encoded n C, (Encoded.decode p).TriangleFree →
      (∑ b, (blocks b).coefficient (Encoded.decode p)) ≤ target (Encoded.decode p))
    (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) (hsimple : H.Simple) (htriangle : H.TriangleFree) :
    0 ≤ density wt H target := by
  apply triangle_free_certificate blocks target _ wt hwt hunit H hsimple htriangle
  intro D hsimpleD htriD
  have heq := Encoded.decode_encode D hsimpleD
  have h := hcheck (Encoded.encode D) (by simpa [heq] using htriD)
  simpa [heq] using h

/-- The same interface directly for mathlib's `SimpleGraph.CliqueFree 3`. -/
theorem encoded_simpleGraph_certificate
    {n : ℕ} {C 𝕜 V B : Type*} [Fintype V] [Fintype B]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (blocks : B → Block (Fin n) C 𝕜) (target : Configuration (Fin n) C → 𝕜)
    (hcheck : ∀ p : Encoded n C, (Encoded.decode p).TriangleFree →
      (∑ b, (blocks b).coefficient (Encoded.decode p)) ≤ target (Encoded.decode p))
    (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) (colors : V → C) :
    0 ≤ density wt (Configuration.ofSimpleGraph G colors) target :=
  encoded_triangle_free_certificate blocks target hcheck wt hwt hunit _
    (Configuration.ofSimpleGraph_simple G colors)
    (Configuration.ofSimpleGraph_triangleFree G colors hG)

end EncodedConfigurations


section PositiveMatrices

variable {A B : Type*} [Fintype A] [Fintype B]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Exact expansion of a rational Gram/LDL certificate into weighted squares.
The entries `N i b` need not be square or invertible. -/
theorem quadratic_weighted_gram (N : A → B → 𝕜) (d : B → 𝕜) (x : A → 𝕜) :
    quadratic (fun i j => ∑ b, d b * N i b * N j b) x =
      ∑ b, d b * (∑ i, N i b * x i) ^ 2 := by
  classical
  calc
    quadratic (fun i j => ∑ b, d b * N i b * N j b) x =
        ∑ i, ∑ j, ∑ b, (d b * N i b * N j b) * x i * x j := by
      simp only [quadratic, Finset.sum_mul]
    _ = ∑ i, ∑ b, ∑ j, (d b * N i b * N j b) * x i * x j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ i, ∑ j, (d b * N i b * N j b) * x i * x j := by
      rw [Finset.sum_comm]
    _ = ∑ b, d b * (∑ i, N i b * x i) ^ 2 := by
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

/-- A decomposition into nonnegative rational weighted squares is a
checkable proof of the PSD hypothesis expected by `Block`. -/
theorem quadratic_nonneg_of_weighted_gram (N : A → B → 𝕜) (d : B → 𝕜)
    (hd : ∀ b, 0 ≤ d b) (x : A → 𝕜) :
    0 ≤ quadratic (fun i j => ∑ b, d b * N i b * N j b) x := by
  rw [quadratic_weighted_gram]
  exact Finset.sum_nonneg fun b hb => mul_nonneg (hd b) (sq_nonneg _)

/-- Variant allowing the entries of the supplied matrix and factorization
to be checked separately by finite exact arithmetic. -/
theorem quadratic_nonneg_of_factorization (Q : A → A → 𝕜) (N : A → B → 𝕜)
    (d : B → 𝕜) (hd : ∀ b, 0 ≤ d b)
    (hQ : ∀ i j, Q i j = ∑ b, d b * N i b * N j b) :
    ∀ x : A → 𝕜, 0 ≤ quadratic Q x := by
  have heq : Q = fun i j => ∑ b, d b * N i b * N j b := by
    funext i j
    exact hQ i j
  rw [heq]
  exact quadratic_nonneg_of_weighted_gram N d hd

end PositiveMatrices


section CanonicalPositions

/-- The standard `r + k + k + p` ordering used by finite flag tables. -/
def canonicalPositions (r k p : ℕ) :
    (Fin r ⊕ (Fin k ⊕ Fin k)) ⊕ Fin p ≃ Fin ((r + (k + k)) + p) :=
  (Equiv.sumCongr (Equiv.sumCongr (Equiv.refl (Fin r)) finSumFinEquiv)
    (Equiv.refl (Fin p))).trans
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin p))).trans finSumFinEquiv)

end CanonicalPositions

section DensityTranslation

variable {V I J P C : Type*} [Fintype V] [Fintype I] [Fintype J] [Fintype P]
variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Independent unused sample positions can be deleted exactly.  Supplying
an equivalence makes the chosen positions explicitly distinct as positions,
without requiring the sampled vertices to be distinct. -/
theorem density_restrict (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) (e : J ⊕ P ≃ I) (f : Configuration J C → 𝕜) :
    density wt H (fun D => f (D.pull (fun j => e (Sum.inl j)))) = density wt H f := by
  classical
  let F : (I → V) → 𝕜 := fun s => f ((H.pull s).pull (fun j => e (Sum.inl j)))
  calc
    density wt H (fun D => f (D.pull (fun j => e (Sum.inl j)))) =
        average wt (fun s : J ⊕ P → V => F (fun i => s (e.symm i))) :=
      average_equiv wt e.symm F
    _ = average wt (fun s : J ⊕ P → V =>
          f (H.pull (fun j => s (Sum.inl j)))) := by
      apply average_congr
      intro s
      simp [F, Configuration.pull_pull]
    _ = density wt H f := average_ignore_right wt hunit (fun s : J → V => f (H.pull s))

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Sampling a single position is the ordinary weighted vertex sum. -/
theorem average_unique {U : Type*} [Fintype U] [Unique U] (wt : V → 𝕜)
    (f : (U → V) → 𝕜) :
    average wt f = ∑ v, wt v * f (fun _ => v) := by
  classical
  let : DecidableEq U := Classical.decEq _
  unfold average mapWeight
  have hc (v : V) : (uniqueElim v : U → V) = fun _ => v := by
    funext i
    exact uniqueElim_const v i
  calc
    (∑ s : U → V, (∏ u, wt (s u)) * f s) =
        ∑ v : V, (∏ u : U, wt v) * f (fun _ => v) := by
      simpa [Equiv.funUnique_symm_apply, hc] using
        ((Equiv.funUnique U V).symm.sum_comp
          (fun s : U → V => (∏ u, wt (s u)) * f s)).symm
    _ = _ := by simp

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Density of a product on disjoint positions factors exactly, even for a
finite host and even when the two vertex samples happen to agree. -/
theorem density_disjoint_product (wt : V → 𝕜) (hunit : ∑ v, wt v = 1)
    {K : Type*} [Fintype K] (H : Configuration V C) (e : (J ⊕ K) ⊕ P ≃ I)
    (f : Configuration J C → 𝕜) (g : Configuration K C → 𝕜) :
    density wt H (fun D =>
      f (D.pull (fun j => e (Sum.inl (Sum.inl j)))) *
      g (D.pull (fun k => e (Sum.inl (Sum.inr k))))) =
      density wt H f * density wt H g := by
  have h := density_restrict wt hunit H e
    (fun D : Configuration (J ⊕ K) C =>
      f (D.pull Sum.inl) * g (D.pull Sum.inr))
  simp only [Configuration.pull_pull] at h
  rw [h]
  exact average_mul_separate wt (fun s : J → V => f (H.pull s))
    (fun s : K → V => g (H.pull s))

end DensityTranslation

namespace MantelExample

/-- A Boolean edge represented as a rational indicator. -/
def edgeValue {I C : Type*} (D : Configuration I C) (i j : I) : ℚ :=
  if D.edge i j then 1 else 0

/-- One rooted flag: `1 - 2 1_{root ~ extension}`. -/
def flag (D : Configuration (Fin 1 ⊕ Fin 1) Unit) : ℚ :=
  1 - 2 * edgeValue D (Sum.inl 0) (Sum.inr 0)

/-- A one-dimensional PSD block; its density is the average of
`(1 - 2 d(root))²`. -/
def block : Block (Fin 3) Unit ℚ where
  roots := 1
  extension := 1
  padding := 0
  dimension := 1
  positions := canonicalPositions 1 1 0
  flags := fun _ => flag
  matrix := fun _ _ => 1
  psd := by
    intro x
    simpa [quadratic, Fin.sum_univ_one] using mul_self_nonneg (x 0)

/-- The target is `1 - 2ρ`, with a spare third sampled position. -/
def target (D : Configuration (Fin 3) Unit) : ℚ :=
  symmetrize (fun E => 1 - 2 * edgeValue E 0 1) D

def blocks (_ : Fin 1) : Block (Fin 3) Unit ℚ := block

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The finite code really has the expected eight simple three-vertex graphs. -/
theorem number_of_codes : Fintype.card (Encoded 3 Unit) = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The local rational inequality is checked on all eight labeled simple
graphs on three vertices, with no external enumeration. -/
theorem check : ∀ p : Encoded 3 Unit, (Encoded.decode p).TriangleFree →
    (∑ b, (blocks b).coefficient (Encoded.decode p)) ≤ target (Encoded.decode p) := by
  decide +kernel


/-- The nonnegative coefficient remainder for the triangle-free proof.
For a permutation `(x,y,z)`, it is `2 Axy (1-Axz-Ayz)`. -/
def residual (D : Configuration (Fin 3) Unit) : ℚ :=
  symmetrize (fun E => 2 * edgeValue E 0 1 *
    (1 - edgeValue E 0 2 - edgeValue E 1 2)) D

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Exact local identity on *all* eight simple three-vertex graphs, including
the triangle.  Triangle-freeness is only needed to make the remainder nonnegative. -/
theorem local_identity : ∀ p : Encoded 3 Unit,
    target (Encoded.decode p) = block.coefficient (Encoded.decode p) +
      residual (Encoded.decode p) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The remainder is nonnegative on every triangle-free three-vertex code. -/
theorem residual_check : ∀ p : Encoded 3 Unit, (Encoded.decode p).TriangleFree →
    0 ≤ residual (Encoded.decode p) := by
  decide +kernel

/-- Sanity check: the triangle is not silently excluded from the encoding, and
its coefficient would violate the certificate if the hypothesis were dropped. -/
def triangleCode : Encoded 3 Unit := (fun _ => true, fun _ => ())

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem triangle_is_rejected : ¬ (Encoded.decode triangleCode).TriangleFree := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem triangle_violates_coefficient :
    target (Encoded.decode triangleCode) < block.coefficient (Encoded.decode triangleCode) := by
  decide +kernel

/-- The ordinary with-replacement ordered edge density, including the diagonal
(which contributes zero for a simple graph). -/
def edgeDensity {V : Type*} [Fintype V] (wt : V → ℚ) (H : Configuration V Unit) : ℚ :=
  ∑ x, ∑ y, wt x * wt y * edgeValue H x y

/-- The balanced complete bipartite graph `K₂,₂`, encoded without loops. -/
def sharpExample : Configuration (Fin 4) Unit where
  edge i j := decide ((i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val))
  color _ := ()

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A kernel-checked sanity test: uniform `K₂,₂` is triangle-free and
attains edge density `1/2`, so the constant in Mantel is sharp. -/
theorem sharpExample_attains_bound :
    sharpExample.Simple ∧ sharpExample.TriangleFree ∧
      (∑ _ : Fin 4, (1 / 4 : ℚ)) = 1 ∧
      edgeDensity (fun _ : Fin 4 => 1 / 4) sharpExample = 1 / 2 := by
  decide +kernel

/-- The block contributes exactly a finite sum of conditional squares. -/
theorem density_block_as_squares {V : Type*} [Fintype V] (wt : V → ℚ)
    (hunit : ∑ v, wt v = 1) (H : Configuration V Unit) :
    density wt H block.coefficient =
      ∑ x, wt x * (∑ y, wt y * (1 - 2 * edgeValue H x y)) ^ 2 := by
  have h := density_matrixFlagCoefficient wt hunit H block.positions block.flags block.matrix
  change density wt H block.coefficient =
    average wt (fun r : Fin 1 → V =>
      quadratic (fun _ _ : Fin 1 => (1 : ℚ))
        (fun _ => average wt (fun a : Fin 1 → V => flag (H.pull (Sum.elim r a))))) at h
  rw [average_unique] at h
  simp only [quadratic, Fin.sum_univ_one, one_mul] at h
  simp_rw [average_unique] at h
  have hflag (x y : V) :
      flag (H.pull (Sum.elim (fun _ => x) (fun _ => y))) =
        1 - 2 * edgeValue H x y := rfl
  simp_rw [hflag] at h
  simpa only [pow_two] using h

private def pairAndSpare : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 3 :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv

/-- Sampling positions 0 and 1 of a triple is the usual ordered edge sum;
the third sampled position integrates out to one. -/
theorem density_edge3 {V : Type*} [Fintype V] (wt : V → ℚ) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) :
    density wt H (fun D : Configuration (Fin 3) Unit => edgeValue D 0 1) =
      edgeDensity wt H := by
  classical
  let f : Configuration (Fin 1 ⊕ Fin 1) Unit → ℚ :=
    fun D => edgeValue D (Sum.inl 0) (Sum.inr 0)
  calc
    density wt H (fun D : Configuration (Fin 3) Unit => edgeValue D 0 1) =
        density wt H (fun D => f (D.pull (fun j => pairAndSpare (Sum.inl j)))) := by
      rfl
    _ = density wt H f := density_restrict wt hunit H pairAndSpare f
    _ = edgeDensity wt H := by
      unfold density edgeDensity
      rw [average_sum_type]
      simp_rw [average_unique]
      simp only [f, edgeValue, Configuration.pull_edge, Sum.elim_inl, Sum.elim_inr]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases hxy : H.edge x y = true <;> simp [hxy]

/-- Interpretation of the locally symmetrized target in the finite host. -/
theorem density_target {V : Type*} [Fintype V] (wt : V → ℚ) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) : density wt H target = 1 - 2 * edgeDensity wt H := by
  unfold target
  rw [density_symmetrize]
  unfold density
  rw [average_sub, average_const_mul, average_one]
  simp only [hunit, one_pow]
  have h := density_edge3 wt hunit H
  unfold density at h
  rw [h]

/-- The certificate identity after finite sampling.  It is valid for every
simple graph, even with triangles; only the last term can become negative. -/
theorem finite_identity {V : Type*} [Fintype V] (wt : V → ℚ) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) (hsimple : H.Simple) :
    1 - 2 * edgeDensity wt H =
      (∑ x, wt x * (∑ y, wt y * (1 - 2 * edgeValue H x y)) ^ 2) +
      density wt H residual := by
  have hid (s : Fin 3 → V) : target (H.pull s) =
      block.coefficient (H.pull s) + residual (H.pull s) := by
    have he := Encoded.decode_encode (H.pull s) (hsimple.pull s)
    have h := local_identity (Encoded.encode (H.pull s))
    simpa only [he] using h
  have h : density wt H target = density wt H block.coefficient + density wt H residual := by
    unfold density
    rw [← average_add]
    exact average_congr wt hid
  rw [density_target wt hunit, density_block_as_squares wt hunit] at h
  exact h

/-- The local residual check remains valid for repeated host vertices. -/
theorem density_residual_nonneg {V : Type*} [Fintype V] (wt : V → ℚ)
    (hwt : ∀ v, 0 ≤ wt v) (H : Configuration V Unit)
    (hsimple : H.Simple) (htriangle : H.TriangleFree) : 0 ≤ density wt H residual := by
  unfold density
  apply average_nonneg wt hwt
  intro s
  have he := Encoded.decode_encode (H.pull s) (hsimple.pull s)
  have ht : (Encoded.decode (Encoded.encode (H.pull s))).TriangleFree := by
    simpa only [he] using htriangle.pull s
  have h := residual_check (Encoded.encode (H.pull s)) ht
  simpa only [he] using h

/-- Weighted finite Mantel, obtained by the automatically checked block above.
The weights may be nonuniform; no graphon or asymptotic argument is involved. -/
theorem weighted_mantel {V : Type*} [Fintype V] (wt : V → ℚ)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    2 * edgeDensity wt (Configuration.ofSimpleGraph G (fun _ => ())) ≤ 1 := by
  have h := encoded_simpleGraph_certificate blocks target check wt hwt hunit G hG
    (fun _ => ())
  rw [density_target wt hunit] at h
  linarith


/-- The indicator sum over ordered pairs is exactly twice the unordered edge
count; loops contribute nothing. -/
theorem sum_ordered_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) else 0) =
      2 * (G.edgeFinset.card : ℚ) := by
  classical
  calc
    (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) else 0) =
        ∑ xy : V × V, if G.Adj xy.1 xy.2 then (1 : ℚ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = (((Finset.univ : Finset (V × V)).filter (fun xy => G.Adj xy.1 xy.2)).card : ℚ) := by
      exact Finset.sum_boole (fun xy : V × V => G.Adj xy.1 xy.2) Finset.univ
    _ = 2 * (G.edgeFinset.card : ℚ) := by
      rw [← G.two_mul_card_edgeFinset]
      norm_cast

/-- Uniform sampling has edge density `2|E|/n²`, not `2|E|/(n(n-1))`:
this distinction accounts exactly for repeated samples. -/
theorem uniform_edgeDensity_mul {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeDensity (fun _ => (Fintype.card V : ℚ)⁻¹)
        (Configuration.ofSimpleGraph G (fun _ => ())) * (Fintype.card V : ℚ)^2 =
      2 * (G.edgeFinset.card : ℚ) := by
  classical
  have hn : (Fintype.card V : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
  have he : edgeDensity (fun _ => (Fintype.card V : ℚ)⁻¹)
        (Configuration.ofSimpleGraph G (fun _ => ())) =
      (Fintype.card V : ℚ)⁻¹ ^ 2 *
        (∑ x : V, ∑ y : V, if G.Adj x y then (1 : ℚ) else 0) := by
    unfold edgeDensity edgeValue Configuration.ofSimpleGraph
    simp only [decide_eq_true_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  rw [he, sum_ordered_edges]
  field_simp

/-- Mantel's theorem in ordinary finite combinatorial form.  The empty graph
is included, and the bound is expressed without division. -/
theorem mantel_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  classical
  by_cases hV : Nonempty V
  · let : Nonempty V := hV
    let w : V → ℚ := fun _ => (Fintype.card V : ℚ)⁻¹
    have hn : (Fintype.card V : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card V ≠ 0)
    have hw0 : ∀ v, 0 ≤ w v := by
      intro v
      dsimp [w]
      positivity
    have hw1 : ∑ v, w v = 1 := by
      simp [w, hn]
    have hb := weighted_mantel w hw0 hw1 G hG
    have hs := mul_le_mul_of_nonneg_right hb (sq_nonneg (Fintype.card V : ℚ))
    have hm : edgeDensity w (Configuration.ofSimpleGraph G (fun _ => ())) *
        (Fintype.card V : ℚ)^2 = 2 * (G.edgeFinset.card : ℚ) :=
      uniform_edgeDensity_mul G
    have hrat : (4 : ℚ) * (G.edgeFinset.card : ℚ) ≤ (Fintype.card V : ℚ)^2 := by
      nlinarith
    exact_mod_cast hrat
  · have hzero : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)
    have hbound := G.card_edgeFinset_le_card_choose_two
    simp [hzero] at hbound
    simp [hzero, hbound]

/-- Mantel's theorem with the unordered edge set expressed as `Set.ncard`. -/
theorem mantel {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    4 * G.edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  simpa [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] using mantel_edgeFinset G hG

end MantelExample


/- ## Exact diagonal-dominance/congruence PSD certificates -/

open Matrix
open scoped Matrix

section Dominance
variable {A : Type*} [Fintype A] [DecidableEq A]

def offDiagonal (Q : A → A → ℚ) (i j : A) : ℚ := if i = j then 0 else Q i j

omit [Fintype A] in
theorem offDiagonal_symmetric (Q : A → A → ℚ) (h : ∀ i j, Q i j = Q j i) :
    ∀ i j, offDiagonal Q i j = offDiagonal Q j i := by
  intro i j
  by_cases hij : i = j
  · subst j; simp [offDiagonal]
  · simp [offDiagonal, hij, Ne.symm hij, h i j]

theorem sum_abs_offDiagonal (Q : A → A → ℚ) (i : A) :
    ∑ j, |offDiagonal Q i j| = ∑ j ∈ Finset.univ.erase i, |Q i j| := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [offDiagonal, if_true, abs_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
  simp [hij]

theorem pair_nonneg (a x y : ℚ) :
    0 ≤ |a| * (x^2 + y^2) + 2*a*x*y := by
  have h₁ : 0 ≤ |a| + a := by linarith [neg_abs_le a]
  have h₂ : 0 ≤ |a| - a := by linarith [le_abs_self a]
  have p := mul_nonneg h₁ (sq_nonneg (x+y))
  have q := mul_nonneg h₂ (sq_nonneg (x-y))
  nlinarith

theorem quadratic_diag_off (Q : A → A → ℚ) (x : A → ℚ) :
    quadratic Q x =
      (∑ i, Q i i * x i^2) + ∑ i, ∑ j, offDiagonal Q i j * x i * x j := by
  unfold quadratic
  have h (i j : A) : Q i j * x i * x j =
      (if i = j then Q i i * x i^2 else 0) + offDiagonal Q i j * x i * x j := by
    by_cases hij : i = j
    · subst j; simp [offDiagonal, pow_two, mul_assoc]
    · simp [offDiagonal, hij]
  simp_rw [h, Finset.sum_add_distrib]
  simp

theorem offDiagonal_abs_balance (Q : A → A → ℚ) (hsym : ∀ i j, Q i j = Q j i)
    (x : A → ℚ) :
    (∑ i, ∑ j, |offDiagonal Q i j| * x i^2) =
      ∑ i, ∑ j, |offDiagonal Q i j| * x j^2 := by
  calc
    (∑ i, ∑ j, |offDiagonal Q i j| * x i^2) =
        ∑ j, ∑ i, |offDiagonal Q i j| * x i^2 := Finset.sum_comm
    _ = ∑ j, ∑ i, |offDiagonal Q j i| * x i^2 := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [offDiagonal_symmetric Q hsym i j]

theorem quadratic_diag_dominant_identity (Q : A → A → ℚ)
    (hsym : ∀ i j, Q i j = Q j i) (x : A → ℚ) :
    2 * quadratic Q x =
      2 * (∑ i, (Q i i - ∑ j, |offDiagonal Q i j|) * x i^2) +
      ∑ i, ∑ j, (|offDiagonal Q i j| * (x i^2 + x j^2) +
        2 * offDiagonal Q i j * x i * x j) := by
  let D : ℚ := ∑ i, Q i i * x i^2
  let E : ℚ := ∑ i, ∑ j, |offDiagonal Q i j| * x i^2
  let F : ℚ := ∑ i, ∑ j, offDiagonal Q i j * x i * x j
  have hb : (∑ i, ∑ j, |offDiagonal Q i j| * x j^2) = E :=
    (offDiagonal_abs_balance Q hsym x).symm
  have hr : (∑ i, (Q i i - ∑ j, |offDiagonal Q i j|) * x i^2) = D - E := by
    simp only [D, E, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have hp : (∑ i, ∑ j, (|offDiagonal Q i j| * (x i^2 + x j^2) +
          2 * offDiagonal Q i j * x i * x j)) = E + E + 2 * F := by
    have hc : (∑ i, ∑ j, 2 * offDiagonal Q i j * x i * x j) = 2 * F := by
      simp only [F, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hb, hc]
  rw [hr, hp, quadratic_diag_off]
  change 2 * (D + F) = 2 * (D - E) + (E + E + 2*F)
  ring

/-- Weak symmetric row diagonal dominance with nonnegative diagonal gives PSD. -/
theorem quadratic_nonneg_of_diagonal_dominance
    (Q : A → A → ℚ) (hsym : ∀ i j, Q i j = Q j i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |Q i j|) ≤ Q i i) :
    ∀ x : A → ℚ, 0 ≤ quadratic Q x := by
  intro x
  have hr : 0 ≤ ∑ i, (Q i i - ∑ j, |offDiagonal Q i j|) * x i^2 := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (sub_nonneg.mpr (by rw [sum_abs_offDiagonal]; exact hdom i)) (sq_nonneg _)
  have hp : 0 ≤ ∑ i, ∑ j, (|offDiagonal Q i j| * (x i^2 + x j^2) +
      2 * offDiagonal Q i j * x i * x j) := by
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact pair_nonneg _ _ _
  have hid := quadratic_diag_dominant_identity Q hsym x
  linarith


omit [DecidableEq A] in
/-- Equivalence between our coefficient quadratic and mathlib's real-star
matrix quadratic, specialized to rational coefficients. -/
theorem quadratic_nonneg_of_matrix_psd (Q : Matrix A A ℚ) (hQ : Q.PosSemidef) :
    ∀ x : A → ℚ, 0 ≤ quadratic Q x := by
  intro x
  have h := hQ.dotProduct_mulVec_nonneg x
  simpa [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_assoc, mul_comm, mul_left_comm] using h

omit [DecidableEq A] in
theorem matrix_psd_of_quadratic_nonneg (Q : Matrix A A ℚ)
    (hsym : ∀ i j, Q i j = Q j i) (h : ∀ x : A → ℚ, 0 ≤ quadratic Q x) :
    Q.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    ext i j
    simp [Matrix.conjTranspose_apply, hsym]
  · intro x
    have hx := h x
    simpa [quadratic, dotProduct, Matrix.mulVec, Finset.mul_sum,
      mul_assoc, mul_comm, mul_left_comm] using hx

theorem matrix_psd_of_diagonal_dominance (Q : Matrix A A ℚ)
    (hsym : ∀ i j, Q i j = Q j i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |Q i j|) ≤ Q i i) :
    Q.PosSemidef :=
  matrix_psd_of_quadratic_nonneg Q hsym (quadratic_nonneg_of_diagonal_dominance Q hsym hdom)


/-- Strict row dominance gives invertibility, via the exact determinant theorem. -/
theorem det_ne_zero_of_strict_diagonal_dominance (Q : Matrix A A ℚ)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |Q i j|) < Q i i) : Q.det ≠ 0 := by
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hdpos : 0 < Q i i :=
    (Finset.sum_nonneg fun j hj => abs_nonneg (Q i j)).trans_lt (hdom i)
  calc
    (∑ j ∈ Finset.univ.erase i, ‖Q i j‖) =
        ((∑ j ∈ Finset.univ.erase i, |Q i j| : ℚ) : ℝ) := by
      simp only [Rat.cast_sum, Rat.cast_abs, ← Real.norm_eq_abs, Rat.norm_cast_real]
    _ < (Q i i : ℝ) := by exact_mod_cast hdom i
    _ = ‖Q i i‖ := by
      rw [← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_pos]
      exact_mod_cast hdpos

/-- This is exactly the `R Q_num Rᵀ` test used in the supplied JSON:
if the rational congruence is symmetric and has strict positive row diagonal
dominance, then the original `Q` is positive semidefinite.  Invertibility of
`R` is proved, not assumed. -/
theorem matrix_psd_of_strict_congruence (Q R : Matrix A A ℚ)
    (hsym : ∀ i j, (R * Q * Rᵀ) i j = (R * Q * Rᵀ) j i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |(R * Q * Rᵀ) i j|) <
      (R * Q * Rᵀ) i i) : Q.PosSemidef := by
  let H : Matrix A A ℚ := R * Q * Rᵀ
  have hH : H.PosSemidef :=
    matrix_psd_of_diagonal_dominance H hsym (fun i => le_of_lt (hdom i))
  have hdetH : H.det ≠ 0 := det_ne_zero_of_strict_diagonal_dominance H hdom
  have hdetR : R.det ≠ 0 := by
    intro hR
    apply hdetH
    simp [H, Matrix.det_mul, Matrix.det_transpose, hR]
  have hRunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hdetR
  have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hRunit
  have hright : Rᵀ * (R⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hRinv, Matrix.transpose_one]
  have heq : R⁻¹ * H * (R⁻¹)ᴴ = Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp [H]
    calc
      R⁻¹ * (R * Q * Rᵀ) * (R⁻¹)ᵀ = (R⁻¹ * R) * Q * (Rᵀ * (R⁻¹)ᵀ) := by
        noncomm_ring
      _ = Q := by simp [hRinv, hright]
  have h := hH.mul_mul_conjTranspose_same (R⁻¹)
  rw [heq] at h
  exact h

/-- Directly provide the PSD hypothesis expected by a rational `Block`. -/
theorem quadratic_nonneg_of_strict_congruence (Q R : Matrix A A ℚ)
    (hsym : ∀ i j, (R * Q * Rᵀ) i j = (R * Q * Rᵀ) j i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |(R * Q * Rᵀ) i j|) <
      (R * Q * Rᵀ) i i) : ∀ x : A → ℚ, 0 ≤ quadratic Q x :=
  quadratic_nonneg_of_matrix_psd Q (matrix_psd_of_strict_congruence Q R hsym hdom)


omit [DecidableEq A] in
/-- Divide a PSD integer numerator by the positive denominator stored in
an exact rational certificate. -/
theorem quadratic_div_nonneg (Q : Matrix A A ℚ) (d : ℚ) (hd : 0 < d)
    (hQ : ∀ x : A → ℚ, 0 ≤ quadratic Q x) :
    ∀ x : A → ℚ, 0 ≤ quadratic (fun i j => Q i j / d) x := by
  intro x
  have hdiv : quadratic (fun i j => Q i j / d) x = d⁻¹ * quadratic Q x := by
    simp only [quadratic, div_eq_mul_inv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hdiv]
  exact mul_nonneg (inv_nonneg.mpr hd.le) (hQ x)


omit [DecidableEq A] in
/-- Full PSD side of the supplied `N Q_num Nᵀ / Q_den` format.
All matrices and the denominator are rational, so the hypotheses are finite
exact arithmetic checks. -/
theorem quadratic_nonneg_of_congruence_certificate {B : Type*} [Fintype B] [DecidableEq B]
    (N : Matrix A B ℚ) (Q R : Matrix B B ℚ) (den : ℚ) (hden : 0 < den)
    (hsym : ∀ i j, (R * Q * Rᵀ) i j = (R * Q * Rᵀ) j i)
    (hdom : ∀ i, (∑ j ∈ Finset.univ.erase i, |(R * Q * Rᵀ) i j|) <
      (R * Q * Rᵀ) i i) :
    ∀ x : A → ℚ, 0 ≤ quadratic (fun i j => (N * Q * Nᵀ) i j / den) x := by
  have hQ := matrix_psd_of_strict_congruence Q R hsym hdom
  have hN := hQ.mul_mul_conjTranspose_same N
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hN
  exact quadratic_div_nonneg (N * Q * Nᵀ) den hden (quadratic_nonneg_of_matrix_psd _ hN)

end Dominance

namespace MatrixExample

def numerator : Matrix (Fin 2) (Fin 2) ℚ := fun i j => if i = j then 2 else -1

def congruence : Matrix (Fin 2) (Fin 2) ℚ := fun i j => if i = 0 then 1 else if j = 1 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A kernel-checked nontrivial `R Q Rᵀ` test, in the format of the JSON. -/
theorem numerator_psd : ∀ x : Fin 2 → ℚ, 0 ≤ quadratic numerator x := by
  apply quadratic_nonneg_of_strict_congruence numerator congruence
  · decide +kernel
  · decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- A rectangular change of basis and a positive denominator, also checked
by the kernel through the same interface as the stored SDP blocks. -/
theorem basis_psd : ∀ x : Fin 3 → ℚ,
    0 ≤ quadratic (fun i j =>
      ((!![1, 0; 0, 1; 1, -1] : Matrix (Fin 3) (Fin 2) ℚ) *
        numerator * (!![1, 0; 0, 1; 1, -1] : Matrix (Fin 3) (Fin 2) ℚ)ᵀ) i j / 3) x := by
  apply quadratic_nonneg_of_congruence_certificate _ numerator congruence 3 (by norm_num)
  · decide +kernel
  · decide +kernel

end MatrixExample


/- ## Exact rational coefficient transport to ordered fields -/

section Casts
variable {I C 𝕜 : Type*} [Fintype I] [DecidableEq I]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Cast an exact rational block to a new field.  Positive semidefiniteness
must hold for vectors in that field, not merely for rational vectors. -/
def Block.castRational (b : Block I C ℚ)
    (h : ∀ x : Fin b.dimension → 𝕜,
      0 ≤ quadratic (fun i j => (b.matrix i j : 𝕜)) x) : Block I C 𝕜 where
  roots := b.roots
  extension := b.extension
  padding := b.padding
  dimension := b.dimension
  positions := b.positions
  flags := fun i D => (b.flags i D : 𝕜)
  matrix := fun i j => (b.matrix i j : 𝕜)
  psd := h

/-- Permutation averaging commutes exactly with the embedding of rationals. -/
theorem symmetrize_rat_cast (f : Configuration I C → ℚ) (D : Configuration I C) :
    symmetrize (fun T => (f T : 𝕜)) D = ((symmetrize f D : ℚ) : 𝕜) := by
  simp only [symmetrize, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum]

/-- The transformed block has exactly the rational coefficient table, cast
to the target ordered field. -/
theorem Block.coefficient_castRational (b : Block I C ℚ)
    (h : ∀ x : Fin b.dimension → 𝕜,
      0 ≤ quadratic (fun i j => (b.matrix i j : 𝕜)) x) (D : Configuration I C) :
    (b.castRational h).coefficient D = (b.coefficient D : 𝕜) := by
  unfold Block.coefficient matrixFlagCoefficient
  simp only [Block.castRational, Rat.cast_mul, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hp : flagProduct b.positions (fun T => (b.flags i T : 𝕜))
      (fun T => (b.flags j T : 𝕜)) =
      (fun T => ((flagProduct b.positions (b.flags i) (b.flags j) T : ℚ) : 𝕜)) := by
    funext T
    simp only [flagProduct, Rat.cast_mul]
  rw [hp, symmetrize_rat_cast]

/-- The rational coefficient check transfers to arbitrary nonnegative
normalized real (or ordered-field) vertex weights, provided the block matrices
have an independently justified PSD proof over that field. -/
theorem encoded_certificate_rat_cast
    {n : ℕ} {V B : Type*} [Fintype V] [Fintype B]
    (blocks : B → Block (Fin n) C ℚ) (target : Configuration (Fin n) C → ℚ)
    (hcheck : ∀ p : Encoded n C, (Encoded.decode p).TriangleFree →
      (∑ b, (blocks b).coefficient (Encoded.decode p)) ≤ target (Encoded.decode p))
    (hPSD : ∀ b : B, ∀ x : Fin (blocks b).dimension → 𝕜,
      0 ≤ quadratic (fun i j => ((blocks b).matrix i j : 𝕜)) x)
    (wt : V → 𝕜) (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V C) (hsimple : H.Simple) (htriangle : H.TriangleFree) :
    0 ≤ density wt H (fun D => (target D : 𝕜)) := by
  classical
  apply encoded_triangle_free_certificate (fun b => (blocks b).castRational (hPSD b))
    (fun D => (target D : 𝕜)) _ wt hwt hunit H hsimple htriangle
  intro p hp
  simp only [Block.coefficient_castRational, ← Rat.cast_sum]
  exact Rat.cast_le.mpr (hcheck p hp)

/-- Any exact rational weighted-Gram factorization supplies the field-side
PSD witness needed for rational coefficient transport. -/
theorem quadratic_nonneg_of_rational_gram_cast {A B : Type*} [Fintype A] [Fintype B]
    (Q : A → A → ℚ) (N : A → B → ℚ) (d : B → ℚ)
    (hd : ∀ b, 0 ≤ d b) (hQ : ∀ i j, Q i j = ∑ b, d b * N i b * N j b) :
    ∀ x : A → 𝕜, 0 ≤ quadratic (fun i j => (Q i j : 𝕜)) x := by
  apply quadratic_nonneg_of_factorization _ (fun i b => (N i b : 𝕜)) (fun b => (d b : 𝕜))
  · intro b
    exact_mod_cast hd b
  · intro i j
    exact_mod_cast hQ i j

end Casts

namespace MantelExample

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- The adjacency indicator interpreted in an arbitrary ordered field. -/
def edgeValueField {I C : Type*} (D : Configuration I C) (i j : I) : 𝕜 :=
  if D.edge i j then 1 else 0

/-- Ordered with-replacement edge density with arbitrary field-valued weights. -/
def edgeDensityField {V : Type*} [Fintype V] (wt : V → 𝕜) (H : Configuration V Unit) : 𝕜 :=
  ∑ x, ∑ y, wt x * wt y * edgeValueField H x y

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem density_edge3_field {V : Type*} [Fintype V] (wt : V → 𝕜)
    (hunit : ∑ v, wt v = 1) (H : Configuration V Unit) :
    density wt H (fun D : Configuration (Fin 3) Unit => edgeValueField D 0 1) =
      edgeDensityField wt H := by
  classical
  let f : Configuration (Fin 1 ⊕ Fin 1) Unit → 𝕜 :=
    fun D => edgeValueField D (Sum.inl 0) (Sum.inr 0)
  calc
    density wt H (fun D : Configuration (Fin 3) Unit => edgeValueField D 0 1) =
        density wt H (fun D => f (D.pull (fun j => pairAndSpare (Sum.inl j)))) := by
      rfl
    _ = density wt H f := density_restrict wt hunit H pairAndSpare f
    _ = edgeDensityField wt H := by
      unfold density edgeDensityField
      rw [average_sum_type]
      simp_rw [average_unique]
      change (∑ x, wt x * ∑ y, wt y * edgeValueField H x y) =
        ∑ x, ∑ y, wt x * wt y * edgeValueField H x y
      simp only [Finset.mul_sum, mul_assoc]

theorem density_target_field {V : Type*} [Fintype V] (wt : V → 𝕜)
    (hunit : ∑ v, wt v = 1) (H : Configuration V Unit) :
    density wt H (fun D => (target D : 𝕜)) = 1 - 2 * edgeDensityField wt H := by
  have hcast (D : Configuration (Fin 3) Unit) :
      (target D : 𝕜) = symmetrize (fun E => 1 - 2 * edgeValueField E 0 1) D := by
    unfold target
    rw [← symmetrize_rat_cast]
    congr 1
    funext E
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat,
      edgeValue, edgeValueField]
    split_ifs <;> simp
  simp_rw [hcast]
  rw [density_symmetrize]
  unfold density
  rw [average_sub, average_const_mul, average_one]
  simp only [hunit, one_pow]
  have h := density_edge3_field wt hunit H
  unfold density at h
  rw [h]

/-- The same finite Mantel certificate works for arbitrary ordered-field
weights, in particular all real vertex weights, via exact coefficient casting. -/
theorem weighted_mantel_orderedField {V : Type*} [Fintype V] (wt : V → 𝕜)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    2 * edgeDensityField wt (Configuration.ofSimpleGraph G (fun _ => ())) ≤ 1 := by
  have hPSD (b : Fin 1) (x : Fin (blocks b).dimension → 𝕜) :
      0 ≤ quadratic (fun i j => ((blocks b).matrix i j : 𝕜)) x := by
    change Fin 1 → 𝕜 at x
    simp only [blocks, block, Rat.cast_one]
    change 0 ≤ quadratic (fun _ _ : Fin 1 => (1 : 𝕜)) x
    simpa [quadratic, Fin.sum_univ_one] using mul_self_nonneg (x 0)
  let H := Configuration.ofSimpleGraph G (fun _ => ())
  have h := encoded_certificate_rat_cast blocks target check hPSD wt hwt hunit H
    (Configuration.ofSimpleGraph_simple G _)
    (Configuration.ofSimpleGraph_triangleFree G _ hG)
  rw [density_target_field wt hunit] at h
  linarith

end MantelExample



/- ## One exact block transcribed from an existing 7-vertex certificate -/

namespace SuppliedBlock

/-- Zero-based block 3 of flag7_all_19over80.json: (t,k,type) = (5,1,0).
`N`, `Q_num`, `Q_den`, `congruence` are transcribed literally. -/
def numerator : Matrix (Fin 4) (Fin 4) ℚ :=
  !![4284112529, -1071035213, -1070846803, -1071294708;
  -1071035213, 4288198215, -1067657822, -1078056348;
  -1070846803, -1067657822, 4271058143, -1058724423;
  -1071294708, -1078056348, -1058724423, 4281123612]

def congruence : Matrix (Fin 4) (Fin 4) ℚ :=
  !![4831362, 0, 0, 0;
  1246827, 4987275, 0, 0;
  1764904, 1760405, 5300098, 0;
  3052619, 3056189, 3043770, 6109491]

def basis : Matrix (Fin 32) (Fin 4) ℚ :=
  !![0, 0, 0, 0;
  0, 0, 0, -1;
  0, 0, -1, 0;
  0, 0, -1, -1;
  0, -1, 0, 0;
  0, -1, 0, -1;
  0, -1, -1, 0;
  0, -1, -1, -1;
  -1, 0, 0, 0;
  -1, 0, 0, -1;
  -1, 0, -1, 0;
  -1, 0, -1, -1;
  -1, -1, 0, 0;
  -1, -1, 0, -1;
  -1, -1, -1, 0;
  -1, -1, -1, -1;
  1, 1, 1, 1;
  1, 1, 1, 0;
  1, 1, 0, 1;
  1, 1, 0, 0;
  1, 0, 1, 1;
  1, 0, 1, 0;
  1, 0, 0, 1;
  1, 0, 0, 0;
  0, 1, 1, 1;
  0, 1, 1, 0;
  0, 1, 0, 1;
  0, 1, 0, 0;
  0, 0, 1, 1;
  0, 0, 1, 0;
  0, 0, 0, 1;
  0, 0, 0, 0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transformedSymmetric :
    ∀ i j, (congruence * numerator * congruenceᵀ) i j =
      (congruence * numerator * congruenceᵀ) j i := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transformedStrictlyDominant :
    ∀ i, (∑ j ∈ Finset.univ.erase i, |(congruence * numerator * congruenceᵀ) i j|) <
      (congruence * numerator * congruenceᵀ) i i := by
  decide +kernel

/-- The actual 32-by-32 PSD matrix is checked via its 4-by-4 congruence,
not by diagonalizing it or trusting a numerical solver. -/
theorem suppliedMatrixPSD : ∀ x : Fin 32 → ℚ,
    0 ≤ quadratic (fun i j => (basis * numerator * basisᵀ) i j / 100000000000) x :=
  quadratic_nonneg_of_congruence_certificate basis numerator congruence 100000000000 (by norm_num)
    transformedSymmetric transformedStrictlyDominant

/-- The bit mask for the extension's adjacencies to five ordered roots. -/
def extensionMask (D : Configuration (Fin 5 ⊕ Fin 1) Unit) : ℕ :=
  ∑ i : Fin 5, if D.edge (Sum.inl i) (Sum.inr 0) then 2 ^ i.val else 0

/-- A rooted flag is zero outside the edgeless 5-root type and is the
indicator for the prescribed adjacency mask inside that type. -/
def rootedFlag (i : Fin 32) (D : Configuration (Fin 5 ⊕ Fin 1) Unit) : ℚ :=
  if (∀ r s : Fin 5, D.edge (Sum.inl r) (Sum.inl s) = false) ∧
      extensionMask D = i.val then 1 else 0

/-- Every extension has a well-formed 5-bit mask, even when it coincides
with a root or several roots coincide. -/
theorem extensionMask_lt (D : Configuration (Fin 5 ⊕ Fin 1) Unit) :
    extensionMask D < 32 := by
  have hle : extensionMask D ≤ ∑ i : Fin 5, 2 ^ i.val := by
    unfold extensionMask
    apply Finset.sum_le_sum
    intro i hi
    split_ifs <;> simp
  have hlt : (∑ i : Fin 5, 2 ^ i.val) < 32 := by decide +kernel
  omega

/-- The chosen catalog really is the complete one-hot catalog of the 32
possible masks on the zero root type. -/
theorem rootedFlag_partition (D : Configuration (Fin 5 ⊕ Fin 1) Unit)
    (hroot : ∀ r s : Fin 5, D.edge (Sum.inl r) (Sum.inl s) = false) :
    ∑ i : Fin 32, rootedFlag i D = 1 := by
  let m : Fin 32 := ⟨extensionMask D, extensionMask_lt D⟩
  have hf (i : Fin 32) : rootedFlag i D = if i = m then 1 else 0 := by
    by_cases hi : extensionMask D = i.val
    · have him : i = m := Fin.ext hi.symm
      simp [rootedFlag, hroot, hi, him]
    · have him : i ≠ m := by
        intro e
        apply hi
        exact (congrArg Fin.val e).symm
      simp [rootedFlag, hroot, hi, him]
  simp_rw [hf]
  simp

/-- The opposite orientation matches the extension-mask convention in the
original certificate when the graph table is symmetric. -/
theorem extensionMask_orientation (D : Configuration (Fin 5 ⊕ Fin 1) Unit)
    (hsimple : D.Simple) : extensionMask D =
      ∑ i : Fin 5, if D.edge (Sum.inr 0) (Sum.inl i) then 2 ^ i.val else 0 := by
  unfold extensionMask
  apply Finset.sum_congr rfl
  intro i hi
  rw [hsimple.2]

/-- The `type_mask = 0` test agrees with checking the unordered root pairs. -/
theorem root_type_zero_iff (D : Configuration (Fin 5 ⊕ Fin 1) Unit)
    (hsimple : D.Simple) :
    (∀ r s : Fin 5, D.edge (Sum.inl r) (Sum.inl s) = false) ↔
    (∀ r s : Fin 5, r < s → D.edge (Sum.inl r) (Sum.inl s) = false) := by
  constructor
  · intro h r s hrs
    exact h r s
  · intro h r s
    rcases lt_trichotomy r s with hrs | heq | hsr
    · exact h r s hrs
    · subst s
      exact hsimple.1 _
    · rw [hsimple.2]
      exact h s r hsr

/-- This single actual flag block is not a proof of the complete 17-block
certificate: no claim about its graph residual or the other blocks is made. -/
def block : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 32
  positions := canonicalPositions 5 1 0
  flags := rootedFlag
  matrix := fun i j => (basis * numerator * basisᵀ) i j / 100000000000
  psd := suppliedMatrixPSD

/-- Exact finite nonnegativity of this actual block, including repeated roots
and repeated extensions. -/
theorem block_nonnegative {V : Type*} [Fintype V] (wt : V → ℚ)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1)
    (H : Configuration V Unit) : 0 ≤ density wt H block.coefficient :=
  block.density_nonneg wt hwt hunit H

end SuppliedBlock

end FiniteFlagAlgebra
