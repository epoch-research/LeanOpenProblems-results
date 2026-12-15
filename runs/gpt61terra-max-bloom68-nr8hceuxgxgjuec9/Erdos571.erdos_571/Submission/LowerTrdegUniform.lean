import Submission.LowerTrdegSystem

/-!
# A non-effective uniform bound on generic rooted fibres

The fixed-color bounds obtained by ultrapower compactness are summed over all
finitely many role colorings. The bound is uniform in the root tuple, but is
not the explicit Bézout bound `D^(a*b)` and is not a specialization
certificate.
-/

open Set Finset MvPolynomial
open scoped BigOperators

namespace E571LowerTrdeg

open Classical in
/-- There is a single finite bound on every injective rooted-copy fibre for
fixed independent coefficients and sufficiently large degree. The field,
coefficient tuple and pattern are fixed; the root tuple is arbitrary. -/
theorem generic_host_rooted_copies_uniform
    {F K W : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K)
    (hc : AlgebraicIndependent F c)
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1) :
    ∃ B : ℕ, ∀ root : W → Tagged b K, (rootedCopySet G U b d c root).ncard ≤ B := by
  choose N hN using fun color : W → Bool =>
    generic_host_fixed_color_uniform G U hbalanced b d hb c hc color hdegree
  refine ⟨∑ color : W → Bool, N color, ?_⟩
  intro root
  let S := rootedCopySet G U b d c root
  have hS : S.Finite := generic_host_rooted_copies_finite G U hbalanced b d hb c hc root hdegree
  let : Fintype S := hS.fintype
  let coloring : S → (W → Bool) := fun f => copyColor f.val
  have hcell (color : W → Bool) : Fintype.card {f : S // coloring f = color} ≤ N color := by
    by_contra hn
    have hlarge : Fintype.card (Fin (N color)) ≤ Fintype.card {f : S // coloring f = color} := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hlarge
    let f : Fin (N color) → (W ↪ Tagged b K) := fun i => (g i).val.val
    have hinj : Function.Injective f := by
      intro i j heq
      apply g.injective
      apply Subtype.ext
      apply Subtype.ext
      exact heq
    have hf : ∀ i, f i ∈ rootedCopySet G U b d c root ∧ copyColor (f i) = color := by
      intro i
      exact ⟨(g i).val.property, (g i).property⟩
    exact hN color root f hinj hf
  have hcard : Fintype.card S ≤ ∑ color : W → Bool, N color := by
    calc
      _ = ∑ color : W → Bool, Fintype.card {f : S // coloring f = color} := by
        have h := Fintype.card_congr (Equiv.sigmaFiberEquiv coloring)
        rw [Fintype.card_sigma] at h
        exact h.symm
      _ ≤ _ := Finset.sum_le_sum (fun color _ => hcell color)
  change S.ncard ≤ _
  rw [← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
  exact hcard

open Classical in
/-- The non-effective uniform bound at the degree specified in Section 3. -/
theorem generic_host_rooted_copies_uniform_fixed_degree
    {F K W : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b)
    (c : (↥U × Monomial (Fin b ⊕ Fin b)
      ((b * (rootIndices U).card + 1) * b - 1)) → K)
    (hc : AlgebraicIndependent F c) :
    ∃ B : ℕ, ∀ root : W → Tagged b K,
      (rootedCopySet G U b ((b * (rootIndices U).card + 1) * b - 1) c root).ncard ≤ B := by
  apply generic_host_rooted_copies_uniform G U hbalanced b _ hb c hc
  omega

open Classical in
/-- Witness form of the uniform bound: one fixed number of pairwise distinct
rooted copies is impossible for every root tuple. -/
theorem generic_host_no_large_rooted_family
    {F K W : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b d : ℕ) (hb : G.edgeFinset.card = b)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K)
    (hc : AlgebraicIndependent F c)
    (hdegree : (b * (rootIndices U).card + 1) * b ≤ d + 1) :
    ∃ P : ℕ, ∀ (root : W → Tagged b K) (f : Fin P → (W ↪ Tagged b K)),
      Function.Injective f → (∀ i, f i ∈ rootedCopySet G U b d c root) → False := by
  obtain ⟨B, hB⟩ := generic_host_rooted_copies_uniform G U hbalanced b d hb c hc hdegree
  refine ⟨B + 1, ?_⟩
  intro root f hinj hf
  let S := rootedCopySet G U b d c root
  have hS : S.Finite := generic_host_rooted_copies_finite G U hbalanced b d hb c hc root hdegree
  let : Fintype S := hS.fintype
  let embedding : Fin (B + 1) ↪ S :=
    ⟨fun i => ⟨f i, hf i⟩, fun i j hij => hinj (congrArg Subtype.val hij)⟩
  have hcard := Fintype.card_le_of_embedding embedding
  have hcard' : B + 1 ≤ S.ncard := by
    rw [← Nat.card_coe_set_eq S, Nat.card_eq_fintype_card]
    simpa using hcard
  have hbound : S.ncard ≤ B := hB root
  omega

open Classical in
/-- In the canonical algebraic closure of the generic rational-function
field, one fixed bound works simultaneously for all root tuples. -/
theorem canonical_generic_host_rooted_copies_uniform
    (F W : Type*) [Field F] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b) :
    ∃ B : ℕ, ∀ root : W → Tagged b (GenericClosure F (↥U × Monomial (Fin b ⊕ Fin b)
      ((b * (rootIndices U).card + 1) * b - 1))),
      (rootedCopySet G U b ((b * (rootIndices U).card + 1) * b - 1)
        (closureVariables F _) root).ncard ≤ B := by
  exact generic_host_rooted_copies_uniform_fixed_degree G U hbalanced b hb
    (closureVariables F _) (closureVariables_independent F _)

open Classical in
/-- A fixed witness-system size is already excluded over the canonical
algebraic closure of the generic rational-function field. -/
theorem canonical_generic_host_no_large_rooted_family
    (F W : Type*) [Field F] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (U : Finset W) (hbalanced : E571Greedy.BalancedDensity G U)
    (b : ℕ) (hb : G.edgeFinset.card = b) :
    ∃ P : ℕ, ∀
      (root : W → Tagged b (GenericClosure F (↥U × Monomial (Fin b ⊕ Fin b)
        ((b * (rootIndices U).card + 1) * b - 1))))
      (f : Fin P → (W ↪ Tagged b (GenericClosure F (↥U × Monomial (Fin b ⊕ Fin b)
        ((b * (rootIndices U).card + 1) * b - 1))))),
      Function.Injective f →
      (∀ i, f i ∈ rootedCopySet G U b ((b * (rootIndices U).card + 1) * b - 1)
        (closureVariables F _) root) → False := by
  apply generic_host_no_large_rooted_family G U hbalanced b _ hb
    (closureVariables F _) (closureVariables_independent F _)
  omega

#print axioms generic_host_rooted_copies_uniform
#print axioms generic_host_rooted_copies_uniform_fixed_degree
#print axioms generic_host_no_large_rooted_family
#print axioms canonical_generic_host_rooted_copies_uniform
#print axioms canonical_generic_host_no_large_rooted_family

end E571LowerTrdeg
