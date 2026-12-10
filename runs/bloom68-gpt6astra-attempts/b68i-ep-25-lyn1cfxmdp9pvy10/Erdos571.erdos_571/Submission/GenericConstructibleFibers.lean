import Submission.GenericField

/-!
# From generic finite fibers to a uniform principal open

For a constructible family with coefficient, root, and fiber coordinates, if
every fiber over algebraically independent coefficients is finite, then one
nonzero polynomial in the coefficient coordinates ensures that all root
fibers are finite and uniformly bounded. The bad locus is constructed using
`C + 1` distinct fiber points, after obtaining the uniform finite-fiber bound.
-/

namespace Erdos571Proof

open MvPolynomial

/-- A set is finite of cardinality at most `C` precisely when it does not
contain an injectively indexed `(C + 1)`-tuple. This statement does not silently
assign cardinality zero to an infinite set. -/
theorem finite_ncard_le_iff_no_injective_tuple {α : Type*} (T : Set α) (C : ℕ) :
    T.Finite ∧ T.ncard ≤ C ↔
      ¬ ∃ x : Fin (C + 1) → α, Function.Injective x ∧ ∀ i, x i ∈ T := by
  classical
  constructor
  · rintro ⟨hfin, hcard⟩ ⟨x, hx, hmem⟩
    let : Finite T := hfin.to_subtype
    have hle := Nat.card_le_card_of_injective
      (fun i => (⟨x i, hmem i⟩ : T)) (fun i j h => hx (congrArg Subtype.val h))
    have : C + 1 ≤ T.ncard := by
      simpa only [Nat.card_fin, Nat.card_coe_set_eq] using hle
    omega
  · intro hn
    have hfin : T.Finite := by
      by_contra h
      let f := Set.Infinite.natEmbedding T h
      apply hn
      refine ⟨fun i => (f i.val).val, ?_, fun i => (f i.val).property⟩
      intro i j hij
      exact Fin.ext (f.injective (Subtype.ext hij))
    refine ⟨hfin, ?_⟩
    by_contra hcard
    let : Fintype T := hfin.fintype
    have hle : Fintype.card (Fin (C + 1)) ≤ Fintype.card T := by
      simpa only [← Nat.card_eq_fintype_card, Nat.card_fin,
        Nat.card_coe_set_eq, Nat.succ_eq_add_one] using Nat.succ_le_of_lt (Nat.lt_of_not_ge hcard)
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
    exact hn ⟨fun i => (f i).val, Subtype.val_injective.comp f.injective,
      fun i => (f i).property⟩

section ConstructibleMultiplicity

variable {K σ ρ τ ι χ : Type*} [Field K]

/-- Injectivity of a tuple of coordinate tuples is a constructible condition,
for arbitrary finite coordinate shapes, including the empty shape. -/
theorem isPointConstructible_injective_coordinateTuples [Finite ι] [Finite τ]
    (v : ι → τ → χ) :
    IsPointConstructible {z : χ → K |
      Function.Injective (fun i j => z (v i j))} := by
  let P := {p : ι × ι // p.1 ≠ p.2}
  have h : IsPointConstructible
      (⋂ p : P, (⋂ j : τ,
        {z : χ → K | eval z (X (v p.val.1 j)) = eval z (X (v p.val.2 j))})ᶜ) :=
    IsPointConstructible.iInter fun _ =>
      (IsPointConstructible.iInter fun _ => IsPointConstructible.eq _ _).compl
  convert h using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, eval_X]
  constructor
  · intro hz p hp
    exact p.property (hz (funext hp))
  · intro hz i j hij
    by_contra hne
    exact hz ⟨(i, j), hne⟩ (congrFun hij)

/-- Bad coefficient parameters: some root fiber contains `C + 1` distinct
points. No finiteness assumption on that fiber is made in this definition. -/
def fiberBadParameters (S : Set (((σ ⊕ ρ) ⊕ τ) → K)) (C : ℕ) : Set (σ → K) :=
  {c | ∃ w : ρ → K, ∃ x : Fin (C + 1) → τ → K,
    Function.Injective x ∧ ∀ i, x i ∈ pointFiber S (Sum.elim c w)}

omit [Field K] in
/-- Excluding the bad coefficient locus gives both finiteness and the bound. -/
theorem not_mem_fiberBadParameters_iff
    (S : Set (((σ ⊕ ρ) ⊕ τ) → K)) (C : ℕ) (c : σ → K) :
    c ∉ fiberBadParameters S C ↔
      ∀ w : ρ → K, (pointFiber S (Sum.elim c w)).Finite ∧
        (pointFiber S (Sum.elim c w)).ncard ≤ C := by
  constructor
  · intro hc w
    apply (finite_ncard_le_iff_no_injective_tuple _ C).mpr
    intro hx
    exact hc ⟨w, hx⟩
  · rintro hc ⟨w, hx⟩
    exact (finite_ncard_le_iff_no_injective_tuple _ C).mp (hc w) hx

namespace IsPointConstructible

variable [IsAlgClosed K] [Finite σ] [Finite ρ] [Finite τ]

/-- The existence of roots and `C + 1` distinct fiber points is constructible
in the coefficient coordinates, by one finite-coordinate projection. -/
theorem fiberBadParameters {S : Set (((σ ⊕ ρ) ⊕ τ) → K)}
    (hS : IsPointConstructible S) (C : ℕ) :
    IsPointConstructible (Erdos571Proof.fiberBadParameters S C) := by
  let χ := (σ ⊕ ρ) ⊕ (Fin (C + 1) × τ)
  let q (i : Fin (C + 1)) : (σ ⊕ ρ) ⊕ τ → χ :=
    Sum.elim Sum.inl (fun j => Sum.inr (i, j))
  let T : Set (χ → K) :=
    {z | Function.Injective (fun i j => z (.inr (i, j))) ∧
      ∀ i, (fun j => z (q i j)) ∈ S}
  have hinj := isPointConstructible_injective_coordinateTuples (K := K)
    (fun (i : Fin (C + 1)) (j : τ) => (Sum.inr (i, j) : χ))
  have hrep : IsPointConstructible {z : χ → K | ∀ i, (fun j => z (q i j)) ∈ S} := by
    have h := IsPointConstructible.iInter fun i : Fin (C + 1) =>
      hS.polynomial_preimage (fun j => X (q i j))
    convert h using 1
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, eval_X]
  have hT : IsPointConstructible T := hinj.inter hrep
  have hproj := hT.polynomial_image (fun i : σ => X (.inl (.inl i)))
  convert hproj using 1
  ext c
  simp only [Erdos571Proof.fiberBadParameters, Set.mem_ofPred_eq, Set.mem_image, eval_X]
  constructor
  · rintro ⟨w, x, hx, hmem⟩
    refine ⟨Sum.elim (Sum.elim c w) (fun ij => x ij.1 ij.2), ?_, rfl⟩
    refine ⟨hx, fun i => ?_⟩
    have hi := hmem i
    change Sum.elim (Sum.elim c w) (x i) ∈ S at hi
    convert hi using 1
    funext j
    cases j <;> rfl
  · rintro ⟨z, ⟨hx, hmem⟩, hz⟩
    refine ⟨fun j => z (.inl (.inr j)), fun i j => z (.inr (i, j)), hx, ?_⟩
    intro i
    change Sum.elim (Sum.elim c (fun j => z (.inl (.inr j))))
      (fun j => z (.inr (i, j))) ∈ S
    convert hmem i using 1
    funext j
    rcases j with (j | j) | j
    · exact (congrFun hz j).symm
    · rfl
    · rfl

end IsPointConstructible
end ConstructibleMultiplicity

namespace IsPointConstructible

variable {k K σ ρ τ : Type*} [Field k] [Field K] [Algebra k K]
  [IsAlgClosed K] [Finite σ] [Finite ρ] [Finite τ]

/-- **Generic constructible-family principle.** If every root fiber over
algebraically independent coefficients is finite, a single nonzero coefficient
polynomial ensures a uniform finite bound for every root fiber. Its coefficients
may lie in the ambient field `K`; descent to `k` is neither asserted nor needed. -/
theorem exists_uniform_fiber_bound_polynomial
    {S : Set (((σ ⊕ ρ) ⊕ τ) → K)} (hS : IsPointConstructible S)
    (hK : Cardinal.aleph0 ≤ Algebra.trdeg k K)
    (hfinite : ∀ c : σ → K, AlgebraicIndependent k c →
      ∀ w : ρ → K, (pointFiber S (Sum.elim c w)).Finite) :
    ∃ C : ℕ, ∃ P : MvPolynomial σ K, 1 ≤ C ∧ P ≠ 0 ∧
      ∀ c : σ → K, eval c P ≠ 0 → ∀ w : ρ → K,
        (pointFiber S (Sum.elim c w)).Finite ∧
          (pointFiber S (Sum.elim c w)).ncard ≤ C := by
  obtain ⟨B, hB⟩ := hS.uniform_finite_fiber_bound
  let C := max 1 B
  have hgeneric (c : σ → K) (hc : AlgebraicIndependent k c) :
      c ∉ Erdos571Proof.fiberBadParameters S C := by
    rw [not_mem_fiberBadParameters_iff]
    intro w
    exact ⟨hfinite c hc w, (hB _ (hfinite c hc w)).trans (le_max_right 1 B)⟩
  have hbad := hS.fiberBadParameters C
  obtain ⟨P, hP, havoid⟩ :=
    hbad.exists_nonzero_polynomial_nonvanishing_not_mem hK hgeneric
  exact ⟨C, P, le_max_left 1 B, hP, fun c hc =>
    (not_mem_fiberBadParameters_iff S C c).mp (havoid c hc)⟩

end IsPointConstructible
end Erdos571Proof
