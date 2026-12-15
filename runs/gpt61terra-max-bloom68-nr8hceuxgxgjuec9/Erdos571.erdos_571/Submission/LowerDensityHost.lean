import Submission.LowerDensity

/-!
# Density of the actual tagged generic host

Every vanishing point in the `2b`-dimensional coordinate space corresponds to
exactly one *unordered* edge of `genericHost`: the tags supply its unique
left-to-right orientation.  Thus the finite second-moment theorem is a literal
edge count for the graph defined in `LowerTrdegHost.lean`.
-/

open Finset MvPolynomial
open scoped BigOperators Classical
open E571LowerTrdeg

namespace E571LowerDensity

variable {J K : Type*} [Field K] [Fintype K] [Fintype J]

/-- A vanishing combined coordinate vector and an edge of the tagged host are
canonically equivalent. In particular a pair is counted once, not twice. -/
noncomputable def vanishingPointEquivHostEdge (b d : ℕ)
    (c : (J × Monomial (Fin b ⊕ Fin b) d) → K) :
    {x : (Fin b ⊕ Fin b) → K // vanishesAt d c x} ≃ (genericHost b d c).edgeSet := by
  classical
  let toEdge : {x : (Fin b ⊕ Fin b) → K // vanishesAt d c x} →
      (genericHost b d c).edgeSet := fun x =>
    ⟨s(Sum.inl (x.val ∘ Sum.inl), Sum.inr (x.val ∘ Sum.inr)), by
      apply (genericHost b d c).mem_edgeSet.mpr
      change ∀ j, MvPolynomial.eval (Sum.elim (x.val ∘ Sum.inl) (x.val ∘ Sum.inr))
        (genericPolynomial d c j) = 0
      have hx : Sum.elim (x.val ∘ Sum.inl) (x.val ∘ Sum.inr) = x.val := by
        funext t
        cases t <;> rfl
      rw [hx]
      exact x.property⟩
  refine Equiv.ofBijective toEdge ⟨?_, ?_⟩
  · intro x y he
    have he' : s(Sum.inl (x.val ∘ Sum.inl), Sum.inr (x.val ∘ Sum.inr)) =
        s(Sum.inl (y.val ∘ Sum.inl), Sum.inr (y.val ∘ Sum.inr)) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · have hl' := Sum.inl.inj hl
      have hr' := Sum.inr.inj hr
      apply Subtype.ext
      funext t
      cases t with
      | inl t => exact congrFun hl' t
      | inr t => exact congrFun hr' t
    · cases hl
  · intro e
    obtain ⟨lr, he⟩ := genericHost_edge_cross b d c e.val e.property
    have hc : vanishesAt d c (Sum.elim lr.1 lr.2) := by
      have hmem : s(Sum.inl lr.1, Sum.inr lr.2) ∈ (genericHost b d c).edgeSet := by
        rw [← he]
        exact e.property
      exact (genericHost b d c).mem_edgeSet.mp hmem
    refine ⟨⟨Sum.elim lr.1 lr.2, hc⟩, ?_⟩
    apply Subtype.ext
    change s(Sum.inl (Sum.elim lr.1 lr.2 ∘ Sum.inl),
      Sum.inr (Sum.elim lr.1 lr.2 ∘ Sum.inr)) = e.val
    simpa only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] using he.symm

/-- The point count from the interpolation/variance argument is exactly the
edge-finset cardinality of the actual simple graph. -/
theorem vanishingPoint_card_eq_host_edges (b d : ℕ)
    (c : (J × Monomial (Fin b ⊕ Fin b) d) → K) :
    edgeCount (vanishesAt d) c = #((genericHost b d c).edgeFinset) := by
  classical
  have hc := Fintype.card_congr (vanishingPointEquivHostEdge b d c)
  rw [Fintype.card_subtype, ← SimpleGraph.edgeFinset_card] at hc
  exact hc

/-- The two sides are separately tagged and each has cardinality `q^b`. -/
theorem genericHost_vertex_card (b : ℕ) :
    Fintype.card (Tagged b K) = 2 * (Fintype.card K)^b := by
  simp [Tagged, Fintype.card_sum, Fintype.card_fun, two_mul]

/-- The actual host is bipartite by its left/right tags. -/
theorem genericHost_bipartite (b d : ℕ)
    (c : (J × Monomial (Fin b ⊕ Fin b) d) → K) :
    (genericHost b d c).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => match v with | Sum.inl _ => (0 : Fin 2) | Sum.inr _ => 1) ?_⟩
  intro u v huv heq
  cases u <;> cases v <;> simp_all [genericHost, genericAdj]

/-- For every finite field with nonzero reduction of the *fixed integral*
obstruction, a single coefficient assignment both avoids the obstruction and
has at least `q^(2b-a)/2` host edges. Here `a = |J|`; the interpolation degree
must be at least one.  The stronger condition `a < 2b` suffices. -/
theorem exists_dense_genericHost_avoiding_obstruction
    (b d : ℕ) (hd : 1 ≤ d) (hsize : Fintype.card J < 2 * b)
    (Δ : MvPolynomial (J × Monomial (Fin b ⊕ Fin b) d) ℤ)
    (hred : MvPolynomial.map (algebraMap ℤ K) Δ ≠ 0)
    (hlarge : Δ.totalDegree + 4 < Fintype.card K) :
    ∃ c : (J × Monomial (Fin b ⊕ Fin b) d) → K,
      MvPolynomial.aeval c Δ ≠ 0 ∧
      (genericHost b d c).IsBipartite ∧
      Fintype.card (Tagged b K) = 2 * (Fintype.card K)^b ∧
      (Fintype.card K) ^ (2 * b - Fintype.card J) ≤
        2 * #((genericHost b d c).edgeFinset) := by
  have hsize' : Fintype.card J < Fintype.card (Fin b ⊕ Fin b) := by
    simpa only [Fintype.card_sum, Fintype.card_fin, ← two_mul] using hsize
  obtain ⟨c, hgood, hedges⟩ :=
    exists_integer_nonvanishing_many_vanishing_points d hd Δ hred hsize' hlarge
  refine ⟨c, hgood, genericHost_bipartite b d c, genericHost_vertex_card b, ?_⟩
  have hcount := vanishingPoint_card_eq_host_edges b d c
  rw [← hcount]
  simp only [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hedges
  convert hedges using 1
  congr 1
  unfold edgeCount
  congr 1
  ext x
  simp

/-- A single nonzero integral obstruction has only finitely many bad
characteristics; every sufficiently large finite field outside them admits
the dense nonvanishing specialization above. -/
theorem dense_host_outside_finitely_many_characteristics
    (b d : ℕ) (hd : 1 ≤ d) (hsize : Fintype.card J < 2 * b)
    (Δ : MvPolynomial (J × Monomial (Fin b ⊕ Fin b) d) ℤ) (hΔ : Δ ≠ 0) :
    ∃ bad : Finset ℕ, 0 ∉ bad ∧
      ∀ (F : Type*) [Field F] [Fintype F], ringChar F ∉ bad →
        Δ.totalDegree + 4 < Fintype.card F →
        ∃ c : (J × Monomial (Fin b ⊕ Fin b) d) → F,
          MvPolynomial.aeval c Δ ≠ 0 ∧
          (genericHost b d c).IsBipartite ∧
          Fintype.card (Tagged b F) = 2 * (Fintype.card F)^b ∧
          (Fintype.card F) ^ (2 * b - Fintype.card J) ≤
            2 * #((genericHost b d c).edgeFinset) := by
  obtain ⟨bad, hzero, hgood⟩ :=
    E571LowerCertificate.integer_polynomial_good_outside_finite_set Δ hΔ
  refine ⟨bad, hzero, ?_⟩
  intro F _ _ hchar hq
  exact exists_dense_genericHost_avoiding_obstruction b d hd hsize Δ (hgood F hchar) hq

#print axioms vanishingPointEquivHostEdge
#print axioms vanishingPoint_card_eq_host_edges
#print axioms genericHost_vertex_card
#print axioms genericHost_bipartite
#print axioms exists_dense_genericHost_avoiding_obstruction
#print axioms dense_host_outside_finitely_many_characteristics

end E571LowerDensity
