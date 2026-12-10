import Submission.AlgebraicLower.ConstructibleDimension

/-!
# Generic codimension from an abstract incidence budget (G3)

For a fixed family `D` over the integer parameter ring, `FiberPowerRankLE`
is the **G2 contract**: every point of its `s`-fold fiber incidence has total
generated-field rank at most `N`, in every algebraically closed extension of
`k`. The parameters are included in the tuple whose rank is bounded.
Use `FiberPowerRankLE.{u,v,w}` for base field `k : Type u`, extension/finite
fields in `Type v`, and fiber coordinates `σ : Type w`. The header of
`ConstructibleDimension.lean` documents the equivalent rational-function and
ordinary-transcendence-degree contracts.

Starting over any point of `infiniteFiberData D`, the proof constructs one
new generic fiber point at a time. Each step enlarges an independent tuple
of rational functions by one. After `s` steps the G2 budget gives `m+s ≤ N`.
Consequently the bad-parameter locus has budget `N-s`, and G4 gives its
uniform `O(q^(N-s))` point upper bound. If `s > N`, that locus is empty.

Only the incidence budget is a hypothesis: no independent-growth,
codimension, dimension-theoretic, or counting assertion is assumed. The
application-specific proof of G2 is not part of this module.
-/

noncomputable section

namespace Erdos571Lower

open PrimeSpectrum

universe u v w

/-- Parameters together with a finite list of points in their common fiber. -/
def FiberPowerPoint {n r : ℕ} {σ : Type w} {L : Type v}
    (x : Fin n → L) (xs : Fin r → σ → L) : (Fin n ⊕ (Fin r × σ)) → L :=
  Sum.elim x (fun ji ↦ xs ji.1 ji.2)

/-- Abstract G2: the rank bound for the `s`-fold fiber incidence, including
all parameter coordinates. All data is over the original integer ring. -/
def FiberPowerRankLE (k : Type u) [Field k] {n : ℕ} {σ : Type w}
    (D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ)))
    (s N : ℕ) : Prop :=
  ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
    ∀ (x : Fin n → L) (xs : Fin s → σ → L),
      (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
      PointRankLE k (FiberPowerPoint x xs) N

/-- Reindex the one-step independent-growth conclusion as a tuple. -/
theorem algebraicIndependent_fin_cons_of_sum {k : Type u} {L : Type v}
    [Field k] [Field L] [Algebra k L] {m : ℕ} {a : Fin m → L} {t : L}
    (h : AlgebraicIndependent k (Sum.elim (fun _ : Unit ↦ t) a)) :
    AlgebraicIndependent k (Fin.cons t a) := by
  let f : Fin (m + 1) → Unit ⊕ Fin m := Fin.cases (Sum.inl ()) Sum.inr
  have hf : Function.Injective f := by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp [f]
  convert h.comp f hf using 1
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

section Growth

variable {k : Type u} [Field k] {n : ℕ} {σ : Type w} [Fintype σ]
variable {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))} {N : ℕ}

/-- Iterated generic growth, with `r` already-chosen fiber points and `t`
remaining points. This strengthened induction avoids a hidden generic-point
existence assumption or a transcendence-degree additivity axiom. -/
theorem infiniteFiberData_rank_growth (t : ℕ) :
    ∀ (r : ℕ), FiberPowerRankLE.{u,v,w} k D (r + t) N →
    ∀ (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K]
      (x : Fin n → K),
      x ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom K) →
    ∀ (xs : Fin r → σ → K),
      (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom K) x)) →
    ∀ (m : ℕ) (a : Fin m → K),
      (∀ i, a i ∈ IntermediateField.adjoin k (Set.range (FiberPowerPoint x xs))) →
      AlgebraicIndependent k a → m + t ≤ N := by
  induction t with
  | zero =>
      intro r hG2 K _ _ _ x _ xs hxs m a ha hi
      exact hG2 K x xs hxs m a ha hi
  | succ t ih =>
      intro r hG2 K _ _ _ x hx xs hxs m a ha hi
      let L := GenericField K
      let y : Fin n → L := fun i ↦ algebraMap K L (x i)
      obtain ⟨z, hz, i, hzi⟩ := infiniteFiberData_has_independent_point D
        (MvPolynomial.eval₂Hom (Int.castRingHom K) x) hx a hi
      let zs : Fin (r + 1) → σ → L :=
        Fin.cons z (fun j i ↦ algebraMap K L (xs j i))
      let b : Fin (m + 1) → L := Fin.cons (z i) (algebraMap K L ∘ a)
      have hb : AlgebraicIndependent k b := algebraicIndependent_fin_cons_of_sum hzi
      have he : (algebraMap K L).comp (MvPolynomial.eval₂Hom (Int.castRingHom K) x) =
          MvPolynomial.eval₂Hom (Int.castRingHom L) y := by
        ext i <;> simp [y]
      have hy : y ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom L) := by
        have hh := (geometricPoints_fieldHom (infiniteFiberData D) (Int.castRingHom K)
          (algebraMap K L) x).mpr hx
        convert hh using 1
        congr 1
        exact Subsingleton.elim _ _
      have hzs : ∀ j, zs j ∈ GeometricPoints D
          (MvPolynomial.eval₂Hom (Int.castRingHom L) y) := by
        intro j
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · change z ∈ _
          rwa [he] at hz
        · change (fun i ↦ algebraMap K L (xs j i)) ∈ _
          rw [← he]
          exact (geometricPoints_fieldHom D _ (algebraMap K L) (xs j)).mpr (hxs j)
      let E := IntermediateField.adjoin k (Set.range (FiberPowerPoint y zs))
      have hsub : IntermediateField.adjoin k (Set.range (FiberPowerPoint x xs)) ≤
          E.comap (IsScalarTower.toAlgHom k K L) := by
        apply IntermediateField.adjoin_le_iff.mpr
        rintro _ ⟨j, rfl⟩
        cases j with
        | inl j =>
            exact IntermediateField.subset_adjoin k _ ⟨Sum.inl j, rfl⟩
        | inr ji =>
            exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (ji.1.succ, ji.2), by
              simp [FiberPowerPoint, zs]⟩
      have hbm : ∀ j, b j ∈ E := by
        intro j
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · exact IntermediateField.subset_adjoin k _ ⟨Sum.inr (0, i), by
            simp [FiberPowerPoint, zs, b]⟩
        · exact hsub (ha j)
      have hG2' : FiberPowerRankLE.{u,v,w} k D ((r + 1) + t) N := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 t] using hG2
      have hm := ih (r + 1) hG2' L y hy zs hzs (m + 1) b hbm hb
      omega

/-- The comparison at a bad parameter point: each independent tuple of
rational functions of the parameters leaves room for `s` further independent
fiber contributions in the incidence budget. -/
theorem infiniteFiberData_independent_card_le {s : ℕ}
    (hG2 : FiberPowerRankLE.{u,v,w} k D s N)
    {K : Type v} [Field K] [Algebra k K] [IsAlgClosed K] (x : Fin n → K)
    (hx : x ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom K))
    {m : ℕ} (a : Fin m → K)
    (ha : ∀ i, a i ∈ IntermediateField.adjoin k (Set.range x))
    (hi : AlgebraicIndependent k a) : m + s ≤ N := by
  let xs : Fin 0 → σ → K := fun j ↦ Fin.elim0 j
  apply infiniteFiberData_rank_growth s 0 (by simpa only [Nat.zero_add] using hG2)
    K x hx xs (fun j ↦ Fin.elim0 j) m a _ hi
  intro i
  apply IntermediateField.adjoin.mono k (Set.range x) (Set.range (FiberPowerPoint x xs)) _ (ha i)
  rintro _ ⟨j, rfl⟩
  exact ⟨Sum.inl j, rfl⟩

/-- **G3: the bad-fiber locus loses `s` units of the incidence rank budget.**
All independence growth is proved, not included as a hypothesis. -/
theorem infiniteFiberData_rankLE {s : ℕ}
    (hG2 : FiberPowerRankLE.{u,v,w} k D s N) :
    ConstructibleRankLE.{u,v} k (infiniteFiberData D) (N - s) := by
  intro K _ _ _ x hx m a ha hi
  have hm := infiniteFiberData_independent_card_le hG2 x hx a ha hi
  omega

/-- Conventional transcendence-degree form of the codimension conclusion. -/
theorem infiniteFiberData_trdeg_le {s : ℕ}
    (hG2 : FiberPowerRankLE.{u,v,w} k D s N)
    {K : Type v} [Field K] [Algebra k K] [IsAlgClosed K] (x : Fin n → K)
    (hx : x ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom K)) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) ≤ ((N - s : ℕ) : Cardinal) :=
  (infiniteFiberData_rankLE hG2 K x hx).trdeg_le

/-- If the number of independent fiber contributions exceeds the whole
incidence budget, the bad locus is empty, even over nonclosed fields. -/
theorem infiniteFiberData_eq_empty_of_rank_lt {s : ℕ}
    (hG2 : FiberPowerRankLE.{u,v,w} k D s N) (hNs : N < s)
    (K : Type v) [Field K] [Algebra k K] :
    GeometricPoints (infiniteFiberData D) (Int.castRingHom K) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let L := AlgebraicClosure K
  let y : Fin n → L := fun i ↦ algebraMap K L (x i)
  have hy : y ∈ GeometricPoints (infiniteFiberData D) (Int.castRingHom L) := by
    have hh := (geometricPoints_fieldHom (infiniteFiberData D) (Int.castRingHom K)
      (algebraMap K L) x).mpr hx
    convert hh using 1
    congr 1
  have hm := infiniteFiberData_independent_card_le hG2 y hy
    (fun j : Fin 0 ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) algebraicIndependent_empty_type
  omega

/-- G3 followed by G4: the uniform bad-parameter count. The constant depends
only on the original fixed family (via its fixed infinitude data), not on any
field, characteristic, or incidence budget. -/
theorem infiniteFiberData_count_le {s : ℕ}
    (hG2 : FiberPowerRankLE.{u,v,w} k D s N)
    (K : Type v) [Field K] [Fintype K] [Algebra k K] :
    (GeometricPoints (infiniteFiberData D) (Int.castRingHom K)).ncard ≤
      constructiblePointBound (infiniteFiberData D) * Nat.card K ^ (N - s) :=
  constructible_count_le _ k K _ (infiniteFiberData_rankLE hG2)

end Growth

/-- A conventional pointwise trdeg estimate is sufficient for the G2 contract. -/
theorem FiberPowerRankLE.of_trdeg {k : Type u} [Field k] {n s N : ℕ} {σ : Type w}
    {D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ))}
    (h : ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ (x : Fin n → L) (xs : Fin s → σ → L),
        (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
        Algebra.trdeg k (IntermediateField.adjoin k (Set.range (FiberPowerPoint x xs))) ≤
          (N : Cardinal)) : FiberPowerRankLE.{u,v,w} k D s N := by
  intro L _ _ _ x xs hxs
  exact PointRankLE.of_trdeg (h L x xs hxs)

/-- Bad-parameter counting directly from an abstract G2 transcendence-degree
estimate, with no rank predicates in the input contract. -/
theorem infiniteFiberData_count_le_of_trdeg {k : Type u} [Field k]
    {n s N : ℕ} {σ : Type w} [Fintype σ]
    (D : ConstructibleSetData (MvPolynomial σ (MvPolynomial (Fin n) ℤ)))
    (h : ∀ (L : Type v) [Field L] [Algebra k L] [IsAlgClosed L],
      ∀ (x : Fin n → L) (xs : Fin s → σ → L),
        (∀ j, xs j ∈ GeometricPoints D (MvPolynomial.eval₂Hom (Int.castRingHom L) x)) →
        Algebra.trdeg k (IntermediateField.adjoin k (Set.range (FiberPowerPoint x xs))) ≤
          (N : Cardinal))
    (K : Type v) [Field K] [Fintype K] [Algebra k K] :
    (GeometricPoints (infiniteFiberData D) (Int.castRingHom K)).ncard ≤
      constructiblePointBound (infiniteFiberData D) * Nat.card K ^ (N - s) :=
  infiniteFiberData_count_le (FiberPowerRankLE.of_trdeg h) K

end Erdos571Lower
