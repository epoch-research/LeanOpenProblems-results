import Mathlib

/-! Core algebraic implications for the generic polynomial graph lower bound.
These lemmas do not assert a graph-theoretic Turán bound. -/

namespace E571Lower
open MvPolynomial

/-- More than `s` regular functions on a principal open of `s`-space satisfy a
nonzero polynomial relation. The vanishing is in the localization itself, so
it survives every specialization where the chart denominator is nonzero. -/
theorem chart_relation {K ι : Type} [Field K] [Fintype ι] {s : ℕ} (hlt : s < Fintype.card ι)
    {d : MvPolynomial (Fin s) K} (hd : d ≠ 0) (v : ι → Localization.Away d) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ aeval v Q = 0 := by
  let R := MvPolynomial (Fin s) K
  let A := Localization.Away d
  let : IsDomain A := Localization.Away.isDomain hd
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2
    (IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
  have halg : Algebra.IsAlgebraic R A := IsLocalization.isAlgebraic A (Submonoid.powers d)
  by_contra h
  push Not at h
  have hi : AlgebraicIndependent K v := algebraicIndependent_iff.mpr fun p hp =>
    by_contra fun hn => h p hn hp
  have hcard := hi.cardinalMk_le_trdeg
  have ht : Algebra.trdeg K A = s := by
    rw [← trdeg_add_eq K R, trdeg_eq_zero_iff.mpr halg, add_zero]
    simp [R]
  change Cardinal.mk ι ≤ Algebra.trdeg K A at hcard
  rw [ht, Cardinal.mk_fintype] at hcard
  exact (Nat.not_le_of_lt hlt) (by exact_mod_cast hcard)

/-- Specializing a chart relation where its one denominator stays nonzero. -/
theorem chart_relation_spec {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {s : ℕ} {d : MvPolynomial (Fin s) K} (x : Fin s → F) (hx : aeval x d ≠ 0)
    (v : ι → Localization.Away d) {Q : MvPolynomial ι K} (hQ : aeval v Q = 0) :
    aeval ((IsLocalization.Away.liftAlgHom (S := Localization.Away d) d (f := aeval x)
      (isUnit_iff_ne_zero.mpr hx)) ∘ v) Q = 0 := by
  let f := IsLocalization.Away.liftAlgHom (S := Localization.Away d) d (f := aeval x)
    (isUnit_iff_ne_zero.mpr hx)
  exact (comp_aeval_apply v f Q).symm.trans ((congrArg f hQ).trans (map_zero f))

/-- If a nonzero polynomial vanishes on the whole Cartesian power, the base set
has cardinality at most its total degree. -/
theorem grid_bound {F : Type*} [Field F] {k : ℕ} (S : Finset F)
    {p : MvPolynomial (Fin k) F} (hp : p ≠ 0)
    (h : ∀ z : Fin k → F, (∀ i, z i ∈ S) → eval z p = 0) : S.card ≤ p.totalDegree := by
  by_contra! hlarge
  exact hp (eq_zero_of_eval_zero_at_prod_finset p (fun _ => S)
    (fun i => (degreeOf_le_totalDegree p i).trans_lt hlarge) h)

/-- One nonzero coefficient suffices to keep the grid bound uniform even over
field extensions and under specialization of an arbitrarily large parameter block. -/
theorem generic_grid {K : Type} [Field K] {c k : ℕ}
    {Q : MvPolynomial (Fin k) (MvPolynomial (Fin c) K)} (hQ : Q ≠ 0) :
    ∃ g : MvPolynomial (Fin c) K, g ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra K F] (u : Fin c → F) (_ : aeval u g ≠ 0)
        (S : Finset F), (∀ z : Fin k → F, (∀ i, z i ∈ S) →
          eval z (map (aeval u).toRingHom Q) = 0) → S.card ≤ Q.totalDegree := by
  classical
  obtain ⟨m, hm⟩ := support_nonempty.mpr hQ
  refine ⟨Q.coeff m, mem_support_iff.mp hm, ?_⟩
  intro F _ _ u hu S h
  let f := (aeval (R := K) u).toRingHom
  have hn : map f Q ≠ 0 := by
    intro hz
    exact hu <| by simpa [f, coeff_map] using congrArg (coeff m) hz
  apply (grid_bound S hn h).trans
  exact Finset.sup_mono (support_map_subset f Q)

/-- The uniform bound on every finite solution fibre from one incidence
relation per scalar coordinate. The hypothesis quantifies over tuples drawn
*with repetition* from the fibre, as in the balanced overlap-pattern proof. -/
theorem projected_fiber_bound {K : Type} [Field K] {c k t : ℕ}
    (Q : Fin t → MvPolynomial (Fin k) (MvPolynomial (Fin c) K)) (hne : ∀ j, Q j ≠ 0) :
    ∃ g : MvPolynomial (Fin c) K, g ≠ 0 ∧ ∃ D : ℕ,
      ∀ (F : Type) [Field F] [Algebra K F] (u : Fin c → F) (_ : aeval u g ≠ 0)
        (B : Finset (Fin t → F)),
        (∀ j (x : Fin k → Fin t → F), (∀ i, x i ∈ B) →
          eval (fun i => x i j) (map (aeval u).toRingHom (Q j)) = 0) → B.card ≤ D^t := by
  classical
  choose g hg hub using fun j => generic_grid (hne j)
  refine ⟨∏ j, g j, Finset.prod_ne_zero_iff.mpr (fun j _ => hg j),
    Finset.univ.sup (fun j => (Q j).totalDegree), ?_⟩
  intro F _ _ u hu B hB
  let S (j : Fin t) : Finset F := B.image (fun x => x j)
  have hs (j : Fin t) : (S j).card ≤ (Q j).totalDegree := by
    have hn : (aeval u) (g j) ≠ 0 := by
      rw [map_prod, Finset.prod_ne_zero_iff] at hu
      exact hu j (Finset.mem_univ _)
    apply hub j F u hn
    intro z hz
    have hpre (i : Fin k) : ∃ x ∈ B, x j = z i := Finset.mem_image.mp (hz i)
    choose x hx hxz using hpre
    simpa only [hxz] using hB j x hx
  calc
    B.card ≤ (Fintype.piFinset S).card := Finset.card_le_card (by
      intro x hx
      exact Fintype.mem_piFinset.mpr (fun j => Finset.mem_image_of_mem _ hx))
    _ = ∏ j, (S j).card := Fintype.card_piFinset _
    _ ≤ ∏ _j : Fin t, Finset.univ.sup (fun j => (Q j).totalDegree) := by
      exact Finset.prod_le_prod' (fun j _ => (hs j).trans <| Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))
    _ = _ := by simp

/-- A tuple of regular functions on a principal open of affine space. -/
structure Chart (K ι : Type) [Field K] where
  dim : ℕ
  denom : MvPolynomial (Fin dim) K
  valid : denom ≠ 0
  coord : ι → Localization.Away denom

/-- Membership in the rational image over the indicated field extension. -/
def Chart.Covers {K F ι : Type} [Field K] [Field F] [Algebra K F] (A : Chart K ι)
    (z : ι → F) : Prop := ∃ (x : Fin A.dim → F) (hx : aeval x A.denom ≠ 0),
      (IsLocalization.Away.liftAlgHom (S := Localization.Away A.denom) A.denom
        (f := aeval x) (isUnit_iff_ne_zero.mpr hx)) ∘ A.coord = z

/-- A finite union of rational images of lower dimension satisfies a single
nonzero polynomial equation, uniformly over all extensions of the base field. -/
theorem cover_relation {K ι J : Type} [Field K] [Fintype ι] [Fintype J]
    (A : J → Chart K ι) (h : ∀ j, (A j).dim < Fintype.card ι) :
    ∃ Q : MvPolynomial ι K, Q ≠ 0 ∧ ∀ (F : Type) [Field F] [Algebra K F]
      (z : ι → F), (∃ j, (A j).Covers z) → aeval z Q = 0 := by
  classical
  choose P hn hz using fun j => chart_relation (h j) (A j).valid (A j).coord
  refine ⟨∏ j, P j, Finset.prod_ne_zero_iff.mpr (fun j _ => hn j), ?_⟩
  rintro F _ _ z ⟨j,x,hx,rfl⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (chart_relation_spec x hx (A j).coord (hz j))

private theorem eval_blocks {K F σ τ : Type} [Field K] [Field F] [Algebra K F]
    (z : σ → F) (u : τ → F) (Q : MvPolynomial (σ ⊕ τ) K) :
    eval z (map (aeval u).toRingHom (sumRingEquiv K σ τ Q)) = aeval (Sum.elim z u) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; cases i <;> simp

/-- Projection/Cartesian-grid criterion for uniform boundedness of finite fibres.
For each scalar coordinate `j`, it suffices to cover `(z₁,…,zₖ, coeffs)`
coming from `k` members of the same fibre by finitely many charts of dimension
less than `k+c`, where `c` is the number of coefficients. No assumptions about
rational point counts, fibre dimension theorems, or Bézout are needed. -/
theorem bounded_fiber_of_charts {K : Type} [Field K] {c k t : ℕ} {J : Fin t → Type}
    [∀ j, Fintype (J j)] (A : ∀ j, J j → Chart K (Fin k ⊕ Fin c))
    (h : ∀ j l, (A j l).dim < k + c) :
    ∃ g : MvPolynomial (Fin c) K, g ≠ 0 ∧ ∃ D : ℕ,
      ∀ (F : Type) [Field F] [Algebra K F] (u : Fin c → F) (_ : aeval u g ≠ 0)
        (B : Finset (Fin t → F)),
        (∀ j (x : Fin k → Fin t → F), (∀ i, x i ∈ B) →
          ∃ l, (A j l).Covers (Sum.elim (fun i => x i j) u)) → B.card ≤ D^t := by
  classical
  choose Q hQ hvanish using fun j => cover_relation (A j) (fun l => by simpa using h j l)
  let P (j : Fin t) := sumRingEquiv K (Fin k) (Fin c) (Q j)
  have hn (j : Fin t) : P j ≠ 0 := (EmbeddingLike.map_ne_zero_iff).mpr (hQ j)
  obtain ⟨g,hg,D,hD⟩ := projected_fiber_bound P hn
  refine ⟨g,hg,D,?_⟩
  intro F _ _ u hu B hB
  apply hD F u hu B
  intro j x hx
  rw [show P j = _ from rfl, eval_blocks]
  exact hvanish j F _ (hB j x hx)

/-- Elementary generic specialization: even over a fixed finite characteristic,
a nonzero exceptional polynomial does not vanish on all coefficient vectors of
any extension field whose cardinality exceeds the total degree. -/
theorem exists_good_coefficients {K F : Type} [Field K] [Field F] [Algebra K F]
    [Fintype F] {c : ℕ} {g : MvPolynomial (Fin c) K} (hg : g ≠ 0)
    (hc : g.totalDegree < Fintype.card F) : ∃ u : Fin c → F, aeval u g ≠ 0 := by
  classical
  by_contra! hall
  have ht : map (algebraMap K F) g ≠ 0 := by
    exact fun h => hg (map_injective (algebraMap K F) (algebraMap K F).injective (by simpa using h))
  apply hc.not_ge
  have hb := grid_bound (Finset.univ : Finset F) ht (fun z _ => by
    simpa only [eval_map, aeval_def] using hall z)
  rw [Finset.card_univ] at hb
  exact hb.trans (Finset.sup_mono (support_map_subset (algebraMap K F) g))

/-- Finite-field form of the chart criterion. The constants `N, M` are uniform
in the field (of fixed characteristic containing the base). -/
theorem finite_field_fibers {K : Type} [Field K] {c k t : ℕ} {J : Fin t → Type}
    [∀ j, Fintype (J j)] (A : ∀ j, J j → Chart K (Fin k ⊕ Fin c))
    (h : ∀ j l, (A j l).dim < k + c) :
    ∃ N M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra K F], N < Fintype.card F →
      ∃ u : Fin c → F, ∀ B : Finset (Fin t → F),
        (∀ j (x : Fin k → Fin t → F), (∀ i, x i ∈ B) →
          ∃ l, (A j l).Covers (Sum.elim (fun i => x i j) u)) → B.card ≤ M := by
  obtain ⟨g,hg,D,hD⟩ := bounded_fiber_of_charts A h
  refine ⟨g.totalDegree,D^t,?_⟩
  intro F _ _ _ hF
  obtain ⟨u,hu⟩ := exists_good_coefficients (F := F) hg hF
  exact ⟨u,hD F u hu⟩

end E571Lower
