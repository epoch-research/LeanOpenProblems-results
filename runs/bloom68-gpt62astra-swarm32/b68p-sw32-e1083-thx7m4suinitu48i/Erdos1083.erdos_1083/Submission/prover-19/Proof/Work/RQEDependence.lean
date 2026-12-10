import Submission.Proof.Work.RealQE

/-! # Uniform polynomial dependence in semialgebraic fibers

Specialize the *one* sign dictionary of the family, not a dictionary obtained after fixing
parameters. Substitution by constants in the parameter slots does not increase total degree.
The coefficient hom can factor through a different ring for every fiber.

* `Semialgebraic.uniform_fiberDictionary`: both dictionary bounds precede specialization.
* `Semialgebraic.uniform_fiberRelation`: an empty-interior fiber satisfies one bounded-degree
  nonzero polynomial over its parameter field. The proof in fact covers the whole frontier.
* `Semialgebraic.uniform_coordinateImageRelation`: apply this to actual coordinate images
  given semialgebraicity of the projected family. `Semialgebraic.uniform_dropOneRelation`
  needs no such hypothesis; it uses the QE core to eliminate one real coordinate.

This file uses the split QE sources. With the merged QE core, replace the import above by
`import Work.RealQE` (do not import both versions of the core).
-/

noncomputable section

namespace Erdos1083.RQE

open MvPolynomial Finset Filter SignType
open scoped Topology

universe w

variable {ι σ τ K A : Type*} [CommRing K] [CommRing A]

/-- Substitute the parameter tuple `a` as constants; leave the active coordinates as variables. -/
def specializeParameters (f : K →+* A) (a : ι → A) :
    MvPolynomial (ι ⊕ σ) K →+* MvPolynomial σ A :=
  eval₂Hom (C.comp f) (Sum.elim (C ∘ a) X)

/-- Evaluating after specialization is evaluating the original test on the combined tuple. -/
theorem eval₂_specializeParameters {R : Type*} [CommRing R] (f : K →+* A) (a : ι → A)
    (g : A →+* R) (x : σ → R) (p : MvPolynomial (ι ⊕ σ) K) :
    eval₂ g x (specializeParameters f a p) = eval₂ (g.comp f) (Sum.elim (g ∘ a) x) p := by
  suffices H : (eval₂Hom g x).comp (specializeParameters f a) =
      eval₂Hom (g.comp f) (Sum.elim (g ∘ a) x) from RingHom.congr_fun H p
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [specializeParameters]
  · intro i
    cases i <;> simp [specializeParameters]

/-- A term-by-term degree bound; neither index type needs to be finite. -/
theorem totalDegree_specializeParameters_le [Nontrivial A] (f : K →+* A) (a : ι → A)
    (p : MvPolynomial (ι ⊕ σ) K) : (specializeParameters f a p).totalDegree ≤ p.totalDegree := by
  classical
  let v : ι ⊕ σ → MvPolynomial σ A := Sum.elim (C ∘ a) X
  have hv (i) (n : ℕ) : ((v i) ^ n).totalDegree ≤ n := by
    cases i with
    | inl i =>
      change ((C (a i) : MvPolynomial σ A) ^ n).totalDegree ≤ n
      rw [← map_pow, totalDegree_C]
      exact Nat.zero_le _
    | inr i => simp [v]
  change (eval₂ (C.comp f) v p).totalDegree ≤ _
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  refine (totalDegree_mul _ _).trans ?_
  simp only [RingHom.comp_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun i _ => hv i (d i)).trans (le_totalDegree hd)

/-- The set of active tuples at a given real parameter. -/
def fiberSet (P : (ι ⊕ σ → ℝ) → Prop) (a : ι → ℝ) : Set (σ → ℝ) :=
  {x | P (Sum.elim a x)}

/-- A finite sign dictionary for `s`, with both its size and its degrees bounded by `B`. -/
structure IsBoundedDictionary (g : A →+* ℝ) (s : Set (σ → ℝ)) (B : ℕ)
    (T : Finset (MvPolynomial σ A)) : Prop where
  card_le : T.card ≤ B
  degree_le : ∀ p ∈ T, p.totalDegree ≤ B
  controls : ∀ x y, Matches g T x y → (x ∈ s ↔ y ∈ s)

theorem IsBoundedDictionary.semialgebraic {g : A →+* ℝ} {s : Set (σ → ℝ)} {B : ℕ}
    {T : Finset (MvPolynomial σ A)} (H : IsBoundedDictionary g s B T) :
    Semialgebraic g (· ∈ s) := ⟨T, H.controls⟩

variable {P : (ι ⊕ σ → ℝ) → Prop} (h : K →+* ℝ)

/-- One bound for *all* fibers, even with a varying ring of specialization `A`. Its proof uses
`image` of the original dictionary: coincident tests or tests specializing to zero are harmless. -/
theorem Semialgebraic.uniform_fiberDictionary (hP : Semialgebraic h P) :
    ∃ B : ℕ, ∀ (A : Type w) [CommRing A] (f : K →+* A) (g : A →+* ℝ), g.comp f = h →
      ∀ a : ι → A, ∃ T : Finset (MvPolynomial σ A),
        IsBoundedDictionary g (fiberSet P (g ∘ a)) B T := by
  classical
  obtain ⟨S, hS⟩ := hP
  refine ⟨max S.card (S.sup totalDegree), ?_⟩
  intro A _ f g hg a
  have : Nontrivial A := g.domain_nontrivial
  refine ⟨S.image (specializeParameters f a), ⟨card_image_le.trans (le_max_left ..), ?_, ?_⟩⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact (totalDegree_specializeParameters_le f a p).trans <|
      (Finset.le_sup (f := totalDegree) hp).trans (le_max_right ..)
  · intro x y hxy
    apply hS
    intro p hp
    have he := hxy _ (mem_image_of_mem (specializeParameters f a) hp)
    simpa only [eval₂_specializeParameters, hg] using he

/-- In particular, for arbitrary real parameters the tests are real polynomials. -/
theorem Semialgebraic.uniform_real_fiberDictionary (hP : Semialgebraic h P) :
    ∃ B : ℕ, ∀ a : ι → ℝ, ∃ T : Finset (MvPolynomial σ ℝ),
      IsBoundedDictionary (RingHom.id ℝ) (fiberSet P a) B T := by
  obtain ⟨B, H⟩ := hP.uniform_fiberDictionary h
  exact ⟨B, H ℝ h (RingHom.id ℝ) (RingHom.id_comp _)⟩

/-- If the coefficients and parameters lie in `L`, no real coefficients outside `L` are
needed. `L` may be just a subring, and is chosen *after* the complexity bound. -/
theorem Semialgebraic.uniform_subring_fiberDictionary (hP : Semialgebraic h P) :
    ∃ B : ℕ, ∀ (L : Subring ℝ), (∀ c, h c ∈ L) → ∀ a : ι → L,
      ∃ T : Finset (MvPolynomial σ L), IsBoundedDictionary L.subtype (fiberSet P (L.subtype ∘ a)) B T := by
  obtain ⟨B, H⟩ := hP.uniform_fiberDictionary h
  exact ⟨B, fun L hL => H L (h.codRestrict L hL) L.subtype rfl⟩

/- The polynomial wall of a dictionary. -/

variable (g : A →+* ℝ) (T : Finset (MvPolynomial σ A))

/-- Off the zeros of the nontrivial tests, all signs match on a neighborhood (in the product
topology, even for infinitely many coordinates). Tests killed by `g` have constant sign. -/
theorem eventually_matches_of_nonvanishing {x : σ → ℝ}
    (hn : ∀ p ∈ T, MvPolynomial.map g p ≠ 0 → eval₂ g x p ≠ 0) :
    ∀ᶠ y in 𝓝 x, Matches g T x y := by
  apply (Filter.eventually_all_finset T).mpr
  intro p hp
  by_cases he : MvPolynomial.map g p = 0
  · simp [eval₂_eq_eval_map, he]
  have hc : Continuous (fun y : σ → ℝ => eval₂ g y p) := by
    simpa only [eval₂_eq_eval_map] using (MvPolynomial.map g p).continuous_eval
  have hs := ((continuousAt_sign_of_ne_zero (hn p hp he)).comp
    (f := fun y : σ → ℝ => eval₂ g y p) hc.continuousAt).tendsto
  rw [nhds_discrete SignType, tendsto_pure] at hs
  exact hs.mono fun _ hy => hy.symm

/-- Product in the original ring of all tests that survive as *nonzero polynomials* over `ℝ`.
For an embedding, these are exactly the nonzero tests. The empty product is `1`. -/
def testProduct : MvPolynomial σ A := by
  classical exact ∏ p ∈ T.filter (fun p => MvPolynomial.map g p ≠ 0), p

/-- Nonzero even after realization over the reals, without assuming injectivity of `g`. -/
theorem map_testProduct_ne_zero : MvPolynomial.map g (testProduct g T) ≠ 0 := by
  classical
  rw [testProduct, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun _ hp => (mem_filter.mp hp).2

theorem testProduct_ne_zero : testProduct g T ≠ 0 :=
  fun he => map_testProduct_ne_zero g T (by rw [he, map_zero])

theorem eventually_matches_of_testProduct_ne_zero {x : σ → ℝ}
    (hn : eval₂ g x (testProduct g T) ≠ 0) : ∀ᶠ y in 𝓝 x, Matches g T x y := by
  classical
  apply eventually_matches_of_nonvanishing g T
  intro p hp he hz
  apply hn
  change eval₂Hom g x (testProduct g T) = 0
  rw [testProduct, map_prod]
  exact Finset.prod_eq_zero (mem_filter.mpr ⟨hp, he⟩) hz

variable {g T} {s : Set (σ → ℝ)} {B : ℕ}

theorem IsBoundedDictionary.degree_testProduct_le (H : IsBoundedDictionary g s B T) :
    (testProduct g T).totalDegree ≤ B * B := by
  classical
  let U := T.filter (fun p => MvPolynomial.map g p ≠ 0)
  calc
    (testProduct g T).totalDegree ≤ ∑ p ∈ U, p.totalDegree := totalDegree_finsetProd U id
    _ ≤ U.card * B := U.sum_le_card_nsmul _ _ fun p hp => H.degree_le p (mem_filter.mp hp).1
    _ ≤ B * B := Nat.mul_le_mul_right B ((card_filter_le ..).trans H.card_le)

/-- A single polynomial vanishes on the entire frontier, including points outside the set. -/
theorem IsBoundedDictionary.testProduct_eq_zero_on_frontier (H : IsBoundedDictionary g s B T)
    {x : σ → ℝ} (hx : x ∈ frontier s) : eval₂ g x (testProduct g T) = 0 := by
  by_contra hn
  have he := eventually_matches_of_testProduct_ne_zero g T hn
  by_cases hxs : x ∈ s
  · apply (mem_frontier_iff_notMem_interior hxs).mp hx
    exact mem_interior_iff_mem_nhds.mpr (he.mono fun y hy => (H.controls x y hy).mp hxs)
  · have hxc : x ∈ sᶜ := hxs
    rw [← frontier_compl s] at hx
    apply (mem_frontier_iff_notMem_interior hxc).mp hx
    exact mem_interior_iff_mem_nhds.mpr (he.mono fun y hy => (H.controls x y hy).not.mp hxs)

/-- A nonzero polynomial in the active variables, of degree at most `D`, vanishing at **every**
point of the indicated set (not a separate polynomial for each point). -/
def HasPolynomialRelation (g : A →+* ℝ) (s : Set (σ → ℝ)) (D : ℕ) : Prop :=
  ∃ p : MvPolynomial σ A, p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ x ∈ s, eval₂ g x p = 0

theorem IsBoundedDictionary.relation_of_emptyInterior (H : IsBoundedDictionary g s B T)
    (hi : interior s = ∅) : HasPolynomialRelation g s (B * B) := by
  refine ⟨testProduct g T, testProduct_ne_zero g T, H.degree_testProduct_le, fun x hx => ?_⟩
  apply H.testProduct_eq_zero_on_frontier
  exact (mem_frontier_iff_notMem_interior hx).mpr (by simp [hi])

/-- The bound precedes the choice of both the coefficient subfield and the parameter tuple. -/
theorem Semialgebraic.uniform_subfield_fiberRelation (hP : Semialgebraic h P) :
    ∃ D : ℕ, ∀ (L : Subfield ℝ), (∀ c, h c ∈ L) → ∀ a : ι → L,
      interior (fiberSet P (L.subtype ∘ a)) = ∅ →
      HasPolynomialRelation L.subtype (fiberSet P (L.subtype ∘ a)) D := by
  obtain ⟨B, H⟩ := hP.uniform_fiberDictionary h
  refine ⟨B * B, fun L hL a hi => ?_⟩
  obtain ⟨T, hT⟩ := H L (h.codRestrict L hL) L.subtype rfl a
  exact hT.relation_of_emptyInterior hi

/-- The smallest real subfield containing the input coefficients and the specialized parameters. -/
def parameterField (a : ι → ℝ) : Subfield ℝ := Subfield.closure (Set.range h ∪ Set.range a)

/-- Main active-family theorem. No auxiliary real coefficients: the polynomial is over the
subfield generated by `h(K)` and `a`. The degree bound is uniform in `a`. -/
theorem Semialgebraic.uniform_fiberRelation (hP : Semialgebraic h P) :
    ∃ D : ℕ, ∀ a : ι → ℝ, interior (fiberSet P a) = ∅ →
      HasPolynomialRelation (parameterField h a).subtype (fiberSet P a) D := by
  obtain ⟨D, H⟩ := hP.uniform_subfield_fiberRelation h
  refine ⟨D, fun a => ?_⟩
  exact H (parameterField h a) (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
    (fun i => ⟨a i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩)

/-- A fixed integer-coefficient family allows the bound to be chosen even before the subfield
`L` is named. Both the sign tests and the relation are over `L`. -/
theorem Semialgebraic.uniform_integer_fibers (hP : Semialgebraic (Int.castRingHom ℝ) P) :
    ∃ B : ℕ, ∀ (L : Subfield ℝ) (a : ι → L), ∃ T : Finset (MvPolynomial σ L),
      IsBoundedDictionary L.subtype (fiberSet P (L.subtype ∘ a)) B T ∧
      (interior (fiberSet P (L.subtype ∘ a)) = ∅ →
        HasPolynomialRelation L.subtype (fiberSet P (L.subtype ∘ a)) (B * B)) := by
  obtain ⟨B, H⟩ := hP.uniform_fiberDictionary (Int.castRingHom ℝ)
  refine ⟨B, fun L a => ?_⟩
  obtain ⟨T, hT⟩ := H L (Int.castRingHom L) L.subtype (RingHom.ext_int ..) a
  exact ⟨T, hT, hT.relation_of_emptyInterior⟩

/-- A common relation rules out algebraic independence at each point of the set. -/
theorem HasPolynomialRelation.not_algebraicIndependent {L : Subfield ℝ} {D : ℕ}
    (H : HasPolynomialRelation L.subtype s D) {x : σ → ℝ} (hx : x ∈ s) :
    ¬ AlgebraicIndependent L x := by
  obtain ⟨p, hp, _, hv⟩ := H
  exact fun hi => hp (hi.eq_zero_of_aeval_eq_zero p (hv x hx))

/- Coordinate images. The general interface takes semialgebraicity of the projected *family*,
not a non-uniform hypothesis on each projected fiber separately. -/

/-- The family of actual images of the fibers under the indicated coordinate projection. -/
def coordinateImageFamily (P : (ι ⊕ σ → ℝ) → Prop) (j : τ → σ) (v : ι ⊕ τ → ℝ) : Prop :=
  v ∘ Sum.inr ∈ (fun x => x ∘ j) '' fiberSet P (v ∘ Sum.inl)

@[simp] theorem fiberSet_coordinateImageFamily (j : τ → σ) (a : ι → ℝ) :
    fiberSet (coordinateImageFamily P j) a = (fun x => x ∘ j) '' fiberSet P a := rfl

/-- Any coordinate image with empty interior has a bounded relation **in the selected variables**,
with coefficients in the original parameter field. For block elimination, supply `hπ` from QE
on the *whole* projected family, before specializing `a`. -/
theorem Semialgebraic.uniform_coordinateImageRelation {j : τ → σ}
    (hπ : Semialgebraic h (coordinateImageFamily P j)) :
    ∃ D : ℕ, ∀ a : ι → ℝ, interior ((fun x => x ∘ j) '' fiberSet P a) = ∅ →
      HasPolynomialRelation (parameterField h a).subtype ((fun x => x ∘ j) '' fiberSet P a) D :=
  hπ.uniform_fiberRelation h

/-- Pulling a coordinate relation back to the source preserves nonzeroness for an injective
selection of coordinates. It does not increase the degree bound. -/
theorem HasPolynomialRelation.of_coordinateImage {D : ℕ} {j : τ → σ} (hj : Function.Injective j)
    (H : HasPolynomialRelation g ((fun x => x ∘ j) '' s) D) : HasPolynomialRelation g s D := by
  obtain ⟨p, hp, hd, hv⟩ := H
  refine ⟨rename j p, (rename_eq_zero_iff_of_injective p hj).not.mpr hp,
    (totalDegree_rename_le j p).trans hd, fun x hx => ?_⟩
  rw [eval₂_rename]
  exact hv _ (Set.mem_image_of_mem _ hx)

/-- One-coordinate deletion, using only the one-variable projection theorem. There is no block
QE implementation here. -/
theorem Semialgebraic.coordinateImage_some {Q : (ι ⊕ Option σ → ℝ) → Prop}
    (hQ : Semialgebraic h Q) : Semialgebraic h (coordinateImageFamily Q some) := by
  let j : ι ⊕ Option σ → Option (ι ⊕ σ) := Sum.elim (some ∘ Sum.inl) (Option.map Sum.inr)
  apply Semialgebraic.congr h ((hQ.reindex h j).ex h)
  intro v
  have join (z : ℝ) : (fun i : Option (ι ⊕ σ) => i.elim z v) ∘ j =
      Sum.elim (v ∘ Sum.inl) (fun i : Option σ => i.elim z (v ∘ Sum.inr)) := by
    funext i
    rcases i with i | (_ | i) <;> rfl
  change (∃ z, Q ((fun i : Option (ι ⊕ σ) => i.elim z v) ∘ j)) ↔ _
  simp only [join]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨fun i => i.elim z (v ∘ Sum.inr), hz, rfl⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨x none, ?_⟩
    have eq : (fun i : Option σ => i.elim (x none) (v ∘ Sum.inr)) = x := by
      funext i
      cases i with
      | none => rfl
      | some i => exact (congrFun he i).symm
    rwa [eq]

/-- One-coordinate projection with no extra definability hypothesis. The same polynomial
vanishes on the retained coordinates of **all** source points in the fiber. -/
theorem Semialgebraic.uniform_dropOneRelation {Q : (ι ⊕ Option σ → ℝ) → Prop}
    (hQ : Semialgebraic h Q) :
    ∃ D : ℕ, ∀ a : ι → ℝ, interior ((fun x => x ∘ some) '' fiberSet Q a) = ∅ →
      ∃ p : MvPolynomial σ (parameterField h a), p ≠ 0 ∧ p.totalDegree ≤ D ∧
        ∀ x ∈ fiberSet Q a, eval₂ (parameterField h a).subtype (x ∘ some) p = 0 := by
  obtain ⟨D, H⟩ := (hQ.coordinateImage_some h).uniform_coordinateImageRelation h
  refine ⟨D, fun a hi => ?_⟩
  obtain ⟨p, hp, hd, hv⟩ := H a hi
  exact ⟨p, hp, hd, fun x hx => hv _ (Set.mem_image_of_mem _ hx)⟩

/-- For a finite ambient tuple the bound can precede the choice of coordinate subset as well
as the choice of parameters. The only QE input is semialgebraicity of the projected families. -/
theorem uniform_coordinateSubsetRelations [Finite σ]
    (hπ : ∀ J : Finset σ, Semialgebraic h (coordinateImageFamily P ((↑) : J → σ))) :
    ∃ D : ℕ, ∀ (J : Finset σ) (a : ι → ℝ),
      interior ((fun x => x ∘ ((↑) : J → σ)) '' fiberSet P a) = ∅ →
      HasPolynomialRelation (parameterField h a).subtype
        ((fun x => x ∘ ((↑) : J → σ)) '' fiberSet P a) D := by
  classical
  let _ := Fintype.ofFinite σ
  choose b hb using fun J => (hπ J).uniform_coordinateImageRelation h
  refine ⟨Finset.univ.sup b, fun J a hi => ?_⟩
  obtain ⟨p, hp, hd, hv⟩ := hb J a hi
  exact ⟨p, hp, hd.trans (Finset.le_sup (Finset.mem_univ J)), hv⟩

end Erdos1083.RQE
