import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Algebraic core of the bounded rooted-fiber argument. All index types may live in `Type 0`. -/
namespace BCGrid
open MvPolynomial
open scoped Matrix

/-- A polynomial map from fewer variables to more has a polynomial relation. -/
theorem chart_relation {k I O : Type} [Field k] [Fintype I] [Fintype O]
    (h : Fintype.card I < Fintype.card O) (f : O → MvPolynomial I k) :
    ∃ P : MvPolynomial O k, P ≠ 0 ∧ aeval f P = 0 := by
  by_contra! hn
  have hi : AlgebraicIndependent k f := algebraicIndependent_iff.mpr (by
    intro p hp
    by_contra hnz
    exact hn p hnz hp)
  have hc := hi.cardinalMk_le_trdeg
  simp [Cardinal.mk_fintype] at hc
  omega

/-- A finite union of polynomial chart images still has a common relation, including
as an identity in the coordinate polynomial ring of *each* chart. -/
theorem charts_relation {k O A : Type} [Field k] [Fintype O] [Fintype A]
    {I : A → Type} [∀ i, Fintype (I i)] (h : ∀ i, Fintype.card (I i) < Fintype.card O)
    (f : (i : A) → O → MvPolynomial (I i) k) :
    ∃ P : MvPolynomial O k, P ≠ 0 ∧ ∀ i, aeval (f i) P = 0 := by
  classical
  choose p hp he using fun i => chart_relation (h i) (f i)
  refine ⟨∏ i, p i, Finset.prod_ne_zero_iff.mpr (fun i _ => hp i), ?_⟩
  intro i
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (he i)

/-- Specializing the input variables over any extension preserves a chart relation. -/
theorem eval_on_chart {k K O I : Type} [Field k] [Field K] [Algebra k K]
    (f : O → MvPolynomial I k) (P : MvPolynomial O k) (h : aeval f P = 0) (x : I → K) :
    aeval (fun i => aeval x (f i)) P = 0 := by
  rw [← MvPolynomial.comp_aeval_apply, h, map_zero]

/-- A nonzero relation in selectors and parameters cuts every full selector grid
uniformly away from the zero set of one polynomial in the parameters only. -/
theorem grid_obstruction {k T C : Type} [Field k] [Finite T]
    (P : MvPolynomial (T ⊕ C) k) (hp : P ≠ 0) :
    ∃ g : MvPolynomial C k, g ≠ 0 ∧ ∃ D : ℕ,
    ∀ {K : Type} [Field K] [Algebra k K] (c : C → K), aeval c g ≠ 0 →
      ∀ S : Finset K, (∀ t : T → K, (∀ i, t i ∈ S) → aeval (Sum.elim t c) P = 0) →
        S.card ≤ D := by
  classical
  let Q := sumAlgEquiv k T C P
  have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hp
  obtain ⟨m, hm⟩ := (MvPolynomial.support_nonempty.mpr hQ)
  refine ⟨Q.coeff m, MvPolynomial.mem_support_iff.mp hm, Q.totalDegree, ?_⟩
  intro K _ _ c hc S hall
  let Q' := MvPolynomial.map (aeval c).toRingHom Q
  have hQ' : Q' ≠ 0 := by
    intro hz
    apply hc
    simpa [Q', MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff m) hz
  by_contra! hlt
  apply hQ'
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q' (fun _ => S)
  · intro i
    exact lt_of_le_of_lt ((Q'.degreeOf_le_totalDegree i).trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hlt
  · intro t ht
    rw [show eval t Q' = aeval (Sum.elim t c) P by
      let l := ((eval t).comp (MvPolynomial.map (aeval c).toRingHom)).comp
        (sumAlgEquiv k T C).toRingHom
      have h : l = (aeval (Sum.elim t c)).toRingHom := by
        ext i <;> simp [l]
        cases i <;> simp
      exact RingHom.congr_fun h P]
    exact hall t ht


/-- Reusable geometry-free fiber bound. The charts need only cover the configurations
that are of interest; they may contain extraneous points. -/
theorem bounded_grid_of_chart_cover {k T C A : Type}
    [Field k] [Fintype T] [Fintype C] [Fintype A] {I : A → Type} [∀ i, Fintype (I i)]
    (h : ∀ i, Fintype.card (I i) < Fintype.card (T ⊕ C))
    (f : (i : A) → T ⊕ C → MvPolynomial (I i) k) :
    ∃ g : MvPolynomial C k, g ≠ 0 ∧ ∃ D : ℕ,
    ∀ {K : Type} [Field K] [Algebra k K] (c : C → K), aeval c g ≠ 0 →
      ∀ S : Finset K,
        (∀ t : T → K, (∀ i, t i ∈ S) → ∃ j, ∃ x : I j → K,
          Sum.elim t c = (fun i => aeval x (f j i))) → S.card ≤ D := by
  obtain ⟨P, hp, hP⟩ := charts_relation h f
  obtain ⟨g, hg, D, hd⟩ := grid_obstruction P hp
  refine ⟨g, hg, D, fun c hc S hcov => hd c hc S ?_⟩
  intro t ht
  obtain ⟨j, x, hx⟩ := hcov t ht
  rw [hx]
  exact eval_on_chart _ _ (hP j) _

/-- Specialization in any sufficiently large finite extension of the chosen base field. -/
theorem exists_good_parameters {k K C : Type} [Field k] [Field K] [Algebra k K]
    [Fintype K] [Finite C] (g : MvPolynomial C k) (hg : g ≠ 0)
    (h : g.totalDegree < Fintype.card K) : ∃ c : C → K, aeval c g ≠ 0 := by
  classical
  by_contra! hc
  let g' := MvPolynomial.map (algebraMap k K) g
  have h' : g' = 0 := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset g' (fun _ => Finset.univ)
    (fun i => by
      rw [Finset.card_univ]
      exact ((g'.degreeOf_le_totalDegree i).trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _))).trans_lt h)
    (fun c _ => by simpa [g', MvPolynomial.eval_map, MvPolynomial.aeval_def] using hc c)
  exact hg ((MvPolynomial.map_injective _ (algebraMap k K).injective) (h'.trans (map_zero _).symm))

/-- The adjugate solver used when constructing a polynomial chart. `u` is an extra
input; at an actual configuration we give it the reciprocal determinant. -/
theorem adjugate_recovers {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (x y : n → K) (u : K) (hu : u * A.det = 1)
    (hy : A *ᵥ x = y) : u • (A.adjugate *ᵥ y) = x := by
  rw [← hy, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, hu, one_smul]

/-- Coefficients of different sites can be separated by evaluation at a *base* field
scalar. Using a somewhat loose degree bound makes edge cases easy. -/
theorem base_separator {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    {m w : ℕ} (z : Fin m → Fin w → K) (hz : Function.Injective z)
    (hcard : m * m * w < Fintype.card k) :
    ∃ t : k, Function.Injective
      (fun e => ∑ j : Fin w, z e j * (algebraMap k K t) ^ (j : ℕ)) := by
  classical
  let E (v : Fin w → K) : Polynomial K := ∑ j : Fin w, Polynomial.monomial (j : ℕ) (v j)
  have coeff (v : Fin w → K) (i : Fin w) : (E v).coeff i = v i := by
    simp [E, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ← Fin.ext_iff]
  have inj : Function.Injective E := fun x y h => funext fun j =>
    (coeff x j).symm.trans ((congrArg (fun p : Polynomial K => p.coeff (j : ℕ)) h).trans (coeff y j))
  have deg (v : Fin w → K) : (E v).natDegree ≤ w :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => (Polynomial.natDegree_monomial_le ..).trans i.isLt.le
  let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)
  let D (p : Fin m × Fin m) := E (z p.1) - E (z p.2)
  let P := ∏ p ∈ pairs, D p
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    sub_ne_zero.mpr fun h => (Finset.mem_filter.mp hi).2 (hz (inj h))
  have hD (p : Fin m × Fin m) : (D p).natDegree ≤ w := by
    simpa [D] using Polynomial.natDegree_sub_le_of_le (deg (z p.1)) (deg (z p.2))
  have hP : P.natDegree < Fintype.card k := by
    refine lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans ?_) hcard
    calc
      ∑ i ∈ pairs, (D i).natDegree ≤ ∑ _i ∈ pairs, w := Finset.sum_le_sum fun i _ => hD i
      _ ≤ m * m * w := by simpa [pairs, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_le_mul_right w (Finset.card_filter_le (s := (Finset.univ : Finset (Fin m × Fin m))) _)
  obtain ⟨t, ht⟩ : ∃ t : k, P.eval (algebraMap k K t) ≠ 0 := by
    by_contra! hall
    exact hp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (algebraMap k K).injective hall hP)
  refine ⟨t, fun {i j} hij => ?_⟩
  by_contra hne
  apply ht
  rw [show P.eval (algebraMap k K t) = ∏ p ∈ pairs, (D p).eval (algebraMap k K t) by
    simp [P, Polynomial.eval_prod]]
  apply Finset.prod_eq_zero (i := (i,j)) (by simp [pairs, hne])
  simpa [D, E, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using sub_eq_zero.mpr hij


/-- Universal chart for a system of linear equations in the coefficient blocks. The
entries and the right-hand sides are themselves polynomials in `V` vertex variables.
`split` enumerates the pivot and free columns. This theorem constructs *polynomials*,
not rational functions, and works over every field extension simultaneously. -/
theorem pivot_chart {k V E F J L T : Type} [Field k] [Fintype E] [DecidableEq E]
    [Fintype F] [Fintype J] (split : E ⊕ F ≃ J)
    (A : E → J → MvPolynomial V k) (rhs : L → E → MvPolynomial V k)
    (obs : T → MvPolynomial V k) :
    ∃ f : T ⊕ (L × J) → MvPolynomial (V ⊕ ((L × F) ⊕ Unit)) k,
    ∀ {K : Type} [Field K] [Algebra k K] (v : V → K) (c : L × J → K),
      (Matrix.of fun i j => aeval v (A i (split (.inl j)))).det ≠ 0 →
      (∀ l i, ∑ j, aeval v (A i j) * c (l,j) = aeval v (rhs l i)) →
      ∃ x : V ⊕ ((L × F) ⊕ Unit) → K,
        Sum.elim (fun t => aeval v (obs t)) c = (fun i => aeval x (f i)) := by
  classical
  let D := V ⊕ ((L × F) ⊕ Unit)
  let lift : MvPolynomial V k →ₐ[k] MvPolynomial D k := rename Sum.inl
  let u : MvPolynomial D k := X (.inr (.inr ()))
  let free (l : L) (j : F) : MvPolynomial D k := X (.inr (.inl (l,j)))
  let B : Matrix E E (MvPolynomial D k) := Matrix.of fun i j => lift (A i (split (.inl j)))
  let r (l : L) (i : E) := lift (rhs l i) - ∑ j, lift (A i (split (.inr j))) * free l j
  let fill (l : L) (j : J) : MvPolynomial D k := Sum.elim
    (fun i => u * (B.adjugate *ᵥ r l) i) (free l) (split.symm j)
  refine ⟨Sum.elim (fun t => lift (obs t)) (fun t => fill t.1 t.2), ?_⟩
  intro K _ _ v c hdet hcon
  let b : Matrix E E K := Matrix.of fun i j => aeval v (A i (split (.inl j)))
  let x : D → K := Sum.elim v (Sum.elim (fun t => c (t.1, split (.inr t.2))) (fun _ => b.det⁻¹))
  have hl (p : MvPolynomial V k) : aeval x (lift p) = aeval v p := by
    simp [lift, aeval_rename, x, Function.comp_def]
  have hf (l : L) (j : F) : aeval x (free l j) = c (l, split (.inr j)) := by simp [free, x]
  have hB : (aeval x).mapMatrix B = b := by ext i j; exact hl _
  have hr (l : L) : (fun i => aeval x (r l i)) = b *ᵥ (fun j => c (l, split (.inl j))) := by
    funext i
    have hc := hcon l i
    rw [← split.sum_comp, Fintype.sum_sum_type] at hc
    simp only [r, map_sub, map_sum, map_mul, hl, hf]
    exact sub_eq_iff_eq_add.mpr hc.symm
  refine ⟨x, funext (fun i => ?_)⟩
  rcases i with t | ⟨l,j⟩
  · exact (hl _).symm
  · obtain ⟨j, rfl⟩ := split.surjective j
    cases j with
    | inr j => simpa [fill] using (hf l j).symm
    | inl j =>
      change c (l, split (.inl j)) = aeval x (fill l (split (.inl j)))
      simp only [fill, Equiv.symm_apply_apply, Sum.elim_inl, map_mul]
      have hmul : aeval x ((B.adjugate *ᵥ r l) j) =
          (b.adjugate *ᵥ (fun i => aeval x (r l i))) j := by
        change (aeval x).toRingHom _ = _
        rw [RingHom.map_mulVec]
        change ((aeval x).mapMatrix B.adjugate *ᵥ _) j = _
        rw [AlgHom.map_adjugate, hB]
        rfl
      rw [hmul, hr]
      simpa [u, x] using (congrFun (adjugate_recovers b (fun t => c (l, split (.inl t)))
        _ b.det⁻¹ (inv_mul_cancel₀ hdet) rfl) j).symm


/-- Feature indexed by a base-field slope and a power. These span a deliberately
redundant polynomial pool and guarantee explicit Vandermonde pivots. -/
def feature {k B : Type} [CommSemiring k] [CommSemiring B] [Algebra k B]
    {w d : ℕ} (z : Fin w → B) (j : k × Fin d) : B :=
  (∑ i : Fin w, z i * (algebraMap k B j.1) ^ (i : ℕ)) ^ (j.2 : ℕ)

/-- All algebra for one incidence pattern. The `site`s must specialize to distinct
points at the *witness*, not on the whole formal parameter space. There are `m`
sites, `|L|` polynomial blocks, `|V|` vertex variables, and `|T|` selectors. -/
theorem pattern_relation {k V L T : Type} [Field k] [Fintype k] [Fintype V] [Fintype L] [Fintype T]
    {w d m : ℕ} (hm : m ≤ d) (hk : m * m * w < Fintype.card k)
    (hcnt : Fintype.card V + Fintype.card L * (Fintype.card k * d - m) + 1 <
      Fintype.card T + Fintype.card L * (Fintype.card k * d))
    (site : Fin m → Fin w → MvPolynomial V k) (target : L → Fin m → MvPolynomial V k)
    (obs : T → MvPolynomial V k) :
    ∃ P : MvPolynomial (T ⊕ (L × (k × Fin d))) k, P ≠ 0 ∧
    ∀ {K : Type} [Field K] [Algebra k K] (v : V → K) (c : L × (k × Fin d) → K),
      Function.Injective (fun e i => aeval v (site e i)) →
      (∀ l e, ∑ j : k × Fin d, feature (fun i => aeval v (site e i)) j * c (l,j) = aeval v (target l e)) →
      aeval (Sum.elim (fun t => aeval v (obs t)) c) P = 0 := by
  classical
  let J := k × Fin d
  let piv (t : k) (i : Fin m) : J := (t, i.castLE hm)
  have hinj (t : k) : Function.Injective (piv t) := fun _ _ h => Fin.ext (congrArg (fun p : J => p.2.val) h)
  let F (t : k) := ↥((Set.range (piv t))ᶜ : Set J)
  let split (t : k) : Fin m ⊕ F t ≃ J :=
    ((Equiv.ofInjective _ (hinj t)).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  let A (e : Fin m) (j : J) := feature (site e) j
  choose f hf using fun t => pivot_chart (split t) A target obs
  have hd (t : k) : Fintype.card (F t) = Fintype.card k * d - m := by
    have hh := Fintype.card_congr (split t)
    simp only [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hh
    omega
  obtain ⟨P, hp, hP⟩ := charts_relation (f := f) (fun t => by
    simpa only [J, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
      hd, add_assoc] using hcnt)
  refine ⟨P, hp, ?_⟩
  intro K _ _ v c hz hc
  obtain ⟨t, ht⟩ := base_separator _ hz hk
  let node (e : Fin m) := ∑ i : Fin w, aeval v (site e i) * (algebraMap k K t) ^ (i : ℕ)
  have det : (Matrix.of fun i j => aeval v (A i (split t (.inl j)))).det ≠ 0 := by
    convert Matrix.det_vandermonde_ne_zero_iff.mpr (show Function.Injective node from ht) using 2
    ext i j
    change aeval v (feature (site i) (piv t j)) = node i ^ (j : ℕ)
    simp [feature, piv, node]
  obtain ⟨x, hx⟩ := hf t v c det (by simpa [A, feature] using hc)
  rw [hx]
  exact eval_on_chart _ _ (hP t) _


/-- Version for internally disjoint packings: the relation need only vanish on
pairwise-distinct selector values. A Vandermonde factor fills in the missing diagonals. -/
theorem packing_grid_obstruction {k C : Type} {s : ℕ} [Field k]
    (P : MvPolynomial (Fin s ⊕ C) k) (hp : P ≠ 0) :
    ∃ g : MvPolynomial C k, g ≠ 0 ∧ ∃ D : ℕ,
    ∀ {K : Type} [Field K] [Algebra k K] (c : C → K), aeval c g ≠ 0 →
      ∀ S : Finset K, (∀ t : Fin s → K, (∀ i, t i ∈ S) → Function.Injective t →
        aeval (Sum.elim t c) P = 0) → S.card ≤ D := by
  let nodes : Fin s → MvPolynomial (Fin s ⊕ C) k := fun i => X (.inl i)
  have hnodes : Function.Injective nodes := MvPolynomial.X_injective.comp Sum.inl_injective
  let Δ := (Matrix.vandermonde nodes).det
  obtain ⟨g, hg, D, hd⟩ := grid_obstruction (P * Δ) (mul_ne_zero hp (Matrix.det_vandermonde_ne_zero_iff.mpr hnodes))
  refine ⟨g, hg, D, fun c hc S hpack => hd c hc S ?_⟩
  intro t ht
  rw [map_mul]
  by_cases hi : Function.Injective t
  · exact mul_eq_zero_of_left (hpack t ht hi) _
  · apply mul_eq_zero_of_right
    change aeval (Sum.elim t c) (Matrix.vandermonde nodes).det = 0
    rw [AlgHom.map_det]
    convert not_ne_iff.mp (hi ∘ Matrix.det_vandermonde_ne_zero_iff.mp) using 2
    ext i j
    simp [nodes]


/-- Grid-to-copy count for a fixed side assignment. `pt` records the coordinates
distinguishing copies (one chosen vertex for a disjoint packing, or all nonroots
for arbitrary extensions). It suffices to have a pattern relation for every ordered
choice of *distinct* members of the collection. -/
theorem collection_bound {k C B : Type} [Field k] [Fintype B] {s : ℕ}
    (P : B → MvPolynomial (Fin s ⊕ C) k) (hP : ∀ j, P j ≠ 0) :
    ∃ g : MvPolynomial C k, g ≠ 0 ∧ ∃ D : ℕ,
    ∀ {K : Type} [Field K] [Algebra k K] (c : C → K), aeval c g ≠ 0 →
      ∀ {E : Type} [Fintype E] (pt : E → B → K), Function.Injective pt →
        (∀ j (f : Fin s → E), Function.Injective f →
          aeval (Sum.elim (fun i => pt (f i) j) c) (P j) = 0) →
        Fintype.card E ≤ D ^ Fintype.card B := by
  classical
  choose g hg D hd using fun j => packing_grid_obstruction (P j) (hP j)
  let d := Finset.univ.sup D
  refine ⟨∏ j, g j, Finset.prod_ne_zero_iff.mpr (fun j _ => hg j), d, ?_⟩
  intro K _ _ c hc E _ pt hpt hrel
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  let S (j : B) := Finset.univ.image (fun e => pt e j)
  have hin (e : E) (j : B) : pt e j ∈ S j := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsize (j : B) : (S j).card ≤ d := by
    refine le_trans (hd j c (hc j (Finset.mem_univ j)) (S j) ?_) (Finset.le_sup (Finset.mem_univ j))
    intro t ht hit
    have hchoice (i : Fin s) : ∃ e : E, pt e j = t i := by simpa [S] using ht i
    choose f hf using hchoice
    have hif : Function.Injective f := fun _ _ h => hit <| by simp only [← hf, h]
    simpa only [hf] using hrel j f hif
  let embed (e : E) (j : B) : ↥(S j) := ⟨pt e j, hin e j⟩
  have hh : Function.Injective embed := fun _ _ h => hpt <| funext fun j => congrArg Subtype.val (congrFun h j)
  calc
    Fintype.card E ≤ Fintype.card ((j : B) → ↥(S j)) := Fintype.card_le_of_injective _ hh
    _ = ∏ j, (S j).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _j : B, d := Finset.prod_le_prod' fun j _ => hsize j
    _ = _ := by simp

end BCGrid
