import Submission.Interfaces

/-! Simultaneous specialization on finite grids and interpolation at distinct sites. -/

open Finset MvPolynomial
namespace Erdos571.Work

private noncomputable def sitePolyEquiv (U Z : Type) :
    MvPolynomial (U ⊕ Z) BaseField ≃ₐ[BaseField] MvPolynomial Z (MvPolynomial U BaseField) :=
  (renameEquiv BaseField (Equiv.sumComm U Z)).trans (sumAlgEquiv BaseField Z U)

private theorem eval_sitePoly {U Z K : Type} [Field K] [Algebra BaseField K]
    (c : U → K) (z : Z → K) (p : MvPolynomial (U ⊕ Z) BaseField) :
    eval z (MvPolynomial.map (aeval c).toRingHom (sitePolyEquiv U Z p)) =
      aeval (Sum.elim c z) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [sitePolyEquiv]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    cases v <;> simp [sitePolyEquiv]

private theorem exists_on_mapped_grid {V R K : Type} [Finite V] [CommSemiring R] [Field K]
    (p : MvPolynomial V R) (f : R →+* K) (hp : MvPolynomial.map f p ≠ 0)
    (S : V → Finset K) (hd : ∀ j, p.totalDegree < (S j).card) :
    ∃ x : V → K, (∀ j, x j ∈ S j) ∧ eval x (MvPolynomial.map f p) ≠ 0 := by
  classical
  by_contra! heval
  have hmap : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
    Finset.sup_mono (support_map_subset f p)
  exact hp (eq_zero_of_eval_zero_at_prod_finset _ S
    (fun j => ((degreeOf_le_totalDegree _ j).trans hmap).trans_lt (hd j)) heval)

private theorem disjoint_grid_blocks {V K : Type} [Fintype V] (A : Finset K) (n : ℕ)
    (hn : Fintype.card V * n ≤ A.card) :
    ∃ S : V → Finset K, (∀ j, (S j).card = n) ∧
      ∀ z : V → K, (∀ j, z j ∈ S j) → (∀ j, z j ∈ A) ∧ Function.Injective z := by
  classical
  obtain ⟨e⟩ : Nonempty ((V × Fin n) ↪ A) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let b (j : V) : Fin n ↪ K :=
    ⟨fun t => (e (j, t)).val, fun t u h => congrArg Prod.snd (e.injective (Subtype.ext h))⟩
  refine ⟨fun j => univ.map (b j), by simp, ?_⟩
  intro z hz
  have ex (j : V) : ∃ t : Fin n, (e (j, t)).val = z j := by
    obtain ⟨t, _, ht⟩ := mem_map.mp (hz j)
    exact ⟨t, ht⟩
  choose t ht using ex
  refine ⟨fun j => ht j ▸ (e (j, t j)).property, ?_⟩
  intro j k hjk
  exact congrArg Prod.fst (e.injective (Subtype.ext ((ht j).trans (hjk.trans (ht k).symm))))

/-- Choose one nonzero site-monomial coefficient from each polynomial. A single
nonzero evaluation of their product works for the whole family; disjoint site
blocks then make the grid tests injective. -/
theorem grid : GridLaw := by
  classical
  intro I U Z _ _ _ P hP
  let Q (i : I) := sitePolyEquiv U Z (P i)
  have hQ (i : I) : Q i ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr (hP i)
  choose d hd using fun i => support_nonempty.mpr (hQ i)
  let g : MvPolynomial U BaseField := ∏ i, (Q i).coeff (d i)
  have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ => mem_support_iff.mp (hd i)
  let n := univ.sup (fun i : I => (Q i).totalDegree) + 1
  refine ⟨max (g.totalDegree + 1) (Fintype.card Z * n), ?_⟩
  intro K _ _ _ hK
  have hgK : MvPolynomial.map (algebraMap BaseField K) g ≠ 0 := by
    intro hz
    exact hg (MvPolynomial.map_injective _ (algebraMap BaseField K).injective
      (hz.trans (map_zero _).symm))
  have hdegK : g.totalDegree + 1 ≤ Fintype.card K := (le_max_left _ _).trans hK
  obtain ⟨c, _, hc⟩ := exists_on_mapped_grid g _ hgK (fun _ => univ)
    (fun _ => by simpa using hdegK)
  have hc' : aeval c g ≠ 0 := by simpa only [aeval_def, eval_map] using hc
  change aeval c (∏ i, (Q i).coeff (d i)) ≠ 0 at hc'
  rw [map_prod] at hc'
  let f := (aeval c : MvPolynomial U BaseField →ₐ[BaseField] K).toRingHom
  have hspec (i : I) : MvPolynomial.map f (Q i) ≠ 0 := by
    intro hz
    apply prod_ne_zero_iff.mp hc' i (mem_univ i)
    change f ((Q i).coeff (d i)) = 0
    rw [← coeff_map, hz, coeff_zero]
  refine ⟨c, ?_⟩
  intro i A hA
  obtain ⟨S, hS, hblock⟩ := disjoint_grid_blocks (V := Z) A n ((le_max_right _ _).trans hA)
  have hdeg : (Q i).totalDegree < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (Q i).totalDegree) (mem_univ i))
  obtain ⟨z, hz, hne⟩ :=
    exists_on_mapped_grid (Q i) f (hspec i) S (fun j => (hS j).symm ▸ hdeg)
  obtain ⟨hzA, hzinj⟩ := hblock z hz
  exact ⟨⟨z, hzinj⟩, hzA, fun h => hne ((eval_sitePoly c z (P i)).trans h)⟩

/-- Each product `L i` is one at `x i` and zero at all the other sites. -/
private theorem interpolation_poly {A I K : Type} [Fintype I] [Field K]
    (x : I ↪ (A → K)) (y : I → K) :
    ∃ p : MvPolynomial A K, p.totalDegree ≤ Fintype.card I ∧ ∀ j, eval (x j) p = y j := by
  classical
  have sep (i j : I) : ∃ r : MvPolynomial A K, r.totalDegree ≤ 1 ∧
      eval (x i) r = 1 ∧ (i ≠ j → eval (x j) r = 0) := by
    by_cases h : i = j
    · exact ⟨1, by simp, map_one _, fun hn => (hn h).elim⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (x.injective.ne h)
    have hdiff : x i a - x j a ≠ 0 := sub_ne_zero.mpr ha
    refine ⟨(X a - C (x j a)) * C ((x i a - x j a)⁻¹), ?_, ?_, ?_⟩
    · apply (totalDegree_mul _ _).trans
      simp only [totalDegree_C, add_zero]
      simpa using totalDegree_sub_C_le (X a) (x j a)
    · simp [hdiff]
    · intro _; simp
  choose f hfd hfi hfj using sep
  let L (i : I) := ∏ j, f i j
  have hLd (i : I) : (L i).totalDegree ≤ Fintype.card I := calc
    _ ≤ ∑ j, (f i j).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _j : I, 1 := sum_le_sum fun j _ => hfd i j
    _ = _ := by simp
  have hLv (i j : I) : eval (x j) (L i) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j; simp [L, hfi]
    · simp only [L, map_prod, if_neg hij]
      exact prod_eq_zero (mem_univ j) (hfj i j hij)
  refine ⟨∑ i, L i * C (y i), ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    simpa using hLd i
  · intro j
    simp [hLv, ite_mul]

open Classical in
/-- Reindex the evaluation sum by the exponent box, padding with zero coefficients. -/
private theorem bounded_expansion {A K : Type} [Fintype A] [Field K] {m : ℕ}
    (p : MvPolynomial A K) (hp : p.totalDegree ≤ m) :
    ∃ u : (A → Fin (m+1)) → K, ∀ x : A → K,
      ∑ t, (∏ j, x j ^ (t j).val) * u t = eval x p := by
  classical
  let e : (A → Fin (m+1)) ↪ (A →₀ ℕ) :=
    ⟨fun t => Finsupp.equivFunOnFinite.symm (fun j => (t j).val), by
      intro t u h
      funext j
      exact Fin.ext (DFunLike.congr_fun h j)⟩
  have hsub : p.support ⊆ univ.map e := by
    intro d hd
    let t (j : A) : Fin (m+1) := ⟨d j, Nat.lt_succ_of_le
      ((monomial_le_degreeOf j hd).trans ((degreeOf_le_totalDegree p j).trans hp))⟩
    exact mem_map.mpr ⟨t, mem_univ _, by ext j; rfl⟩
  refine ⟨fun t => p.coeff (e t), ?_⟩
  intro x
  rw [eval_eq']
  calc
    _ = ∑ d ∈ univ.map e, p.coeff d * ∏ j, x j ^ d j := by
      rw [sum_map]
      exact sum_congr rfl (fun t _ => mul_comm _ _)
    _ = _ := by
      symm
      exact sum_subset hsub fun d _ hd => by rw [notMem_support_iff.mp hd, zero_mul]

/-- At most `m` distinct sites can be prescribed arbitrary values using the
monomials whose individual exponents belong to `Fin (m+1)`. -/
theorem interpolation : InterpLaw := by
  classical
  intro A I _ _ K _ m hm x y
  obtain ⟨p, hdeg, hval⟩ := interpolation_poly x y
  obtain ⟨u, hu⟩ := bounded_expansion p (hdeg.trans hm)
  refine ⟨u, ?_⟩
  funext i
  exact (hu (x i)).trans (hval i)

end Erdos571.Work
