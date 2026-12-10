import FormalConjecturesUtil

/-!
# A distinct-coordinate grid obstruction

For `P` in two blocks of variables, `guard P` is one coefficient of the polynomial
in the second block, still a polynomial over the base ring in the first block. A
nonzero evaluation of this guard preserves formal nonvanishing under specialization.

The grid bound uses the combinatorial Nullstellensatz on *disjoint* coordinate sets:
for a top-degree monomial of exponents `t i` it suffices to allocate `t i + 1` distinct
values to coordinate `i`. Thus `totalDegree + s` available values already suffice.
-/

namespace Erdos571.LowerGrid

open MvPolynomial
open Finset (univ)
open scoped BigOperators

noncomputable section

section Specialization

variable {ι τ k K : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]

/-- Collect terms in the second block of variables, retaining the first block in the
coefficient ring. -/
def copyExpansion (ι τ k : Type*) [CommSemiring k] :
    MvPolynomial (ι ⊕ τ) k ≃ₐ[k] MvPolynomial τ (MvPolynomial ι k) :=
  (renameEquiv k (Equiv.sumComm ι τ)).trans (sumAlgEquiv k τ ι)

/-- Coefficient of `X^m` in the second block, before specializing the first block. -/
def copyCoeff (P : MvPolynomial (ι ⊕ τ) k) (m : τ →₀ ℕ) : MvPolynomial ι k :=
  (copyExpansion ι τ k P).coeff m

/-- The two-block coefficients are precisely the original coefficients with joined exponents. -/
theorem coeff_copyCoeff (P : MvPolynomial (ι ⊕ τ) k) (m : τ →₀ ℕ) (n : ι →₀ ℕ) :
    (copyCoeff P m).coeff n = P.coeff (n.sumElim m) := by
  change (AddMonoidAlgebra.domCongr k k Finsupp.sumFinsuppAddEquivProdFinsupp
    (rename (Equiv.sumComm ι τ) P)).coeff (m, n) = _
  rw [AddMonoidAlgebra.coeff_domCongr]
  change (rename Sum.swap P).coeff (m.sumElim n) = _
  rw [← Finsupp.mapDomain_swap_sumElim n m]
  exact coeff_rename_mapDomain _ (Equiv.sumComm ι τ).injective _ _

private theorem degree_pair_le {P : MvPolynomial (ι ⊕ τ) k} {m : τ →₀ ℕ} {n : ι →₀ ℕ}
    (hmn : (copyCoeff P m).coeff n ≠ 0) : n.degree + m.degree ≤ P.totalDegree := by
  rw [coeff_copyCoeff] at hmn
  have h : (n.sumElim m).degree ≤ P.totalDegree := le_totalDegree (mem_support_iff.mpr hmn)
  simpa only [Finsupp.sumElim_eq_add, map_add, Finsupp.degree_mapDomain] using h

/-- Taking a coefficient in the second block cannot increase total degree. -/
theorem totalDegree_copyCoeff_le (P : MvPolynomial (ι ⊕ τ) k) (m : τ →₀ ℕ) :
    (copyCoeff P m).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro n hn
  exact (Nat.le_add_right n.degree m.degree).trans (degree_pair_le (mem_support_iff.mp hn))

/-- Evaluate the first block in a `k`-algebra, leaving the second block as indeterminates. -/
def specialize (c : ι → K) : MvPolynomial (ι ⊕ τ) k →ₐ[k] MvPolynomial τ K :=
  (mapAlgHom (aeval c)).comp (copyExpansion ι τ k).toAlgHom

theorem coeff_specialize (c : ι → K) (P : MvPolynomial (ι ⊕ τ) k) (m : τ →₀ ℕ) :
    (specialize c P).coeff m = aeval c (copyCoeff P m) :=
  coeff_map (aeval c).toRingHom _ _

/-- Exact nonvanishing test; a single surviving coefficient suffices. -/
theorem specialize_ne_zero_iff (c : ι → K) (P : MvPolynomial (ι ⊕ τ) k) :
    specialize c P ≠ 0 ↔ ∃ m, aeval c (copyCoeff P m) ≠ 0 := by
  rw [MvPolynomial.ne_zero_iff]
  simp only [coeff_specialize]

/-- Total degree in the remaining variables is bounded by the original degree over `k`. -/
theorem totalDegree_specialize_le (c : ι → K) (P : MvPolynomial (ι ⊕ τ) k) :
    (specialize c P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hc : copyCoeff P m ≠ 0 := by
    intro h
    exact mem_support_iff.mp hm (by rw [coeff_specialize, h, map_zero])
  obtain ⟨n, hn⟩ := MvPolynomial.ne_zero_iff.mp hc
  exact (Nat.le_add_left m.degree n.degree).trans (degree_pair_le hn)

@[simp] theorem specialize_C (c : ι → K) (r : k) :
    specialize (τ := τ) c (C r) = C (algebraMap k K r) := (specialize c).commutes r

@[simp] theorem specialize_X_inl (c : ι → K) (i : ι) :
    specialize (k := k) (τ := τ) c (X (Sum.inl i)) = C (c i) := by
  simp [specialize, copyExpansion]

@[simp] theorem specialize_X_inr (c : ι → K) (i : τ) :
    specialize (k := k) c (X (Sum.inr i)) = X i := by
  simp [specialize, copyExpansion]

/-- Evaluation after specialization is evaluation of the original relation over the extension. -/
theorem eval_specialize (c : ι → K) (P : MvPolynomial (ι ⊕ τ) k) (u : τ → K) :
    eval u (specialize c P) = aeval (Sum.elim c u) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private def guardIndex (P : MvPolynomial (ι ⊕ τ) k) : τ →₀ ℕ := by
  classical exact if H : (copyExpansion ι τ k P).support.Nonempty then H.choose else 0

/-- A specialization guard over the *base* ring, chosen once from `P` independently of
any extension or point. For a nonzero `P` it is a nonzero polynomial. -/
def guard (P : MvPolynomial (ι ⊕ τ) k) : MvPolynomial ι k := copyCoeff P (guardIndex P)

theorem guard_ne_zero {P : MvPolynomial (ι ⊕ τ) k} (hP : P ≠ 0) : guard P ≠ 0 := by
  classical
  have h : (copyExpansion ι τ k P).support.Nonempty := support_nonempty.mpr (by simpa using hP)
  simpa only [guard, guardIndex, dif_pos h, copyCoeff] using mem_support_iff.mp h.choose_spec

theorem totalDegree_guard_le (P : MvPolynomial (ι ⊕ τ) k) : (guard P).totalDegree ≤ P.totalDegree :=
  totalDegree_copyCoeff_le _ _

theorem specialize_ne_zero_of_guard {c : ι → K} {P : MvPolynomial (ι ⊕ τ) k}
    (hc : aeval c (guard P) ≠ 0) : specialize c P ≠ 0 :=
  (specialize_ne_zero_iff c P).mpr ⟨guardIndex P, hc⟩

/-- There is a single nonzero guard, of degree at most that of `P`, that works in
*every* scalar extension. No assertion that the guard is a nonzero function on a
particular small finite field is needed. -/
theorem exists_guard {P : MvPolynomial (ι ⊕ τ) k} (hP : P ≠ 0) :
    ∃ Δ : MvPolynomial ι k, Δ ≠ 0 ∧ Δ.totalDegree ≤ P.totalDegree ∧
      ∀ (L : Type*) [CommSemiring L] [Algebra k L] (c : ι → L),
        aeval c Δ ≠ 0 → specialize c P ≠ 0 :=
  ⟨guard P, guard_ne_zero hP, totalDegree_guard_le P, fun _ _ _ _ h ↦ specialize_ne_zero_of_guard h⟩

end Specialization

section DistinctGrid

variable {K : Type*} [CommRing K] [IsDomain K] {s : ℕ}

/-- A nonzero polynomial can be tested on injective tuples once the grid alphabet
has at least `totalDegree + s` elements. Choose disjoint sets of sizes `t i + 1`
for the coordinates of a top-degree monomial `t`, then apply Alon's theorem. -/
theorem exists_injective_eval_ne_zero (Q : MvPolynomial (Fin s) K) (S : Finset K)
    (hQ : Q ≠ 0) (hsize : Q.totalDegree + s ≤ S.card) :
    ∃ u : Fin s → K, (∀ i, u i ∈ S) ∧ Function.Injective u ∧ eval u Q ≠ 0 := by
  classical
  obtain ⟨t, ht, htop⟩ := Q.support.exists_mem_eq_sup (support_nonempty.mpr hQ) Finsupp.degree
  have hd : Q.totalDegree = t.degree := htop
  have hspace : Fintype.card ((i : Fin s) × Fin (t i + 1)) ≤ S.card := by
    simpa [Fintype.card_sigma, Finset.sum_add_distrib, hd, Finsupp.degree_eq_sum] using hsize
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hspace
  let T (i : Fin s) := univ.map ((Function.Embedding.sigmaMk i).trans e)
  obtain ⟨u, hu, hval⟩ := combinatorial_nullstellensatz_exists_eval_nonzero Q t
    (mem_support_iff.mp ht) hd T (fun i ↦ by simp [T])
  have hs (i : Fin s) : ∃ a : Fin (t i + 1), e ⟨i, a⟩ = u i := by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hu i)
    exact ⟨a, ha⟩
  choose a ha using hs
  refine ⟨u, fun i ↦ he ⟨⟨i, a i⟩, ha i⟩, ?_, hval⟩
  intro i j hij
  exact congrArg Sigma.fst (e.injective ((ha i).trans (hij.trans (ha j).symm)))

/-- Strict bound for an already-specialized polynomial. -/
theorem card_lt_of_injective_grid_vanishing (Q : MvPolynomial (Fin s) K) (S : Finset K)
    (hQ : Q ≠ 0) (hvan : ∀ u : Fin s → K, (∀ i, u i ∈ S) → Function.Injective u → eval u Q = 0) :
    S.card < Q.totalDegree + s := by
  by_contra! hsize
  obtain ⟨u, hu, hi, hn⟩ := exists_injective_eval_ne_zero Q S hQ hsize
  exact hn (hvan u hu hi)

variable {ι k : Type*} [CommSemiring k] [Algebra k K]

/-- Grid obstruction for a relation over a base ring, assuming that the specialized
polynomial is nonzero. The degree on the right is that of the original relation. -/
theorem card_lt_of_specialize_ne_zero (c : ι → K) (P : MvPolynomial (ι ⊕ Fin s) k)
    (S : Finset K) (hP : specialize c P ≠ 0)
    (hvan : ∀ u : Fin s → K, (∀ i, u i ∈ S) → Function.Injective u →
      aeval (Sum.elim c u) P = 0) : S.card < P.totalDegree + s := by
  apply lt_of_lt_of_le _ (Nat.add_le_add_right (totalDegree_specialize_le c P) s)
  exact card_lt_of_injective_grid_vanishing _ S hP
    (fun u hu hi ↦ (eval_specialize c P u).trans (hvan u hu hi))

/-- The guarded distinct-tuple bound, uniform in the extension and the first-block point. -/
theorem card_le_of_vanishes_on_distinct (c : ι → K) (P : MvPolynomial (ι ⊕ Fin s) k)
    (S : Finset K) (hc : aeval c (guard P) ≠ 0)
    (hvan : ∀ u : Fin s → K, (∀ i, u i ∈ S) → Function.Injective u →
      aeval (Sum.elim c u) P = 0) : S.card ≤ P.totalDegree + (s - 1) := by
  have h := card_lt_of_specialize_ne_zero c P S (specialize_ne_zero_of_guard hc) hvan
  omega

end DistinctGrid

section Coordinates

variable {A : Type*} {b h : ℕ}

/-- The alphabet actually used in the `j`th coordinate of the vertex labels. -/
def coordValues (X : Fin h → Fin b → A) (j : Fin b) : Finset A := by
  classical exact univ.image (fun i ↦ X i j)

theorem mem_coordValues {X : Fin h → Fin b → A} {j : Fin b} {v : A} :
    v ∈ coordValues X j ↔ ∃ i, X i j = v := by
  classical simp [coordValues]

/-- Distinct labels give an injection into the product of their coordinate images.
No structure or finiteness of the ambient label alphabet is required. -/
theorem card_le_prod_coordValues (X : Fin h → Fin b → A) (hX : Function.Injective X) :
    h ≤ ∏ j, (coordValues X j).card := by
  classical
  let f : Fin h → (j : Fin b) → coordValues X j :=
    fun i j ↦ ⟨X i j, mem_coordValues.mpr ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i i' he ↦
    hX (funext fun j ↦ congrArg Subtype.val (congrFun he j))
  simpa using Fintype.card_le_of_injective f hf

/-- The integer (root-free) form of the large-coordinate bound. -/
theorem exists_large_coord (X : Fin h → Fin b → A) (hX : Function.Injective X) (hb : 0 < b) :
    ∃ j, h ≤ (coordValues X j).card ^ b := by
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun j ↦ (coordValues X j).card)
    ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  refine ⟨j, (card_le_prod_coordValues X hX).trans ?_⟩
  calc
    _ ≤ ∏ _ : Fin b, (coordValues X j).card := Finset.prod_le_prod' hj
    _ = (coordValues X j).card ^ b := by simp

/-- Some coordinate uses at least the real `b`th root of `h` distinct values. The
positive-dimension hypothesis is necessary for there to be a coordinate to choose. -/
theorem exists_large_coord_rpow (X : Fin h → Fin b → A) (hX : Function.Injective X)
    (hb : 0 < b) : ∃ j, (h : ℝ) ^ (1 / (b : ℝ)) ≤ ((coordValues X j).card : ℝ) := by
  obtain ⟨j, hj⟩ := exists_large_coord X hX hb
  refine ⟨j, ?_⟩
  rw [one_div, Real.rpow_inv_le_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hb), Real.rpow_natCast]
  exact_mod_cast hj

/-- A tuple of distinct coordinate values can be lifted to *distinct copy indices*.
There is no need for the coordinate projection itself to be injective. -/
theorem lift_coord_tuple {I : Type*} (X : Fin h → Fin b → A) (j : Fin b) (u : I → A)
    (hu : ∀ i, u i ∈ coordValues X j) (hi : Function.Injective u) :
    ∃ e : I ↪ Fin h, (fun i ↦ X (e i) j) = u := by
  choose g hg using fun i ↦ mem_coordValues.mp (hu i)
  refine ⟨⟨g, ?_⟩, funext hg⟩
  intro i i' he
  exact hi ((hg i).symm.trans ((congrArg (fun t ↦ X t j) he).trans (hg i')))

end Coordinates

/-- Combined obstruction. If the relation for each coordinate vanishes for every
injection of the `s` indices into the copies, the number of distinct vertex labels is
bounded solely by the base-ring relation degrees and the number of coordinates. -/
theorem copies_le_of_vanishing_relations {ι k K : Type*} [CommSemiring k] [CommRing K]
    [IsDomain K] [Algebra k K] {b h s : ℕ} (X : Fin h → Fin b → K) (hX : Function.Injective X)
    (c : ι → K) (P : Fin b → MvPolynomial (ι ⊕ Fin s) k)
    (hc : ∀ j, aeval c (guard (P j)) ≠ 0)
    (hvan : ∀ (j : Fin b) (e : Fin s ↪ Fin h),
      aeval (Sum.elim c (fun i ↦ X (e i) j)) (P j) = 0) :
    h ≤ ∏ j, ((P j).totalDegree + (s - 1)) := by
  apply (card_le_prod_coordValues X hX).trans
  apply Finset.prod_le_prod'
  intro j _
  apply card_le_of_vanishes_on_distinct c (P j) (coordValues X j) (hc j)
  intro u hu hi
  obtain ⟨e, rfl⟩ := lift_coord_tuple X j u hu hi
  exact hvan j e

end

end Erdos571.LowerGrid
