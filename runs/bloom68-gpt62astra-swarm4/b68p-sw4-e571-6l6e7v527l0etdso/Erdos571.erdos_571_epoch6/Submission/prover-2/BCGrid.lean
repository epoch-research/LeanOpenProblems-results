import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Finite-field encodings and polynomial grids

`exists_code_injective` separates tuples by a single base-field parameter.
`exists_aeval_ne_zero` and `exists_injective_eval_ne_zero_on_grid` find points off
a polynomial's zero set. For a polynomial in two blocks of variables,
`exists_stabilizer` gives a uniform condition preserving nonvanishing after
specializing the first block.
-/

namespace Erdos571.Lower

noncomputable section

universe u v w t

/-- The product over ordered pairs of distinct indices. It is nonzero exactly when
all values of `z` are distinct. -/
private def pairProd {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R) : R :=
  ∏ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, (z ij.1 - z ij.2)

private theorem pairProd_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (z : Fin n → R) : pairProd z ≠ 0 ↔ Function.Injective z := by
  rw [pairProd, Finset.prod_ne_zero_iff]
  constructor
  · intro h i j hij
    by_contra hne
    exact h (i, j) (by simp [hne]) (sub_eq_zero.mpr hij)
  · intro h ij hij
    exact sub_ne_zero.mpr (h.ne <| (Finset.mem_offDiag.mp hij).2.2)

private theorem map_pairProd {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (z : Fin n → R) : φ (pairProd z) = pairProd (fun i ↦ φ (z i)) := by
  simp [pairProd]

private theorem card_pairs_le (n : ℕ) : (Finset.univ : Finset (Fin n)).offDiag.card ≤ n * n := by
  simp

section Encoding

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- Evaluate the coordinates of `x`, taken in increasing order as coefficients,
at the image of the base-field element `c`. -/
def code {d : ℕ} (c : K) (x : Fin d → L) : L :=
  ∑ i, x i * (algebraMap K L c) ^ i.val

/-- A single base-field parameter separates any given `m` distinct `d`-tuples,
provided the base field has more than `m * m * d` elements. -/
theorem exists_code_injective [Fintype K] {m d : ℕ} (x : Fin m → Fin d → L)
    (hx : Function.Injective x) (hcard : m * m * d < Fintype.card K) :
    ∃ c : K, Function.Injective (fun j ↦ code c (x j)) := by
  classical
  let z : Fin m → Polynomial L := fun j ↦ Polynomial.ofFn d (x j)
  have hz : pairProd z ≠ 0 := (pairProd_ne_zero_iff z).mpr ((Polynomial.injective_ofFn d).comp hx)
  have hdeg (i : Fin m) : (z i).natDegree ≤ d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    exact fun _ hn ↦ Polynomial.ofFn_coeff_eq_zero_of_ge _ hn.le
  have hprod : (pairProd z).natDegree ≤ m * m * d := by
    let s := (Finset.univ : Finset (Fin m)).offDiag
    calc
      (pairProd z).natDegree ≤ ∑ ij ∈ s, (z ij.1 - z ij.2).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _ ∈ s, d := Finset.sum_le_sum fun ij _ ↦
        (Polynomial.natDegree_sub_le ..).trans (max_le (hdeg _) (hdeg _))
      _ = s.card * d := by simp
      _ ≤ m * m * d := Nat.mul_le_mul_right _ (card_pairs_le _)
  -- A nonzero product cannot vanish on the whole embedded copy of `K`.
  obtain ⟨c, hc⟩ : ∃ c : K, (pairProd z).eval (algebraMap K L c) ≠ 0 := by
    by_contra! heval
    exact hz (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (algebraMap K L).injective heval (hprod.trans_lt hcard))
  change Polynomial.evalRingHom (algebraMap K L c) (pairProd z) ≠ 0 at hc
  rw [map_pairProd, pairProd_ne_zero_iff] at hc
  refine ⟨c, ?_⟩
  simpa only [z, Polynomial.coe_evalRingHom, Polynomial.ofFn_eq_sum_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial, code] using hc

end Encoding

section Grids

open MvPolynomial

/-- A polynomial of degree strictly smaller than the size of a uniform grid
cannot vanish everywhere on that grid unless it is the zero polynomial. -/
theorem exists_eval_ne_zero_on_grid {W R : Type*} [Finite W] [CommRing R] [IsDomain R]
    (f : MvPolynomial W R) (hf : f ≠ 0) (S : Finset R) (hS : f.totalDegree < S.card) :
    ∃ y : W → R, (∀ i, y i ∈ S) ∧ eval y f ≠ 0 := by
  by_contra! h
  exact hf (eq_zero_of_eval_zero_at_prod_finset f (fun _ ↦ S)
    (fun i ↦ (degreeOf_le_totalDegree f i).trans_lt hS) h)

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {W : Type w} [Finite W]

/-- The grid can lie in an extension of the field of coefficients. -/
theorem exists_aeval_ne_zero_on_grid (P : MvPolynomial W K) (hP : P ≠ 0) (S : Finset L)
    (hS : P.totalDegree < S.card) : ∃ y : W → L, (∀ i, y i ∈ S) ∧ aeval y P ≠ 0 := by
  let φ := algebraMap K L
  have hn : map φ P ≠ 0 := fun h ↦ hP (map_injective φ φ.injective (h.trans (map_zero _).symm))
  have hd : (map φ P).totalDegree ≤ P.totalDegree :=
    Finset.sup_mono (support_map_subset φ P)
  obtain ⟨y, hy, h⟩ := exists_eval_ne_zero_on_grid _ hn S (hd.trans_lt hS)
  exact ⟨y, hy, by simpa only [eval_map, aeval_def, φ] using h⟩

/-- Nonvanishing over a finite extension field whose cardinality exceeds the degree. -/
theorem exists_aeval_ne_zero [Fintype L] (P : MvPolynomial W K) (hP : P ≠ 0)
    (hcard : P.totalDegree < Fintype.card L) : ∃ y : W → L, aeval y P ≠ 0 := by
  obtain ⟨y, _, hy⟩ := exists_aeval_ne_zero_on_grid P hP (Finset.univ : Finset L) (by simpa)
  exact ⟨y, hy⟩

/-- Cardinal version, also allowing an infinite extension field. -/
theorem exists_aeval_ne_zero_of_lt_card (P : MvPolynomial W K) (hP : P ≠ 0)
    (hcard : (P.totalDegree : Cardinal) < Cardinal.mk L) : ∃ y : W → L, aeval y P ≠ 0 := by
  obtain ⟨S, hS⟩ := Cardinal.exists_finset_le_card L (P.totalDegree + 1) (by simpa using hcard)
  obtain ⟨y, _, hy⟩ := exists_aeval_ne_zero_on_grid P hP S hS
  exact ⟨y, hy⟩

/-- A nonzero polynomial has a nonvanishing point with pairwise distinct coordinates
in `S` as soon as `S.card > f.totalDegree + p ^ 2`. -/
theorem exists_injective_eval_ne_zero_on_grid {R : Type*} [CommRing R] [IsDomain R] {p : ℕ}
    (f : MvPolynomial (Fin p) R) (hf : f ≠ 0) (S : Finset R)
    (hS : f.totalDegree + p ^ 2 < S.card) :
    ∃ y : Fin p → R, Function.Injective y ∧ (∀ i, y i ∈ S) ∧ eval y f ≠ 0 := by
  let D := pairProd (X : Fin p → MvPolynomial (Fin p) R)
  have hD : D ≠ 0 := (pairProd_ne_zero_iff _).mpr X_injective
  have hdeg : D.totalDegree ≤ p ^ 2 := by
    let s := (Finset.univ : Finset (Fin p)).offDiag
    calc
      D.totalDegree ≤ ∑ ij ∈ s, (X ij.1 - X ij.2 : MvPolynomial (Fin p) R).totalDegree :=
        totalDegree_finsetProd _ _
      _ ≤ ∑ _ ∈ s, 1 := Finset.sum_le_sum fun ij _ ↦ (totalDegree_sub _ _).trans (by simp)
      _ ≤ p ^ 2 := by simp [pow_two, s]
  obtain ⟨y, hyS, hy⟩ := exists_eval_ne_zero_on_grid (f * D) (mul_ne_zero hf hD) S
    ((totalDegree_mul f D).trans_lt ((Nat.add_le_add_left hdeg _).trans_lt hS))
  rw [map_mul, mul_ne_zero_iff] at hy
  refine ⟨y, (pairProd_ne_zero_iff _).mp ?_, hyS, hy.1⟩
  simpa only [D, map_pairProd, eval_X] using hy.2

end Grids

section Specialization

open MvPolynomial

variable {K : Type u} {L : Type t} [Field K] [Field L] [Algebra K L]
variable {U : Type v} {V : Type w}

/-- Substitute `c` for the left variables, leaving the right variables indeterminate. -/
def specializeLeft (c : U → L) : MvPolynomial (U ⊕ V) K →ₐ[K] MvPolynomial V L :=
  aeval (Sum.elim (fun i ↦ C (c i)) X)

/-- Specializing and then evaluating is the same as evaluating both blocks at once. -/
theorem eval_specializeLeft (c : U → L) (y : V → L) (P : MvPolynomial (U ⊕ V) K) :
    eval y (specializeLeft c P) = aeval (Sum.elim c y) P := by
  have h : ((aeval y : MvPolynomial V L →ₐ[L] L).restrictScalars K).comp (specializeLeft c) =
      aeval (Sum.elim c y) := by
    ext i : 1
    cases i <;> simp [specializeLeft]
  exact AlgHom.congr_fun h P

/-- Substitution of field elements for some variables does not increase total degree. -/
theorem totalDegree_specializeLeft_le (c : U → L) (P : MvPolynomial (U ⊕ V) K) :
    (specializeLeft c P).totalDegree ≤ P.totalDegree := by
  let g : U ⊕ V → MvPolynomial V L := Sum.elim (fun i ↦ C (c i)) X
  have hg (i : U ⊕ V) : (g i).totalDegree ≤ 1 := by cases i <;> simp [g]
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  change (aeval g (monomial m (P.coeff m))).totalDegree ≤ _
  rw [aeval_monomial, MvPolynomial.algebraMap_apply, Finsupp.prod]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ m.support, (g i ^ m i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ ↦ (totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left (m i) (hg i))
    _ ≤ P.totalDegree := le_totalDegree hm

/-- A single nonzero coefficient polynomial `Q` controls specialization over every
extension: if `Q` survives, the specialization of `P` is a nonzero polynomial of
no larger total degree, with the indicated evaluation identity. Neither block of
variables needs to be finite. -/
theorem exists_stabilizer (P : MvPolynomial (U ⊕ V) K) (hP : P ≠ 0) :
    ∃ Q : MvPolynomial U K, Q ≠ 0 ∧
      ∀ (L : Type t) [Field L] [Algebra K L] (c : U → L), aeval c Q ≠ 0 →
        specializeLeft c P ≠ 0 ∧ (specializeLeft c P).totalDegree ≤ P.totalDegree ∧
          ∀ y : V → L, eval y (specializeLeft c P) = aeval (Sum.elim c y) P := by
  let e : MvPolynomial (U ⊕ V) K ≃ₐ[K] MvPolynomial V (MvPolynomial U K) :=
    (renameEquiv K (Equiv.sumComm U V)).trans (sumAlgEquiv K V U)
  have hn : e P ≠ 0 := fun h ↦ hP (e.injective (h.trans e.map_zero.symm))
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hn
  refine ⟨(e P).coeff m, hm, ?_⟩
  intro L _ _ c hc
  have he : specializeLeft (K := K) (V := V) c = (mapAlgHom (aeval c)).comp e.toAlgHom := by
    ext i : 1
    cases i <;> simp [specializeLeft, e]
  refine ⟨fun h ↦ hc ?_, totalDegree_specializeLeft_le c P, fun y ↦ eval_specializeLeft c y P⟩
  simpa [he, coeff_map] using congrArg (coeff m) h

end Specialization

end

end Erdos571.Lower
