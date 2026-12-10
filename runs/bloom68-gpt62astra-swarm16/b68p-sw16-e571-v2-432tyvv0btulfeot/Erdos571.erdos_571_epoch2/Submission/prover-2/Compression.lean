import Submission.BoundedGeneric
import Submission.Separators
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Compression of the coefficient and selected-coordinate tuple

For each choice of rows, columns, selectors, and separating parameter, the tuple in
`compression` is in the image of one polynomial map. Its variables are the point coordinates,
the coefficients outside the separating block, and a single inverse determinant. A polynomial
map with fewer variables than outputs has a nonzero annihilator, and the finite list of maps
lets us bound the degrees of these annihilators before choosing the extension field.
-/

namespace Erdos571.LB

/-- Indices of the coefficients: output coordinate, base-field parameter, power. -/
abbrev Coeff (a : ℕ) (F : Type*) (m : ℕ) := Fin a × F × Fin m

/-- Input to the forms: the whole first point followed by the tail of the second point. -/
def input {K : Type*} {a s : ℕ} (x y : Fin (a + s) → K) : Fin (a + s + s) → K :=
  Fin.append x (fun j : Fin s ↦ y (Fin.natAdd a j))

/-- One output of the polynomial map defined by the coefficient array. -/
noncomputable def form {a s m : ℕ} {F K : Type*} [Field F] [Fintype F] [CommRing K]
    [Algebra F K] (c : Coeff a F m → K) (v : Fin (a + s + s) → K) (j : Fin a) : K :=
  ∑ t : F, ∑ k : Fin m, c (j, t, k) * (separatorEval (algebraMap F K t) v) ^ k.val

/-- The head of the second point is prescribed by the input and the coefficient array. -/
def relation {a s m : ℕ} {F K : Type*} [Field F] [Fintype F] [CommRing K] [Algebra F K]
    (c : Coeff a F m → K) (x y : Fin (a + s) → K) : Prop :=
  ∀ j : Fin a, y (Fin.castAdd s j) = form (s := s) c (input (a := a) (s := s) x y) j

open MvPolynomial

/-- More polynomial outputs than input variables give a relation over the base itself. -/
private theorem exists_annihilator {F σ τ : Type} [Field F] [Fintype σ] [Fintype τ]
    (g : τ → MvPolynomial σ F) (h : Fintype.card σ < Fintype.card τ) :
    ∃ p : MvPolynomial τ F, p ≠ 0 ∧ aeval g p = 0 := by
  classical
  by_contra hnone
  have hi : AlgebraicIndependent F g := algebraicIndependent_iff.mpr fun p hp ↦ by
    by_contra hp'
    exact hnone ⟨p, hp', hp⟩
  have hle := hi.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype, Cardinal.mk_fintype]
    at hle
  exact h.not_ge (by exact_mod_cast hle)

/-- One degree bound works for all specializations of all the maps in a finite family, even
when the type of input variables depends on the member of the family. -/
private theorem finite_image_bound {F τ I : Type} [Field F] [Fintype I] [Fintype τ]
    {σ : I → Type} [∀ d, Fintype (σ d)] (g : (d : I) → τ → MvPolynomial (σ d) F)
    (h : ∀ d, Fintype.card (σ d) < Fintype.card τ) :
    ∃ D : ℕ, ∀ {K : Type} [Field K] [Algebra F K] (d : I) (z : σ d → K),
      ¬ GenericUpTo F D (fun i ↦ aeval z (g d i)) := by
  classical
  choose p hp hzero using fun d ↦ exists_annihilator (g d) (h d)
  refine ⟨Finset.univ.sup (fun d ↦ (p d).totalDegree), ?_⟩
  intro K _ _ d z hgood
  apply hgood (p d) (hp d) (Finset.le_sup (f := fun d ↦ (p d).totalDegree) (Finset.mem_univ d))
  rw [← comp_aeval_apply, hzero, map_zero]

/-- The discrete data indexing one polynomial parametrization. -/
private structure Chart (F U : Type) (a s m l : ℕ) where
  t : F
  rows : Fin m → U
  cols : Fin m → U
  sel : Fin l → U
  coord : Fin l → Fin (a + s)

section Charts

variable {F U : Type} {a s m l : ℕ}

private noncomputable instance [Fintype F] [Fintype U] : Fintype (Chart F U a s m l) := by
  classical
  exact Fintype.ofSurjective
    (fun p : F × (Fin m → U) × (Fin m → U) × (Fin l → U) × (Fin l → Fin (a + s)) ↦
      Chart.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun ⟨t, r, c, u, j⟩ ↦ ⟨(t, r, c, u, j), rfl⟩)

/-- Indices of the entries of `c` outside the block we recover. -/
private abbrev Chart.Other (d : Chart F U a s m l) := Coeff a {q : F // q ≠ d.t} m

/-- One extra variable (`Unit`) stands for the inverse determinant, common to all `a` systems. -/
private abbrev Chart.Vars (d : Chart F U a s m l) := d.Other ⊕ ((U × Fin (a + s)) ⊕ Unit)

private theorem Chart.card_vars_lt [Field F] [Fintype F] [Fintype U] [DecidableEq F]
    (d : Chart F U a s m l) (hc : Fintype.card U * (a + s) + 1 < a * m + l) :
    Fintype.card d.Vars < Fintype.card (Coeff a F m ⊕ Fin l) := by
  have hF : Fintype.card F = Fintype.card {q : F // q ≠ d.t} + 1 := by
    rw [Fintype.card_subtype_compl (fun q : F ↦ q = d.t), Fintype.card_subtype_eq]
    have := Fintype.card_pos (α := F)
    omega
  simp only [Chart.Vars, Chart.Other, Coeff, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_unit]
  rw [hF]
  exact (Nat.add_lt_add_left hc _).trans_eq (by ring)

private theorem map_input {R S : Type*} (f : R → S) (x y : Fin (a + s) → R)
    (i : Fin (a + s + s)) : f (input x y i) =
      input (a := a) (s := s) (fun j ↦ f (x j)) (fun j ↦ f (y j)) i := by
  cases i using Fin.addCases <;> simp [input]

variable [Field F]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]

/-- The `i`-th evaluation node for parameter `q`. -/
private noncomputable def Chart.node (d : Chart F U a s m l) (Y : U → Fin (a + s) → R)
    (q : F) (i : Fin m) : R :=
  separatorEval (algebraMap F R q) (input (a := a) (s := s) (Y (d.rows i)) (Y (d.cols i)))

private theorem Chart.map_node (d : Chart F U a s m l) (φ : R →ₐ[F] S)
    (Y : U → Fin (a + s) → R) (q : F) (i : Fin m) :
    φ (d.node Y q i) = d.node (fun u j ↦ φ (Y u j)) q i := by
  simp only [Chart.node, separatorEval, map_sum, map_mul, map_pow, map_input, AlgHom.commutes]

/-- Cramer numerators commute with specialization because they are determinants. -/
private theorem map_cramer (φ : R →ₐ[F] S) (v b : Fin m → R) (k : Fin m) :
    φ ((Matrix.vandermonde v).cramer b k) =
      (Matrix.vandermonde (fun i ↦ φ (v i))).cramer (fun i ↦ φ (b i)) k := by
  have he : (Matrix.vandermonde v).map φ = Matrix.vandermonde (fun i ↦ φ (v i)) := by
    ext i j
    simp
  rw [Matrix.cramer_apply, Matrix.cramer_apply, AlgHom.map_det, AlgHom.mapMatrix_apply,
    Matrix.map_updateCol, he]
  rfl

variable [Fintype F] [DecidableEq F]

/-- Subtract all blocks except that of `d.t` to get the right hand side of a Vandermonde system. -/
private noncomputable def Chart.rhs (d : Chart F U a s m l) (Y : U → Fin (a + s) → R)
    (o : d.Other → R) (j : Fin a) (i : Fin m) : R :=
  Y (d.cols i) (Fin.castAdd s j) -
    ∑ q : {b : F // b ≠ d.t}, ∑ k : Fin m, o (j, q, k) * d.node Y q i ^ k.val

private theorem Chart.map_rhs (d : Chart F U a s m l) (φ : R →ₐ[F] S)
    (Y : U → Fin (a + s) → R) (o : d.Other → R) (j : Fin a) (i : Fin m) :
    φ (d.rhs Y o j i) = d.rhs (fun u k ↦ φ (Y u k)) (fun b ↦ φ (o b)) j i := by
  simp only [Chart.rhs, map_sub, map_sum, map_mul, map_pow, Chart.map_node]

/-- Reconstruction using ring operations only; `δ` will specialize to the inverse determinant. -/
private noncomputable def Chart.decode (d : Chart F U a s m l) (Y : U → Fin (a + s) → R)
    (o : d.Other → R) (δ : R) : Coeff a F m ⊕ Fin l → R :=
  Sum.elim (fun ⟨j, q, k⟩ ↦ if h : q = d.t then
      δ * (Matrix.vandermonde (d.node Y d.t)).cramer (d.rhs Y o j) k
    else o (j, ⟨q, h⟩, k)) (fun i ↦ Y (d.sel i) (d.coord i))

private theorem Chart.map_decode (d : Chart F U a s m l) (φ : R →ₐ[F] S)
    (Y : U → Fin (a + s) → R) (o : d.Other → R) (δ : R) (x : Coeff a F m ⊕ Fin l) :
    φ (d.decode Y o δ x) = d.decode (fun u j ↦ φ (Y u j)) (fun b ↦ φ (o b)) (φ δ) x := by
  rcases x with ⟨j, q, k⟩ | i
  · by_cases h : q = d.t
    · simp only [Chart.decode, Sum.elim_inl, dif_pos h, map_mul, map_cramer, Chart.map_node,
        Chart.map_rhs]
    · simp only [Chart.decode, Sum.elim_inl, dif_neg h]
  · rfl

/-- The polynomial map associated with a chart: use indeterminates for every compressed input. -/
private noncomputable def Chart.polys (d : Chart F U a s m l) :
    Coeff a F m ⊕ Fin l → MvPolynomial d.Vars F :=
  d.decode (fun u j ↦ X (.inr (.inl (u, j)))) (fun b ↦ X (.inl b)) (X (.inr (.inr ())))

/-- At any solution on this chart, one specialization recovers *all* output coordinates. -/
private theorem Chart.specializes (d : Chart F U a s m l) {K : Type} [Field K] [Algebra F K]
    (Y : U → Fin (a + s) → K) (c : Coeff a F m → K)
    (hrel : ∀ i, relation (s := s) c (Y (d.rows i)) (Y (d.cols i)))
    (hsep : Function.Injective (d.node Y d.t)) :
    ∃ z : d.Vars → K, (fun x ↦ aeval z (d.polys x)) =
      Sum.elim c (fun i ↦ Y (d.sel i) (d.coord i)) := by
  let o : d.Other → K := fun b ↦ c (b.1, b.2.1.val, b.2.2)
  let V := Matrix.vandermonde (d.node Y d.t)
  have hsystem (j : Fin a) : V.mulVec (fun k ↦ c (j, d.t, k)) = d.rhs Y o j := by
    funext i
    rw [Chart.rhs, eq_sub_iff_add_eq, hrel i j, form, Fintype.sum_eq_add_sum_subtype_ne _ d.t]
    simp only [V, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Chart.node, o, mul_comm]
  let z : d.Vars → K := Sum.elim o (Sum.elim (fun p ↦ Y p.1 p.2) (fun _ ↦ V.det⁻¹))
  have hz (x) : aeval z (d.polys x) = d.decode Y o V.det⁻¹ x := by
    simp only [Chart.polys, Chart.map_decode, aeval_X, z, Sum.elim_inr, Sum.elim_inl]
  refine ⟨z, funext fun x ↦ (hz x).trans ?_⟩
  rcases x with ⟨j, q, k⟩ | i
  · by_cases h : q = d.t
    · subst q
      simp only [Chart.decode, Sum.elim_inl]
      exact (congrFun (vandermonde_coeffs_eq_inv_det_smul_cramer hsep (hsystem j)) k).symm
    · simp only [Chart.decode, Sum.elim_inl, dif_neg h, o]
  · rfl

end Charts

/-- If the compressed variable count is smaller than the tuple size, no tuple of
coefficients and selected coordinates satisfying the indicated relations and input distinctness
can be generic up to a uniform degree. The bound is independent of the extension field,
points, coefficients, and all the discrete choices. -/
theorem compression (F : Type) [Field F] [Fintype F] {a s m l : ℕ} (U : Type) [Fintype U]
    (hcount : Fintype.card U * (a + s) + 1 < a * m + l)
    (hF : m ^ 2 * (a + s + s) < Nat.card F) :
    ∃ D : ℕ, ∀ {K : Type} [Field K] [Algebra F K],
      ∀ (Y : U → Fin (a + s) → K) (c : Coeff a F m → K) (rows cols : Fin m → U)
        (sel : Fin l → U) (j : Fin l → Fin (a + s)),
        (∀ i, relation (s := s) c (Y (rows i)) (Y (cols i))) →
        Function.Injective (fun i ↦ input (a := a) (s := s) (Y (rows i)) (Y (cols i))) →
        ¬ GenericUpTo F D (Sum.elim c (fun i ↦ Y (sel i) (j i))) := by
  classical
  obtain ⟨D, hD⟩ := finite_image_bound (fun d : Chart F U a s m l ↦ d.polys)
    (fun d ↦ d.card_vars_lt hcount)
  refine ⟨D, ?_⟩
  intro K _ _ Y c rows cols sel j hrel hinj
  obtain ⟨t, ht⟩ := exists_separatingParameter F hinj hF
  let d : Chart F U a s m l := ⟨t, rows, cols, sel, j⟩
  obtain ⟨z, hz⟩ := d.specializes Y c hrel ht
  exact hz ▸ hD d z

end Erdos571.LB
