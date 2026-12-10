import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Nat.Log

/-!
# Algebraic kernel for the finite coloring proof of the rooted-power lower bound

This is a standalone file, not a proof of Erdős 571 or of the graph theorem.
`dense_power_certificate` proves the finite-field lower scheme in labeled incidence-array form;
`all_orders_scale` gives the geometric padding estimate. See `power-lower.md` for the
translation to ordinary simple graph powers.
-/

open MvPolynomial
open scoped BigOperators

namespace PowerLowerKernel

variable {k I O : Type} [Field k] [Fintype I] [Fintype O]

/-- More output than input coordinates force a formal polynomial relation. -/
theorem exists_relation (hlt : Fintype.card I < Fintype.card O)
    (f : O → MvPolynomial I k) :
    ∃ P : MvPolynomial O k, P ≠ 0 ∧ aeval f P = 0 := by
  classical
  by_contra! h
  have ha : AlgebraicIndependent k f := algebraicIndependent_iff.mpr fun p hp ↦ by
    by_contra hn
    exact h p hn hp
  have hle := ha.cardinalMk_le_trdeg
  simp [MvPolynomial.trdeg_of_isDomain] at hle
  omega

/-- A finite atlas, whose charts are all smaller than the target, has one common equation. -/
theorem chart_relation {J : Type} [Fintype J] (U : J → Type) [∀ j, Fintype (U j)]
    (f : (j : J) → O → MvPolynomial (U j) k)
    (h : ∀ j, Fintype.card (U j) < Fintype.card O) :
    ∃ P : MvPolynomial O k, P ≠ 0 ∧ ∀ j, aeval (f j) P = 0 := by
  classical
  choose Q hQ hv using fun j ↦ exists_relation (h j) (f j)
  refine ⟨∏ j, Q j, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hQ j), fun j ↦ ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hv j)

omit [Fintype I] [Fintype O] in
/-- The equation of a polynomial chart persists at every point over every field extension. -/
theorem chart_vanishes {K : Type} [Field K] [Algebra k K]
    (f : O → MvPolynomial I k) (x : I → K) {P : MvPolynomial O k}
    (hp : aeval f P = 0) : aeval (fun i ↦ aeval x (f i)) P = 0 := by
  rw [← MvPolynomial.comp_aeval_apply, hp, map_zero]

/-- The grid consequence used twice in the proof; no rational-point lower estimate. -/
theorem grid_bound {P : MvPolynomial I k} (hP : P ≠ 0) (S : Finset k)
    (hv : ∀ x : I → k, (∀ i, x i ∈ S) → eval x P = 0) : S.card ≤ P.totalDegree := by
  by_contra! h
  exact hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S)
    (fun i ↦ (degreeOf_le_totalDegree P i).trans_lt h) hv)

private theorem totalDegree_map_le' {A B : Type*} [CommSemiring A] [CommSemiring B]
    {σ : Type*} (f : A →+* B) (P : MvPolynomial σ A) :
    (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

/-- A nonzero polynomial over the base field is nonzero somewhere over any large extension. -/
theorem exists_nonzero_eval {K : Type} [Field K] [Fintype K] [Algebra k K]
    {P : MvPolynomial I k} (hP : P ≠ 0) (hK : P.totalDegree < Fintype.card K) :
    ∃ x : I → K, aeval x P ≠ 0 := by
  classical
  let f := algebraMap k K
  have hP' : MvPolynomial.map f P ≠ 0 :=
    fun h ↦ hP (MvPolynomial.map_injective f f.injective (by simpa using h))
  by_contra! hv
  have h := grid_bound hP' Finset.univ fun x _ ↦ by
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_eq_eval₂Hom, f] using hv x
  simp only [Finset.card_univ] at h
  exact hK.not_ge (h.trans (totalDegree_map_le' f P))

omit [Fintype I] [Fintype O] in
private theorem split_eval {K : Type} [Field K] [Algebra k K]
    (P : MvPolynomial (I ⊕ O) k) (z : I → K) (c : O → K) :
    eval z (MvPolynomial.map (aeval c).toRingHom ((sumAlgEquiv k I O) P)) =
      aeval (Sum.elim z c) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [sumAlgEquiv_C_inl]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    cases i <;> simp

/-- One fixed bound, every large extension, some coefficients good for *all* candidate grids. -/
theorem uniform_grid_bound {P : MvPolynomial (I ⊕ O) k} (hP : P ≠ 0) :
    ∃ h : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], h < Fintype.card K →
      ∃ c : O → K, ∀ S : Finset K,
        (∀ z : I → K, (∀ i, z i ∈ S) → aeval (Sum.elim z c) P = 0) → S.card ≤ h := by
  classical
  let Q := (sumAlgEquiv k I O) P
  have hQ : Q ≠ 0 := (map_ne_zero_iff _ (sumAlgEquiv k I O).injective).mpr hP
  obtain ⟨u, hu⟩ := MvPolynomial.exists_coeff_ne_zero hQ
  refine ⟨max Q.totalDegree (Q.coeff u).totalDegree, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c,hc⟩ := exists_nonzero_eval (K := K) hu ((le_max_right ..).trans_lt hK)
  let f := (aeval (R := k) c).toRingHom
  have hn : MvPolynomial.map f Q ≠ 0 := by
    intro hz
    exact hc (by simpa [f, coeff_map] using congrArg (coeff u) hz)
  refine ⟨c, fun S hv ↦ (grid_bound hn S (fun z hz ↦ ?_)).trans
      ((totalDegree_map_le' f Q).trans (le_max_left ..))⟩
  exact (split_eval P z c).trans (hv z hz)

private noncomputable def diagonalFactor (k I O : Type) [Field k] [Fintype I] :
    MvPolynomial (I ⊕ O) k := by
  classical
  exact ∏ e : {e : I × I // e.1 ≠ e.2}, (X (.inl e.val.1) - X (.inl e.val.2))

omit [Fintype O] in
private theorem diagonalFactor_ne_zero : diagonalFactor k I O ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr fun e _ ↦ sub_ne_zero.mpr fun h ↦
    e.prop (Sum.inl.inj (MvPolynomial.X_injective h))

omit [Fintype O] in
private theorem diagonalFactor_eval {K : Type} [Field K] [Algebra k K] (z : I → K) (c : O → K)
    (h : ¬ Function.Injective z) : aeval (Sum.elim z c) (diagonalFactor k I O) = 0 := by
  classical
  obtain ⟨i, j, hz, hij⟩ : ∃ i j, z i = z j ∧ i ≠ j := by simpa [Function.Injective] using h
  rw [diagonalFactor, map_prod]
  apply Finset.prod_eq_zero (i := ⟨(i,j),hij⟩) (Finset.mem_univ _)
  simp [hz]

/-- Abstract certificate sufficient for the graph application. For the good coloring parameters,
if every *distinct* choice of coordinates in `S` is covered by an incidence chart, `S` is small. -/
theorem charts_exclude_large_grids {J : Type} [Fintype J] (U : J → Type) [∀ j, Fintype (U j)]
    (f : (j : J) → (I ⊕ O) → MvPolynomial (U j) k)
    (h : ∀ j, Fintype.card (U j) < Fintype.card (I ⊕ O)) :
    ∃ H : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], H < Fintype.card K →
      ∃ c : O → K, ∀ S : Finset K,
        (∀ z : I → K, (∀ i, z i ∈ S) → Function.Injective z →
          ∃ j, ∃ x : U j → K, Sum.elim z c = fun p ↦ aeval x (f j p)) → S.card ≤ H := by
  classical
  obtain ⟨P,hP,hv⟩ := chart_relation U f h
  obtain ⟨H,hH⟩ := uniform_grid_bound (mul_ne_zero hP (diagonalFactor_ne_zero (k := k) (I := I) (O := O)))
  refine ⟨H, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c,hc⟩ := hH K hK
  refine ⟨c, fun S hS ↦ hc S (fun z hz ↦ ?_)⟩
  rw [map_mul]
  by_cases hinj : Function.Injective z
  · obtain ⟨j,x,hx⟩ := hS z hz hinj
    exact mul_eq_zero_of_left (hx ▸ chart_vanishes (f j) x (hv j)) _
  · rw [diagonalFactor_eval z c hinj, mul_zero]

/-- Finite counting supplies the dense color; no randomness/variance lemma is needed. -/
theorem dense_color {K : Type} [Field K] [Fintype K] [DecidableEq K] (a b : ℕ) (hab : a ≤ 2*b)
    (c : ((Fin b → K) × (Fin b → K)) → (Fin a → K)) :
    ∃ y, Fintype.card K ^ (2*b-a) ≤ (Finset.univ.filter (fun x ↦ c x = y)).card := by
  classical
  apply Fintype.exists_le_card_fiber_of_mul_le_card
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ← pow_add]
  rw [show a + (2*b - a) = b + b by omega]

section Projections

variable {D K : Type} [Fintype D] [Field K] [Algebra k K] [Fintype k]

private noncomputable def projection {A : Type} [CommRing A] [Algebra k A]
    (t : D → k) (v : D → A) : A := ∑ j, v j * algebraMap k A (t j)

/-- A single projection with coefficients in the *base field* separates all the edge labels.
The tuple of edge labels itself may have coefficients anywhere in the extension field. -/
theorem exists_separator {m : ℕ} (hsize : m*m < Fintype.card k)
    (v : Fin m → D → K) (hinj : Function.Injective v) :
    ∃ t : D → k, Function.Injective (fun e ↦ projection t (v e)) := by
  classical
  let L (x : D → K) : MvPolynomial D K := ∑ j, C (x j) * X j
  have Linj : Function.Injective L := by
    intro x y h; funext j
    have h' := congrArg (eval (Pi.single j (1 : K))) h
    simpa [L, Pi.single_apply] using h'
  have Ldeg (x) : (L x).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans (by simp)
  let B := {e : Fin m × Fin m // e.1 ≠ e.2}
  let g (e : B) := L (v e.val.1) - L (v e.val.2)
  let P := ∏ e, g e
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ ↦ sub_ne_zero.mpr
    fun h ↦ e.prop (hinj (Linj h))
  have hg (e : B) : (g e).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le (Ldeg _) (Ldeg _))
  have hdeg : P.totalDegree ≤ m*m := calc
    _ ≤ ∑ e, (g e).totalDegree := totalDegree_finsetProd ..
    _ ≤ ∑ _ : B, (1 : ℕ) := Finset.sum_le_sum fun e _ ↦ hg e
    _ ≤ m*m := by simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_fin, B] using (Fintype.card_subtype_le (fun e : Fin m × Fin m ↦ e.1 ≠ e.2))
  let emb : k ↪ K := ⟨algebraMap k K, (algebraMap k K).injective⟩
  let S := Finset.univ.map emb
  by_contra! no
  have h := grid_bound hP S fun w hw ↦ by
    choose t _ ht using fun j ↦ Finset.mem_map.mp (hw j)
    have hz := no t
    obtain ⟨i,j,he,hij⟩ : ∃ i j, projection t (v i) = projection t (v j) ∧ i ≠ j := by
      simpa [Function.Injective] using hz
    dsimp only [P]; rw [map_prod]
    apply Finset.prod_eq_zero (i := (⟨(i,j),hij⟩ : B)) (Finset.mem_univ _)
    simp only [g, map_sub, sub_eq_zero, L, map_sum, map_mul, eval_C, eval_X]
    simpa [projection, ← ht, emb] using he
  exact hsize.not_ge ((by simpa [S] using h : Fintype.card k ≤ P.totalDegree).trans hdeg)

end Projections

section Patterns

open Matrix

variable {D : Type} [Fintype D] [Fintype k] {a m s n : ℕ}

/-- Coefficients comprise one Vandermonde block per projection. -/
private abbrev Coef (k D : Type) (a m : ℕ) := (D → k) × Fin a × Fin m

private abbrev Slots {k D : Type} (l : D → k) (a m n : ℕ) :=
  Fin n ⊕ Fin a ⊕ Unit ⊕ ({t : D → k // t ≠ l} × Fin a × Fin m)

private noncomputable def color {K : Type} [Field K] [Algebra k K]
    (c : Coef k D a m → K) (v : D → K) (i : Fin a) : K := by
  classical
  exact ∑ t : D → k, ∑ j : Fin m, c (t,i,j) * projection t v ^ (j:ℕ)

/-- All *coordinate placements* are allowed. A placement chooses one of the `n` scalar slots
for each coordinate of the `m` edge points, and one slot for each of the `s` observed scalars. -/
private abbrev Placement (k D : Type) (m s n : ℕ) :=
  (D → k) × (Fin m → D → Fin n) × (Fin s → Fin n)

private noncomputable def formula {A : Type} [CommRing A] [Algebra k A]
    (p : Placement k D m s n) (w : Slots p.1 a m n → A) : (Fin s ⊕ Coef k D a m) → A := by
  classical
  let v (e : Fin m) (j : D) := w (.inl (p.2.1 e j))
  let B := vandermonde (fun e ↦ projection p.1 (v e))
  let rhs (i : Fin a) (e : Fin m) := w (.inr (.inl i)) -
    ∑ t : {t : D → k // t ≠ p.1}, ∑ j : Fin m,
        w (.inr (.inr (.inr (t,i,j)))) * projection t.val (v e) ^ (j:ℕ)
  exact Sum.elim (fun i ↦ w (.inl (p.2.2 i))) fun c ↦
    if h : c.1 = p.1 then
      w (.inr (.inr (.inl ()))) * (B.updateCol c.2.2 (rhs c.2.1)).det
    else w (.inr (.inr (.inr (⟨c.1,h⟩,c.2))))

private theorem formula_map {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (p : Placement k D m s n) (w : Slots p.1 a m n → A)
    (o : Fin s ⊕ Coef k D a m) : f (formula p w o) = formula p (fun j ↦ f (w j)) o := by
  classical
  rcases o with z | ⟨t,i,j⟩
  · rfl
  by_cases ht : t = p.1
  · simp only [formula, Sum.elim_inr, ht, dif_pos, map_mul, AlgHom.map_det]
    congr 2
    ext e j'
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply,
      Matrix.vandermonde_apply]
    by_cases h : j' = j <;> simp [h, projection, map_sum]
  · simp [formula, ht]

private theorem formula_covers {K : Type} [Field K] [Algebra k K]
    (hsize : m*m < Fintype.card k) (E : Fin m → D → Fin n) (Z : Fin s → Fin n)
    (x : Fin n → K) (c : Coef k D a m → K) (y : Fin a → K)
    (hi : Function.Injective (fun e j ↦ x (E e j)))
    (hy : ∀ e, color c (fun j ↦ x (E e j)) = y) :
    ∃ (p : Placement k D m s n) (w : Slots p.1 a m n → K),
      Sum.elim (x ∘ Z) c = formula p w := by
  classical
  let v (e : Fin m) (j : D) := x (E e j)
  obtain ⟨l,hl⟩ := exists_separator hsize v hi
  let B := vandermonde (fun e ↦ projection l (v e))
  have hd : B.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hl
  let w : Slots l a m n → K := Sum.elim x (Sum.elim y (Sum.elim (fun _ ↦ B.det⁻¹)
      (fun tr ↦ c (tr.1.val,tr.2))))
  refine ⟨(l,E,Z), w, funext ?_⟩
  rintro (z | ⟨t,i,j⟩)
  · rfl
  by_cases h : t = l
  · subst t
    let coeffs (j : Fin m) := c (l,i,j)
    have hr (e : Fin m) : y i - ∑ t : {t : D → k // t ≠ l}, ∑ j : Fin m,
       c (t.val,i,j) * projection t.val (v e) ^ (j:ℕ) = ∑ j, coeffs j • B e j := by
      have he := congrFun (hy e) i
      change (∑ t : D → k, ∑ j : Fin m, c (t,i,j) * projection t (v e) ^ (j:ℕ)) = y i at he
      rw [Fintype.sum_eq_add_sum_subtype_ne _ l] at he
      simpa [coeffs, B, Matrix.vandermonde_apply, eq_comm] using (sub_eq_iff_eq_add.mpr he.symm)
    change coeffs j = formula (l,E,Z) w (.inr (l,i,j))
    simp only [formula, w, Sum.elim_inr, Sum.elim_inl]
    change coeffs j = B.det⁻¹ * (B.updateCol j (fun e ↦ y i -
      ∑ t : {t : D → k // t ≠ l}, ∑ j : Fin m, c (t.val,i,j) * projection t.val (v e) ^ (j:ℕ))).det
    rw [funext hr]
    rw [Matrix.det_updateCol_sum, smul_eq_mul, mul_comm (coeffs j) B.det, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  · simp [formula, h, w]

/-- Graph-independent finite result. If every distinct `s`-tuple from `S` is among `n` scalar
slots supporting `m` distinct monochromatic points of arity `D`, then `S` is bounded. The color
the monochromatic points have need not be specified in advance, or even constant across tests. -/
theorem finite_pattern_coloring (D k : Type) [Fintype D] [Field k] [Fintype k] (n m s a : ℕ)
    (hsize : m*m < Fintype.card k) (hs : n + a + 1 < s + a*m) :
    ∃ H : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], H < Fintype.card K →
      ∃ col : (D → K) → Fin a → K, ∀ S : Finset K,
        (∀ z : Fin s → K, (∀ i, z i ∈ S) → Function.Injective z →
          ∃ (E : Fin m → D → Fin n) (Z : Fin s → Fin n) (x : Fin n → K) (y : Fin a → K),
            z = x ∘ Z ∧ Function.Injective (fun e j ↦ x (E e j)) ∧
            ∀ e, col (fun j ↦ x (E e j)) = y) → S.card ≤ H := by
  classical
  let J := Placement k D m s n
  let U (p : J) := Slots p.1 a m n
  let f (p : J) : (Fin s ⊕ Coef k D a m) → MvPolynomial (U p) k := formula p X
  have h (p : J) : Fintype.card (U p) < Fintype.card (Fin s ⊕ Coef k D a m) := by
    let L := D → k
    have hh : Fintype.card {t : L // t ≠ p.1} + 1 = Fintype.card L := by
      rw [Fintype.card_subtype_compl (fun t : L ↦ t = p.1)]
      simp only [Fintype.card_unique]; have := Fintype.card_pos (α := L); omega
    simp only [U,J,Slots,Coef,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
    let N := Fintype.card {t : L // t ≠ p.1}
    change n + (a + (1 + N * (a*m))) < s + Fintype.card L * (a*m)
    calc
      _ = (n+a+1) + N*(a*m) := by omega
      _ < (s+a*m) + N*(a*m) := Nat.add_lt_add_right hs _
      _ = _ := by rw [← hh, Nat.add_mul, one_mul]; dsimp [N,L]; ac_rfl
  obtain ⟨H,hH⟩ := charts_exclude_large_grids U f h
  refine ⟨H, ?_⟩
  intro K _ _ _ hK
  obtain ⟨c,hc⟩ := hH K hK
  refine ⟨color c, fun S hS ↦ hc S (fun z hz hi ↦ ?_)⟩
  obtain ⟨E,Z,x,y,rfl,he,hy⟩ := hS z hz hi
  obtain ⟨p,w,hp⟩ := formula_covers hsize E Z x c y he hy
  refine ⟨p,w,hp.trans (funext fun o ↦ ?_)⟩
  simpa [f] using (formula_map (aeval (R := k) w) p X o).symm

end Patterns

section Petals

open scoped Classical

/-- The graph reduction without dependence on a particular encoding of `SimpleGraph` rooted
powers. `root` and `v` store the field vectors of the roots and of the petal nonroots. The
images of the `t*b` distinct edges are arity-`2b` points. Every coordinate of such a point must
be present among the root/petal slots. Each scalar projection of a specified vertex label takes
boundedly many values. No balance hypothesis is needed for the disjoint power. -/
theorem monochrome_petal_bound (k : Type) [Field k] [Fintype k] (r a b : ℕ)
    (hsize : ((b*r+a+2)*b)^2 < Fintype.card k) :
    ∃ H : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], H < Fintype.card K →
      ∃ col : ((Fin b ⊕ Fin b) → K) → Fin a → K,
        ∀ (t : ℕ) (root : Fin r → Fin b → K) (v : Fin t → Fin a → Fin b → K)
          (edge : Fin t × Fin b → (Fin b ⊕ Fin b) → K) (y : Fin a → K),
        Function.Injective edge → (∀ e, col (edge e) = y) →
        (∀ i e j, (∃ u l, edge (i,e) j = root u l) ∨ ∃ u l, edge (i,e) j = v i u l) →
        ∀ u l, (Finset.univ.image fun i ↦ v i u l).card ≤ H := by
  classical
  let s := b*r+a+2
  let m := s*b
  let n := b*(r+s*a)
  let D := Fin b ⊕ Fin b
  have hn : n+a+1 < s + a*m := by
    rw [show n = b*r + a*m by dsimp [n,m]; ring]
    dsimp [s]; omega
  obtain ⟨H,hH⟩ := finite_pattern_coloring D k n m s a (by simpa [s,m,pow_two] using hsize) hn
  refine ⟨H, ?_⟩; intro K _ _ _ hK
  obtain ⟨col,hc⟩ := hH K hK
  refine ⟨col, ?_⟩; intro t root v edge y hedge hcol hlocal u l
  apply hc; intro z hz hzinj
  choose pick _ hpick using fun q ↦ Finset.mem_image.mp (hz q)
  have hpi : Function.Injective pick := fun i j h ↦ hzinj ((hpick i).symm.trans (h ▸ hpick j))
  let A := (Fin r ⊕ (Fin s × Fin a)) × Fin b
  let enc : A ≃ Fin n := Fintype.equivFinOfCardEq (by simp [A,n,Nat.mul_comm])
  let de : Fin m ≃ (Fin s × Fin b) := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let val (p : A) := Sum.elim (fun w ↦ root w p.2) (fun w ↦ v (pick w.1) w.2 p.2) p.1
  let X := val ∘ enc.symm
  let ij (e : Fin m) := (pick (de e).1, (de e).2)
  have hslot (e : Fin m) (j : D) : ∃ h : Fin n, X h = edge (ij e) j := by
    obtain (⟨w,k,hw⟩ | ⟨w,k,hw⟩) := hlocal (pick (de e).1) (de e).2 j
    · exact ⟨enc (.inl w,k), by simpa [X,val,ij] using hw.symm⟩
    · exact ⟨enc (.inr ((de e).1,w),k), by simpa [X,val,ij] using hw.symm⟩
  choose E hE using hslot
  have he (e : Fin m) : (fun j ↦ X (E e j)) = edge (ij e) := funext (hE e)
  refine ⟨E, fun q ↦ enc (.inr (q,u), l), X, y, funext (fun q ↦ ?_), ?_, fun e ↦ (he e) ▸ hcol _⟩
  · simpa [X,val] using (hpick q).symm
  · intro e f hef
    have h := hedge ((he e).symm.trans (hef.trans (he f)))
    exact de.injective (Prod.ext (hpi (congrArg Prod.fst h))
      (congrArg (fun q : Fin t × Fin b ↦ q.2) h))

/-- Side tags need not be constant across petals. -/
theorem petal_count {K : Type} [Fintype K] {t b H : ℕ} (v : Fin t → Fin b → K)
    (side : Fin t → Bool) (hi : Function.Injective (fun i ↦ (side i, v i)))
    (h : ∀ j, (Finset.univ.image fun i ↦ v i j).card ≤ H) : t ≤ 2*H^b := by
  classical
  let S (j : Fin b) := Finset.univ.image (fun i ↦ v i j)
  let f (i : Fin t) : Bool × ((j : Fin b) → ↥(S j)) :=
    (side i, fun j ↦ ⟨v i j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  have hf : Function.Injective f := by
    intro i j h
    have hl : side i = side j := congrArg (fun q : Bool × ((j : Fin b) → ↥(S j)) ↦ q.1) h
    exact hi (Prod.ext hl (funext fun u ↦ congrArg Subtype.val (congrFun (congrArg Prod.snd h) u)))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi,
    Fintype.card_coe] at hc
  refine hc.trans (Nat.mul_le_mul_left 2 ?_)
  have hh : (∏ j, (S j).card) ≤ ∏ _ : Fin b, H := Finset.prod_le_prod' (fun j _ ↦ h j)
  simpa using hh

/-- Combined finite-field conclusion, in the labeled-array encoding. Every scalar coordinate of
an edge point is taken from its root/petal, and in a disjoint power the marked tagged vertices
are distinct. This version makes the uniformity in the power, color and field explicit. -/
theorem dense_power_certificate (k : Type) [Field k] [Fintype k] (r a b : ℕ)
    (hab : a ≤ 2*b) (hsize : ((b*r+a+2)*b)^2 < Fintype.card k) :
    ∃ H : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra k K], H < Fintype.card K →
      ∃ (col : ((Fin b ⊕ Fin b) → K) → Fin a → K) (y : Fin a → K),
        Fintype.card K ^ (2*b-a) ≤ (Finset.univ.filter
          (fun x : (Fin b → K) × (Fin b → K) ↦ col (Sum.elim x.1 x.2) = y)).card ∧
        ∀ (t : ℕ) (root : Fin r → Fin b → K) (v : Fin t → Fin a → Fin b → K)
          (edge : Fin t × Fin b → (Fin b ⊕ Fin b) → K),
        Function.Injective edge → (∀ e, col (edge e) = y) →
        (∀ i e j, (∃ u l, edge (i,e) j = root u l) ∨ ∃ u l, edge (i,e) j = v i u l) →
        ∀ (u : Fin a) (side : Fin t → Bool), Function.Injective (fun i ↦ (side i, v i u)) →
        t ≤ 2*H^b := by
  classical
  obtain ⟨H,h⟩ := monochrome_petal_bound k r a b hsize
  refine ⟨H, ?_⟩; intro K _ _ _ hK
  obtain ⟨col,hc⟩ := h K hK
  obtain ⟨y,hy⟩ := dense_color (K := K) a b hab (fun x ↦ col (Sum.elim x.1 x.2))
  exact ⟨col,y,hy,fun t root v edge he hcol hl u side hi ↦
    petal_count (fun i ↦ v i u) side hi (hc t root v edge y he hcol hl u)⟩

/-- Prime-power field orders give a constant-factor net for *every* sufficiently large host
order. The threshold `h₀` can be chosen after the power bound `H`. -/
theorem all_orders_scale (p b h₀ n : ℕ) (hp : 1 < p) (hb : 0 < b)
    (hn : 2*(p^h₀)^b ≤ n) :
    ∃ h ≥ h₀, 2*(p^h)^b ≤ n ∧ n < 2*(p^b)*(p^h)^b := by
  let B := p^b
  have hB : 1 < B := one_lt_pow₀ hp hb.ne'
  have hpw (i : ℕ) : (p^i)^b = B^i := by dsimp [B]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hpw] at hn
  have hn' : n/2 ≠ 0 := by have := Nat.pow_pos (by omega : 0 < B) (n := h₀); omega
  let h := Nat.log B (n/2)
  have hl := Nat.pow_log_le_self B hn'
  have hu := Nat.lt_pow_succ_log_self hB (n/2)
  change B^h ≤ n/2 at hl; change n/2 < B^(h+1) at hu
  rw [pow_succ] at hu
  refine ⟨h, Nat.le_log_of_pow_le hB (by omega), ?_, ?_⟩
  · rw [hpw]; omega
  · rw [hpw]; change n < 2*B*B^h
    rw [mul_assoc, mul_comm B (B^h)]; omega

end Petals

end PowerLowerKernel
