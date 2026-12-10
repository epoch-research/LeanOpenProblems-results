import Mathlib

/-!
# Guarded finite encodings and the conditional physical lift

This file is independent of `Submission.Spec`.  Integer linear forms are never
replaced by pointwise reduced residues.  The main encoding statements concern
bounded binary/ternary inputs, not equality of unrestricted lattice kernels.
-/

namespace Erdos1.Encoding

open scoped BigOperators

/-- An integer-valued bit. -/
def IsBit (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ 1

/-- The difference of two bits is a ternary coefficient. -/
lemma abs_sub_le_one_of_isBit {x y : ℤ} (hx : IsBit x) (hy : IsBit y) :
    |x - y| ≤ 1 := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- A row of an integer matrix, evaluated on an integer vector. -/
def rowForm {J : Type*} [Fintype J] (w x : J → ℤ) : ℤ := ∑ j, w j * x j

lemma rowForm_sub {J : Type*} [Fintype J] (w x y : J → ℤ) :
    rowForm w (x - y) = rowForm w x - rowForm w y := by
  simp [rowForm, mul_sub, Finset.sum_sub_distrib]

lemma abs_rowForm_le {J : Type*} [Fintype J] (w e : J → ℤ)
    (he : ∀ j, |e j| ≤ 1) : |rowForm w e| ≤ ∑ j, |w j| := by
  classical
  calc
    |rowForm w e| ≤ ∑ j, |w j * e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |w j| := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (he j)

/-- The exact uniform coordinate bound used for differences of binary inputs. -/
lemma abs_rowForm_sub_le {J : Type*} [Fintype J] (w x y : J → ℤ)
    (hx : ∀ j, IsBit (x j)) (hy : ∀ j, IsBit (y j)) :
    |rowForm w x - rowForm w y| ≤ ∑ j, |w j| := by
  rw [← rowForm_sub]
  exact abs_rowForm_le w _ (fun j ↦ abs_sub_le_one_of_isBit (hx j) (hy j))

/-- The scalar guard lemma.  The condition on `R` is equivalent to the upper
part of `B = floor(R / d)`; no division operation is needed in the proof. -/
theorem guarded_scalar {A d t B R dy dp k : ℤ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hB : 0 ≤ B)
    (hR : R < (B + 1) * d) (hA : t + B ≤ A)
    (hy : |dy| ≤ R) (hp : |dp| < t)
    (heq : A * dy + dp = (A * d + 1) * k) :
    dy = d * k ∧ dp = k := by
  have hA0 : 0 ≤ A := by omega
  have hApos : 0 < A := by omega
  have hq : 0 < A * d + 1 := by nlinarith
  have hbound : (A * d + 1) * |k| ≤ A * R + (t - 1) := by
    calc
      (A * d + 1) * |k| = |(A * d + 1) * k| := by
        rw [abs_mul, abs_of_pos hq]
      _ = |A * dy + dp| := congrArg abs heq.symm
      _ ≤ |A * dy| + |dp| := abs_add_le _ _
      _ = A * |dy| + |dp| := by rw [abs_mul, abs_of_nonneg hA0]
      _ ≤ A * R + (t - 1) := by
        have hm := mul_le_mul_of_nonneg_left hy hA0
        omega
  have hk : |k| ≤ B := by
    by_contra h
    have hk' : B + 1 ≤ |k| := by omega
    have hmult := mul_le_mul_of_nonneg_left hk' (le_of_lt hq)
    have hgap : 1 ≤ (B + 1) * d - R := by omega
    have hgap' := mul_le_mul_of_nonneg_left hgap hA0
    nlinarith
  have hsmall : |k - dp| < A := by
    calc
      |k - dp| ≤ |k| + |dp| := abs_sub _ _
      _ < B + t := add_lt_add_of_le_of_lt hk hp
      _ ≤ A := by omega
  have hfactor : A * (dy - d * k) = k - dp := by nlinarith [heq]
  have hzero : dy - d * k = 0 := by
    by_contra h
    have hn : 1 ≤ |dy - d * k| := by
      have := abs_pos.mpr h
      omega
    have hm := mul_le_mul_of_nonneg_left hn hA0
    have ha : |A * (dy - d * k)| = A * |dy - d * k| := by
      rw [abs_mul, abs_of_nonneg hA0]
    rw [hfactor] at ha
    omega
  constructor
  · omega
  · nlinarith [heq]


/-- Euclidean quotients supply the guard parameter used in the note. -/
lemma floor_guard (R d : ℤ) (hR : 0 ≤ R) (hd : 0 < d) :
    0 ≤ R / d ∧ R < (R / d + 1) * d :=
  ⟨Int.ediv_nonneg hR (le_of_lt hd), Int.lt_ediv_add_one_mul_self R hd⟩

/-- Guarding preserves any specified ternary kernel, provided the chosen integer
forms vanish *over the integers* on that kernel. -/
theorem guarded_kernel_iff {J C : Type*} [Fintype J]
    (y : C → J → ℤ) (d t B A : C → ℤ) (K : (J → ℤ) → Prop)
    (hd : ∀ i, 1 ≤ d i) (ht : ∀ i, 1 ≤ t i) (hB : ∀ i, 0 ≤ B i)
    (hR : ∀ i, (∑ j, |y i j|) < (B i + 1) * d i)
    (hA : ∀ i, t i + B i ≤ A i)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) →
      (∀ i, d i ∣ rowForm (y i) e) → K e)
    (hlift : ∀ e, K e → ∀ i, rowForm (y i) e = 0)
    (e : J → ℤ) (p : C → ℤ) (he : ∀ j, |e j| ≤ 1)
    (hp : ∀ i, |p i| < t i) :
    (∀ i, A i * d i + 1 ∣ A i * rowForm (y i) e + p i) ↔
      K e ∧ p = 0 := by
  constructor
  · intro h
    have hk : ∀ i, ∃ k : ℤ, rowForm (y i) e = d i * k ∧ p i = k := by
      intro i
      obtain ⟨k, hk⟩ := h i
      exact ⟨k, guarded_scalar (hd i) (ht i) (hB i) (hR i) (hA i)
        (abs_rowForm_le (y i) e he) (hp i) hk⟩
    have hKe : K e := hkernel e he (fun i ↦ by
      obtain ⟨k, hy, _⟩ := hk i
      exact ⟨k, hy⟩)
    refine ⟨hKe, funext fun i ↦ ?_⟩
    obtain ⟨k, hy, hp'⟩ := hk i
    have hd0 : d i ≠ 0 := by have := hd i; omega
    rw [hlift e hKe i] at hy
    have hk0 : k = 0 := (mul_eq_zero.mp hy.symm).resolve_left hd0
    simpa [hk0] using hp'
  · rintro ⟨hK, rfl⟩ i
    simp [hlift e hK i]

/-- A matrix-specialized interface: `P` is the output map and the rows of `Y`
are integer lifts of the finite abelian code coordinates. -/
theorem guarded_matrix_kernel_iff {I J C : Type*} [Fintype I] [Fintype J]
    (P : Matrix I J ℤ) (Y : Matrix C I ℤ) (d t B A : C → ℤ)
    (hd : ∀ i, 1 ≤ d i) (ht : ∀ i, 1 ≤ t i) (hB : ∀ i, 0 ≤ B i)
    (hR : ∀ i, (∑ j, |(Y * P) i j|) < (B i + 1) * d i)
    (hA : ∀ i, t i + B i ≤ A i)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) →
      (∀ i, d i ∣ ((Y * P).mulVec e) i) → P.mulVec e = 0)
    (e : J → ℤ) (p : C → ℤ) (he : ∀ j, |e j| ≤ 1)
    (hp : ∀ i, |p i| < t i) :
    (∀ i, A i * d i + 1 ∣ A i * ((Y * P).mulVec e) i + p i) ↔
      P.mulVec e = 0 ∧ p = 0 := by
  apply guarded_kernel_iff (Y * P) d t B A (fun e ↦ P.mulVec e = 0)
    hd ht hB hR hA hkernel ?_ e p he hp
  intro v hv i
  change ((Y * P).mulVec v) i = 0
  rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rfl

/-- Output injectivity with interval-valued guards.  This statement does not
assume an input presentation or even linearity; it does insist on genuine
integer lifts `y`, not arbitrary pointwise representatives chosen after scaling. -/
theorem guarded_output_separation {X C : Type*} (y : C → X → ℤ)
    (d t B A R : C → ℤ) (x x' : X) (p p' : C → ℤ)
    (hd : ∀ i, 1 ≤ d i) (ht : ∀ i, 1 ≤ t i) (hB : ∀ i, 0 ≤ B i)
    (hR : ∀ i, R i < (B i + 1) * d i) (hA : ∀ i, t i + B i ≤ A i)
    (hy : ∀ i, |y i x - y i x'| ≤ R i)
    (hp : ∀ i, 0 ≤ p i ∧ p i < t i) (hp' : ∀ i, 0 ≤ p' i ∧ p' i < t i)
    (hsep : (∀ i, d i ∣ y i x - y i x') → x = x')
    (hcode : ∀ i, A i * d i + 1 ∣
      (A i * y i x + p i) - (A i * y i x' + p' i)) :
    x = x' ∧ p = p' := by
  have hk : ∀ i, ∃ k : ℤ, y i x - y i x' = d i * k ∧ p i - p' i = k := by
    intro i
    obtain ⟨k, hk⟩ := hcode i
    have heq : A i * (y i x - y i x') + (p i - p' i) =
        (A i * d i + 1) * k := by nlinarith [hk]
    have hpp : |p i - p' i| < t i := by
      obtain ⟨h0, h1⟩ := hp i
      obtain ⟨h0', h1'⟩ := hp' i
      exact abs_lt.mpr ⟨by omega, by omega⟩
    exact ⟨k, guarded_scalar (hd i) (ht i) (hB i) (hR i) (hA i) (hy i) hpp heq⟩
  have hxx : x = x' := hsep (fun i ↦ by
    obtain ⟨k, h, _⟩ := hk i
    exact ⟨k, h⟩)
  refine ⟨hxx, funext fun i ↦ ?_⟩
  obtain ⟨k, hy, hp⟩ := hk i
  rw [hxx, sub_self] at hy
  have hd0 : d i ≠ 0 := by have := hd i; omega
  have hk0 : k = 0 := (mul_eq_zero.mp hy.symm).resolve_left hd0
  omega


/-- Signed binary expansion; this is linear in every individual bit. -/
def binaryValue {r : ℕ} (e : Fin r → ℤ) : ℤ :=
  rowForm (fun j : Fin r ↦ (2 : ℤ) ^ (j : ℕ)) e

lemma binaryValue_succ {r : ℕ} (e : Fin (r + 1) → ℤ) :
    binaryValue e = e 0 + 2 * binaryValue (fun j ↦ e j.succ) := by
  simp only [binaryValue, rowForm, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
    Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma sum_fin_two_pow (r : ℕ) : (∑ j : Fin r, (2 : ℤ) ^ (j : ℕ)) = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simpa [ih, pow_succ] using (show (2 : ℤ) ^ r - 1 + 2 ^ r = 2 ^ r * 2 - 1 by ring)

lemma abs_binaryValue_lt {r : ℕ} (e : Fin r → ℤ) (he : ∀ j, |e j| ≤ 1) :
    |binaryValue e| < (2 : ℤ) ^ r := by
  have h := abs_rowForm_le (fun j : Fin r ↦ (2 : ℤ) ^ (j : ℕ)) e he
  simp only [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) _)] at h
  rw [sum_fin_two_pow] at h
  exact lt_of_le_of_lt h (by omega)

/-- Signed binary coefficients cannot have a zero weighted sum unless all vanish. -/
lemma binaryValue_eq_zero {r : ℕ} (e : Fin r → ℤ) (he : ∀ j, |e j| ≤ 1)
    (h : binaryValue e = 0) : e = 0 := by
  induction r with
  | zero => exact Subsingleton.elim _ _
  | succ r ih =>
    rw [binaryValue_succ] at h
    have he0 := abs_le.mp (he 0)
    have hz : e 0 = 0 := by omega
    have htail : binaryValue (fun j ↦ e j.succ) = 0 := by omega
    have ht := ih (fun j ↦ e j.succ) (fun j ↦ he j.succ) htail
    funext j
    refine Fin.cases hz (fun i ↦ ?_) j
    exact congrFun ht i

lemma binaryValue_injective_on_bits {r : ℕ} (x y : Fin r → ℤ)
    (hx : ∀ j, IsBit (x j)) (hy : ∀ j, IsBit (y j))
    (h : binaryValue x = binaryValue y) : x = y := by
  have hz : binaryValue (x - y) = 0 := by
    change rowForm _ (x - y) = 0
    rw [rowForm_sub]
    exact sub_eq_zero.mpr h
  have he := binaryValue_eq_zero (x - y)
    (fun j ↦ abs_sub_le_one_of_isBit (hx j) (hy j)) hz
  exact sub_eq_zero.mp he

/-- A convenient product version of Mathlib's finite-abelian structure theorem.
The index type can be empty when the group is trivial. -/
theorem finite_abelian_coordinates (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (C : Type) (_ : Fintype C) (d : C → ℕ),
      (∀ i, 1 < d i) ∧ Nonempty (G ≃+ ((i : C) → ZMod (d i))) ∧
      Nat.card G = ∏ i, d i := by
  classical
  obtain ⟨C, hC, d, hd, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let f := e.trans (DirectSum.addEquivProd _)
  refine ⟨C, hC, d, hd, ⟨f⟩, ?_⟩
  rw [Nat.card_congr f.toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod]

/-- Every homomorphism out of a finite-rank free integer module has integer
coefficient lifts in a specified cyclic coordinate. -/
theorem exists_integer_row_lift {I : Type*} [Fintype I] {d : ℕ} (hd : d ≠ 0)
    (f : (I → ℤ) →+ ZMod d) :
    ∃ w : I → ℤ, ∀ z, (rowForm w z : ZMod d) = f z := by
  classical
  let : NeZero d := ⟨hd⟩
  let w : I → ℤ := fun i ↦ (f (Pi.single i 1)).val
  refine ⟨w, fun z ↦ ?_⟩
  have hz : z = ∑ i, z i • (Pi.single i 1 : I → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, apply_ite]
  calc
    (rowForm w z : ZMod d) = ∑ i, z i • f (Pi.single i 1) := by
      simp only [rowForm, Int.cast_sum, Int.cast_mul, w, Int.cast_natCast,
        ZMod.natCast_zmod_val, zsmul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = f (∑ i, z i • (Pi.single i 1 : I → ℤ)) := by
      simp only [map_sum, map_zsmul]
    _ = f z := congrArg f hz.symm

/-- Integer matrix coordinates for a specified finite product decomposition. -/
theorem exists_integer_matrix_lift {I C G : Type*} [Fintype I] [AddCommGroup G]
    (d : C → ℕ) (hd : ∀ i, d i ≠ 0)
    (E : G ≃+ ((i : C) → ZMod (d i))) (f : (I → ℤ) →+ G) :
    ∃ Y : Matrix C I ℤ, ∀ z i, ((Y.mulVec z) i : ZMod (d i)) = E (f z) i := by
  classical
  have h : ∀ i, ∃ w : I → ℤ, ∀ z, (rowForm w z : ZMod (d i)) = E (f z) i := by
    intro i
    let g : (I → ℤ) →+ ZMod (d i) :=
      (Pi.evalAddMonoidHom (fun i ↦ ZMod (d i)) i).comp (E.toAddMonoidHom.comp f)
    exact exists_integer_row_lift (hd i) g
  choose Y hY using h
  exact ⟨Y, fun z i ↦ hY i z⟩

/-- A direct matrix/quotient cardinality interface for a nonsingular integer
matrix.  Mathlib's determinant-index theorem supplies the proof. -/
theorem card_quotient_range_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℤ) (hL : L.det ≠ 0) :
    Nat.card ((I → ℤ) ⧸ LinearMap.range L.mulVecLin) = L.det.natAbs := by
  let e := LinearEquiv.ofInjective L.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hL)
  have h := Submodule.natAbs_det_equiv (LinearMap.range L.mulVecLin) e
  have hf : ((LinearMap.range L.mulVecLin).subtype ∘ₗ
      AddMonoidHom.toIntLinearMap (e : (I → ℤ) →+ LinearMap.range L.mulVecLin)) =
      L.mulVecLin := by
    ext x i
    rfl
  rw [hf, ← Matrix.toLin'_apply', LinearMap.det_toLin'] at h
  exact h.symm


/-- The least multiple of `S` which is at least the positive number `t+B`. -/
def guardScale (S t B : ℕ) : ℕ := S * ((t + B - 1) / S + 1)

lemma guardScale_bounds {S t B : ℕ} (hS : 0 < S) (ht : 0 < t) :
    t + B ≤ guardScale S t B ∧ guardScale S t B < t + B + S := by
  have hmod := Nat.mod_lt (t + B - 1) hS
  have hdiv := Nat.mod_add_div (t + B - 1) S
  dsimp [guardScale]
  rw [Nat.mul_add, Nat.mul_one]
  constructor <;> omega

lemma dvd_guardScale (S t B : ℕ) : S ∣ guardScale S t B :=
  ⟨(t + B - 1) / S + 1, rfl⟩

lemma coprime_guard_of_dvd {q A d : ℕ} (h : q ∣ A) : q.Coprime (A * d + 1) := by
  obtain ⟨k, rfl⟩ := h
  simp [Nat.mul_assoc]

/-- Prefix divisibility is a sufficient certificate for all the cyclicization
moduli to be pairwise coprime. -/
theorem prefix_guards_pairwise_coprime {s : ℕ} (A d : Fin s → ℕ)
    (hprefix : ∀ i, (∏ j ∈ Finset.univ.filter (fun j ↦ j < i), (A j * d j + 1)) ∣ A i) :
    Pairwise (fun i j ↦ (A i * d i + 1).Coprime (A j * d j + 1)) := by
  have hlt : ∀ i j, i < j → (A i * d i + 1).Coprime (A j * d j + 1) := by
    intro i j hij
    apply coprime_guard_of_dvd
    apply dvd_trans (Finset.dvd_prod_of_mem _ (by simpa using hij)) (hprefix j)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

/-- CRT combines integer matrix rows into one cyclic row without changing
any modular linear relation. -/
noncomputable def cyclicRow {C J : Type*} [Fintype C] (q : C → ℕ)
    (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) (y : C → J → ℤ)
    (j : J) : ZMod (∏ i, q i) :=
  (ZMod.prodEquivPi q hcop).symm (fun i ↦ (y i j : ZMod (q i)))

lemma cyclicRow_kernel_iff {C J : Type*} [Fintype C] [Fintype J]
    (q : C → ℕ) (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j)))
    (y : C → J → ℤ) (e : J → ℤ) :
    (∑ j, (e j : ZMod (∏ i, q i)) * cyclicRow q hcop y j) = 0 ↔
      ∀ i, (q i : ℤ) ∣ rowForm (y i) e := by
  classical
  let E := ZMod.prodEquivPi q hcop
  have hE : E (∑ j, (e j : ZMod (∏ i, q i)) * cyclicRow q hcop y j) =
      (fun i ↦ (rowForm (y i) e : ZMod (q i))) := by
    have hx (j : J) : E (cyclicRow q hcop y j) = (fun i ↦ (y i j : ZMod (q i))) :=
      E.apply_symm_apply _
    ext i
    simp only [map_sum, Finset.sum_apply, rowForm, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_intCast, hx]
    change (e j : ZMod (q i)) * (y i j : ZMod (q i)) = _
    ring
  rw [← E.map_eq_zero_iff, hE, funext_iff]
  simp only [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]


/-- An indexed integer family has no nonzero ternary relation. -/
def NoTernaryRelation {J : Type*} [Fintype J] (w : J → ℤ) : Prop :=
  ∀ e : J → ℤ, (∀ j, |e j| ≤ 1) → rowForm w e = 0 → e = 0

lemma rowForm_const_add {J : Type*} [Fintype J] (w e : J → ℤ) (b : ℤ) :
    rowForm (fun j ↦ b + w j) e = b * (∑ j, e j) + rowForm w e := by
  simp [rowForm, add_mul, Finset.sum_add_distrib, Finset.mul_sum]

lemma small_multiple {q b p : ℤ} (hq : 0 < q) (hp : |p| < q)
    (h : q * b + p = 0) : b = 0 ∧ p = 0 := by
  have heq : q * b = -p := by omega
  have ha := congrArg abs heq
  rw [abs_mul, abs_of_pos hq, abs_neg] at ha
  have hb : b = 0 := by
    by_contra hb
    have hab : 1 ≤ |b| := by have := abs_pos.mpr hb; omega
    have hm := mul_le_mul_of_nonneg_left hab (le_of_lt hq)
    omega
  exact ⟨hb, by simpa [hb] using h⟩

/-- The physical-lift argument with an abstract cardinality charge.  Its
hypotheses separately expose the modular kernel, coherent integer lifts, the
cardinality identity, and charge separation. -/
theorem physical_relation_zero {J : Type*} [Fintype J]
    (w : J → ℤ) (K : (J → ℤ) → Prop) (charge : (J → ℤ) → ℤ)
    {M q H : ℤ} (hM : 0 < M) (hq : 0 < q) (hqH : q = 2 * H)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) → M ∣ rowForm w e → K e)
    (hlift : ∀ e, K e → rowForm w e = 0)
    (hcharge : ∀ e, K e → (∑ j, e j) = -2 * charge e)
    (hsep : ∀ e, (∀ j, |e j| ≤ 1) → K e → e ≠ 0 → 2 ≤ |charge e|)
    (e : J → ℤ) {p a : ℤ} (he : ∀ j, |e j| ≤ 1)
    (hp : |p| < q) (ha : |a| ≤ 1)
    (hrel : rowForm (fun j ↦ H * M + w j) e + M * p + q * M * a = 0) :
    e = 0 ∧ p = 0 ∧ a = 0 := by
  rw [rowForm_const_add] at hrel
  have hdiv : M ∣ rowForm w e := by
    refine ⟨-(H * (∑ j, e j) + p + q * a), ?_⟩
    nlinarith [hrel]
  have hKe : K e := hkernel e he hdiv
  have hw : rowForm w e = 0 := hlift e hKe
  have hc := hcharge e hKe
  have hmul : M * (q * (a - charge e) + p) = 0 := by
    rw [hqH, hc, hw] at hrel
    rw [hqH]
    nlinarith only [hrel]
  have hred : q * (a - charge e) + p = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hM)
  obtain ⟨hac, hp0⟩ := small_multiple hq hp hred
  have he0 : e = 0 := by
    by_contra hne
    have hlarge := hsep e he hKe hne
    have hae : a = charge e := by omega
    rw [← hae] at hlarge
    omega
  refine ⟨he0, hp0, ?_⟩
  have hs : (∑ j, e j) = 0 := by simp [he0]
  rw [hs] at hc
  omega

/-- The old bits, the new binary multiples of `M`, and the appended maximum.
There are `r+1` new binary bits, so the baseline is automatically integral. -/
def physicalWeights {J : Type*} (w : J → ℤ) (M : ℤ) (r : ℕ) :
    J ⊕ (Fin (r + 1) ⊕ Unit) → ℤ
  | Sum.inl j => 2 ^ r * M + w j
  | Sum.inr (Sum.inl j) => 2 ^ (j : ℕ) * M
  | Sum.inr (Sum.inr _) => 2 ^ (r + 1) * M

lemma rowForm_physicalWeights {J : Type*} [Fintype J] (w : J → ℤ) (M : ℤ) (r : ℕ)
    (e : J ⊕ (Fin (r + 1) ⊕ Unit) → ℤ) :
    rowForm (physicalWeights w M r) e =
      rowForm (fun j ↦ 2 ^ r * M + w j) (fun j ↦ e (Sum.inl j)) +
      M * binaryValue (fun j ↦ e (Sum.inr (Sum.inl j))) +
      2 ^ (r + 1) * M * e (Sum.inr (Sum.inr ())) := by
  have hb : (∑ j : Fin (r + 1), 2 ^ (j : ℕ) * M * e (Sum.inr (Sum.inl j))) =
      M * binaryValue (fun j ↦ e (Sum.inr (Sum.inl j))) := by
    rw [binaryValue, rowForm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [rowForm, Fintype.sum_sum_type, physicalWeights, Fintype.sum_unique]
  rw [hb]
  ring

/-- Conditional physical DSS bridge.  No positivity assumption is needed for
relation-freeness; positivity is supplied separately by making the baseline large. -/
theorem physical_noTernaryRelation {J : Type*} [Fintype J]
    (w : J → ℤ) (K : (J → ℤ) → Prop) (charge : (J → ℤ) → ℤ)
    {M : ℤ} (hM : 0 < M) (r : ℕ)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) → M ∣ rowForm w e → K e)
    (hlift : ∀ e, K e → rowForm w e = 0)
    (hcharge : ∀ e, K e → (∑ j, e j) = -2 * charge e)
    (hsep : ∀ e, (∀ j, |e j| ≤ 1) → K e → e ≠ 0 → 2 ≤ |charge e|) :
    NoTernaryRelation (physicalWeights w M r) := by
  intro e he hrel
  rw [rowForm_physicalWeights] at hrel
  have hq : (0 : ℤ) < 2 ^ (r + 1) := by positivity
  have hqH : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by ring
  obtain ⟨he0, hp0, ha0⟩ := physical_relation_zero w K charge hM hq hqH
    hkernel hlift hcharge hsep (fun j ↦ e (Sum.inl j))
    (fun j ↦ he (Sum.inl j))
    (abs_binaryValue_lt _ (fun j ↦ he (Sum.inr (Sum.inl j))))
    (he (Sum.inr (Sum.inr ()))) hrel
  have ht0 := binaryValue_eq_zero (fun j ↦ e (Sum.inr (Sum.inl j)))
    (fun j ↦ he (Sum.inr (Sum.inl j))) hp0
  funext j
  rcases j with j | (j | u)
  · exact congrFun he0 j
  · exact congrFun ht0 j
  · cases u
    exact ha0


lemma physicalWeights_pos_le {J : Type*} (w : J → ℤ) {M : ℤ} (hM : 0 < M) (r : ℕ)
    (hw : ∀ j, |w j| < 2 ^ r * M) :
    ∀ j, 0 < physicalWeights w M r j ∧ physicalWeights w M r j ≤ 2 ^ (r + 1) * M := by
  intro j
  rcases j with j | (j | u)
  · dsimp [physicalWeights]
    have hb := abs_lt.mp (hw j)
    constructor
    · omega
    · rw [pow_succ]
      nlinarith
  · dsimp [physicalWeights]
    refine ⟨by positivity, le_of_lt ?_⟩
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) j.isLt) hM
  · dsimp [physicalWeights]
    exact ⟨by positivity, le_rfl⟩

/-- Any finite collection of coherent lifts fits inside a sufficiently large
binary baseline. -/
lemma exists_physical_scale {J : Type*} [Fintype J] (w : J → ℤ) {M : ℤ} (hM : 0 < M) :
    ∃ r : ℕ, ∀ j, |w j| < 2 ^ r * M := by
  classical
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (∑ j, |w j|) (by norm_num : (1 : ℤ) < 2)
  refine ⟨r, fun j ↦ ?_⟩
  have hj : |w j| ≤ ∑ i, |w i| :=
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (w i)) (Finset.mem_univ j)
  have hM1 : 1 ≤ M := by omega
  have hp : (0 : ℤ) ≤ 2 ^ r := by positivity
  nlinarith

/-- No ternary relations implies injectivity of all indexed subset sums. -/
theorem NoTernaryRelation.subset_sum_injective {J : Type*} [Fintype J] [DecidableEq J]
    {w : J → ℤ} (h : NoTernaryRelation w) :
    Function.Injective (fun S : Finset J ↦ ∑ j ∈ S, w j) := by
  intro S T hST
  dsimp only at hST
  let bit (S : Finset J) (j : J) : ℤ := if j ∈ S then 1 else 0
  have hb (S : Finset J) (j : J) : IsBit (bit S j) := by
    dsimp [bit, IsBit]
    split_ifs <;> omega
  have hf (S : Finset J) : rowForm w (bit S) = ∑ j ∈ S, w j := by
    simp [rowForm, bit, mul_ite]
  have he : bit S - bit T = 0 := by
    apply h
    · intro j
      exact abs_sub_le_one_of_isBit (hb S j) (hb T j)
    · rw [rowForm_sub, hf, hf, hST, sub_self]
  ext j
  have hj := congrFun he j
  change bit S j - bit T j = 0 at hj
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp_all [bit]

lemma NoTernaryRelation.injective {J : Type*} [Fintype J] [DecidableEq J]
    {w : J → ℤ} (h : NoTernaryRelation w) : Function.Injective w := by
  intro i j hij
  have hs : ({i} : Finset J) = {j} := h.subset_sum_injective (by simpa using hij)
  simpa using hs

/-- Convert an indexed natural family to a genuine finite set, preserving both
cardinality and the exact powerset-subtype notion of distinct subset sums. -/
theorem nat_image_sum_distinct {J : Type*} [Fintype J] [DecidableEq J]
    (a : J → ℕ) (h : NoTernaryRelation (fun j ↦ (a j : ℤ))) :
    (Finset.univ.image a).card = Fintype.card J ∧
      Function.Injective (fun S : (Finset.univ.image a).powerset ↦ S.val.sum id) := by
  have hi : Function.Injective a := by
    intro i j hij
    exact h.injective (congrArg (fun n : ℕ ↦ (n : ℤ)) hij)
  constructor
  · rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
  · intro S T hST
    dsimp only at hST
    apply Subtype.ext
    obtain ⟨s, _, hs⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp S.property)
    obtain ⟨t, _, ht⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp T.property)
    rw [← hs, ← ht, Finset.sum_image hi.injOn, Finset.sum_image hi.injOn] at hST
    have hInt : (∑ j ∈ s, (a j : ℤ)) = ∑ j ∈ t, (a j : ℤ) := by
      exact_mod_cast hST
    have hst : s = t := h.subset_sum_injective hInt
    rw [← hs, ← ht, hst]

/-- The conditional physical bridge as an actual finite set of positive
naturals.  Its maximum is included, and every padding bit is counted.
The conclusion matches the two clauses of `Erdos1.IsSumDistinctSet` without
importing or modifying `Submission.Spec`. -/
theorem physical_sumDistinct_set {J : Type*} [Fintype J]
    (w : J → ℤ) (K : (J → ℤ) → Prop) (charge : (J → ℤ) → ℤ)
    {M : ℤ} (hM : 0 < M) (r : ℕ)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) → M ∣ rowForm w e → K e)
    (hlift : ∀ e, K e → rowForm w e = 0)
    (hcharge : ∀ e, K e → (∑ j, e j) = -2 * charge e)
    (hsep : ∀ e, (∀ j, |e j| ≤ 1) → K e → e ≠ 0 → 2 ≤ |charge e|)
    (hw : ∀ j, |w j| < 2 ^ r * M) :
    ∃ A : Finset ℕ,
      A.card = Fintype.card J + (r + 1) + 1 ∧
      A ⊆ Finset.Icc 1 (2 ^ (r + 1) * M).toNat ∧
      (2 ^ (r + 1) * M).toNat ∈ A ∧
      Function.Injective (fun S : A.powerset ↦ S.val.sum id) := by
  classical
  let a : J ⊕ (Fin (r + 1) ⊕ Unit) → ℕ := fun j ↦ (physicalWeights w M r j).toNat
  have hpos := physicalWeights_pos_le w hM r hw
  have hcast : ∀ j, (a j : ℤ) = physicalWeights w M r j := fun j ↦
    Int.toNat_of_nonneg (le_of_lt (hpos j).1)
  have hfree : NoTernaryRelation (fun j ↦ (a j : ℤ)) := by
    simp_rw [hcast]
    exact physical_noTernaryRelation w K charge hM r hkernel hlift hcharge hsep
  obtain ⟨hc, hinj⟩ := nat_image_sum_distinct a hfree
  refine ⟨Finset.univ.image a, ?_, ?_, ?_, hinj⟩
  · simpa [Fintype.card_sum, Nat.add_assoc] using hc
  · intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_Icc.mpr
    have hD : (0 : ℤ) < 2 ^ (r + 1) * M := by positivity
    have hDc := Int.toNat_of_nonneg (le_of_lt hD)
    have hj := hpos j
    have hjc := hcast j
    omega
  · exact Finset.mem_image.mpr ⟨Sum.inr (Sum.inr ()), Finset.mem_univ _, rfl⟩

/-- The exact cost cancellation of the physical lift. -/
lemma physical_ratio (m r : ℕ) (M : ℝ) :
    ((2 : ℝ) ^ (r + 1) * M) / 2 ^ (m + (r + 1) + 1) = M / 2 ^ (m + 1) := by
  simp only [pow_add, pow_one]
  field_simp


/-- One coordinate can obey an arbitrary external divisibility requirement
while making its relative cyclicization overhead as small as desired. -/
theorem exists_small_guard (S d B : ℕ) (hS : 0 < S) (hd : 0 < d)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r A : ℕ, 1 ≤ r ∧ S ∣ A ∧ 2 ^ r + B ≤ A ∧
      ((A * d + 1 : ℕ) : ℝ) < (1 + δ) * (2 : ℝ) ^ r * d := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt ((B + S + 1 : ℝ) / δ)
    (by norm_num : (1 : ℝ) < 2)
  have hpow : (B + S + 1 : ℝ) / δ < (2 : ℝ) ^ (r + 1) :=
    lt_of_lt_of_le hr (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r))
  have hbig : (B + S + 1 : ℝ) < (2 : ℝ) ^ (r + 1) * δ :=
    (div_lt_iff₀ hδ).mp hpow
  let A := guardScale S (2 ^ (r + 1)) B
  have hb := guardScale_bounds (B := B) hS (by positivity : 0 < (2 : ℕ) ^ (r + 1))
  refine ⟨r + 1, A, by omega, dvd_guardScale _ _ _, hb.1, ?_⟩
  have hAr : (A : ℝ) < (2 : ℝ) ^ (r + 1) + B + S := by exact_mod_cast hb.2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hAd := mul_lt_mul_of_pos_right hAr hdR
  have hbigd := mul_lt_mul_of_pos_right hbig hdR
  push_cast
  nlinarith only [hAd, hbigd, hd1]

/-- Successive choice of guard lengths.  The external factor is multiplied by
each newly chosen modulus before choosing the next coordinate; there is no
assumption that a common padding length will work. -/
theorem exists_guard_family (n : ℕ) :
    ∀ (d B : Fin n → ℕ) (S : ℕ) (δ : ℝ), 0 < S → (∀ i, 0 < d i) → 0 < δ →
      ∃ r A : Fin n → ℕ,
        (∀ i, 1 ≤ r i ∧ S ∣ A i ∧ 2 ^ r i + B i ≤ A i) ∧
        Pairwise (fun i j ↦ (A i * d i + 1).Coprime (A j * d j + 1)) ∧
        (∀ i, ((A i * d i + 1 : ℕ) : ℝ) < (1 + δ) * (2 : ℝ) ^ r i * d i) := by
  induction n with
  | zero =>
    intro d B S δ hS hd hδ
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ n ih =>
    intro d B S δ hS hd hδ
    obtain ⟨r0, A0, hr0, hSA0, hA0, hcost0⟩ := exists_small_guard S (d 0) (B 0) hS (hd 0) δ hδ
    let q0 := A0 * d 0 + 1
    obtain ⟨r, A, hA, hcop, hcost⟩ := ih (fun i ↦ d i.succ) (fun i ↦ B i.succ)
      (S * q0) δ (by dsimp [q0]; positivity) (fun i ↦ hd i.succ) hδ
    refine ⟨Fin.cases r0 r, Fin.cases A0 A, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨hr0, hSA0, hA0⟩
      · exact ⟨(hA j).1, dvd_trans (Nat.dvd_mul_right S q0) (hA j).2.1, (hA j).2.2⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (hij rfl)
        | succ j =>
          exact coprime_guard_of_dvd (dvd_trans (Nat.dvd_mul_left q0 S) (hA j).2.1)
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          exact (coprime_guard_of_dvd (d := d i.succ)
            (dvd_trans (Nat.dvd_mul_left q0 S) (hA i).2.1)).symm
        | succ j => exact hcop (fun h ↦ hij (congrArg Fin.succ h))
    · intro i
      exact Fin.cases hcost0 hcost i

lemma exists_small_power_overhead (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ n < 1 + η := by
  have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ n) 0 := by fun_prop
  have he := hc.eventually_lt continuousAt_const (show (1 + (0 : ℝ)) ^ n < 1 + η by simpa)
  obtain ⟨ε, hε, hbound⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨ε / 2, by positivity, hbound ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε / 2)]
  linarith

/-- Arbitrarily small total cyclicization overhead, in a division-free form.
The empty product is allowed, which is why no strict lower bound is asserted. -/
theorem exists_cyclic_guards_near (n : ℕ) (d B : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    {η : ℝ} (hη : 0 < η) :
    ∃ r A : Fin n → ℕ,
      (∀ i, 1 ≤ r i ∧ 2 ^ r i + B i ≤ A i) ∧
      Pairwise (fun i j ↦ (A i * d i + 1).Coprime (A j * d j + 1)) ∧
      ((∏ i, (A i * d i + 1) : ℕ) : ℝ) <
        (1 + η) * (2 : ℝ) ^ (∑ i, r i) * ∏ i, (d i : ℝ) := by
  classical
  obtain ⟨δ, hδ, hδn⟩ := exists_small_power_overhead n hη
  obtain ⟨r, A, hA, hcop, hcost⟩ := exists_guard_family n d B 1 δ (by decide) hd hδ
  refine ⟨r, A, fun i ↦ ⟨(hA i).1, (hA i).2.2⟩, hcop, ?_⟩
  have hprod : (0 : ℝ) < ∏ i, (d i : ℝ) :=
    Finset.prod_pos (fun i _ ↦ by exact_mod_cast hd i)
  calc
    ((∏ i, (A i * d i + 1) : ℕ) : ℝ) = ∏ i, ((A i * d i + 1 : ℕ) : ℝ) := by simp
    _ ≤ ∏ i, ((1 + δ) * (2 : ℝ) ^ r i * d i) :=
      Finset.prod_le_prod (fun i _ ↦ by positivity) (fun i _ ↦ (hcost i).le)
    _ = (1 + δ) ^ n * ((2 : ℝ) ^ (∑ i, r i) * ∏ i, (d i : ℝ)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum]
      ring
    _ < (1 + η) * ((2 : ℝ) ^ (∑ i, r i) * ∏ i, (d i : ℝ)) :=
      mul_lt_mul_of_pos_right hδn (mul_pos (by positivity) hprod)
    _ = (1 + η) * (2 : ℝ) ^ (∑ i, r i) * ∏ i, (d i : ℝ) := by ring


/-- Every ternary integer vector is the difference of two binary vectors. -/
lemma exists_bits_sub {J : Type*} (e : J → ℤ) (he : ∀ j, |e j| ≤ 1) :
    ∃ x y : J → ℤ, (∀ j, IsBit (x j)) ∧ (∀ j, IsBit (y j)) ∧ e = x - y := by
  refine ⟨fun j ↦ max (e j) 0, fun j ↦ max (-e j) 0, ?_, ?_, ?_⟩
  · intro j
    have h := abs_le.mp (he j)
    dsimp only [IsBit]
    constructor <;> omega
  · intro j
    have h := abs_le.mp (he j)
    dsimp only [IsBit]
    constructor <;> omega
  · funext j
    change e j = max (e j) 0 - max (-e j) 0
    omega

/-- Injectivity on the *output* binary set, not injectivity on the input cube,
is exactly the hypothesis needed to rule out new ternary kernel elements. -/
theorem ternary_kernel_of_output_injective {I J G : Type*} [Fintype J] [AddCommGroup G]
    (P : Matrix I J ℤ) (φ : (I → ℤ) →+ G)
    (hinj : ∀ x y, (∀ j, IsBit (x j)) → (∀ j, IsBit (y j)) →
      φ (P.mulVec x) = φ (P.mulVec y) → P.mulVec x = P.mulVec y)
    (e : J → ℤ) (he : ∀ j, |e j| ≤ 1) (hzero : φ (P.mulVec e) = 0) :
    P.mulVec e = 0 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_bits_sub e he
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hzero
  rw [Matrix.mulVec_sub, hinj x y hx hy hzero, sub_self]

/-- Integer CRT idempotent lifts.  Keeping the integer row, rather than
pointwise reducing its values, makes later coherent lifts automatic. -/
theorem exists_crt_integer_row {C : Type*} [Fintype C] (q : C → ℕ)
    (hq : ∀ i, 0 < q i) (hcop : Pairwise (fun i j ↦ (q i).Coprime (q j))) :
    ∃ c : C → ℤ, ∀ v : C → ℤ,
      ((∏ i, q i : ℕ) : ℤ) ∣ rowForm c v ↔ ∀ i, (q i : ℤ) ∣ v i := by
  classical
  let M := ∏ i, q i
  let E := ZMod.prodEquivPi q hcop
  have hM : 0 < M := Finset.prod_pos (fun i _ ↦ hq i)
  let : NeZero M := ⟨ne_of_gt hM⟩
  let c : C → ℤ := fun i ↦ (E.symm (Pi.single i 1)).val
  have hci (i : C) : E ((c i : ℤ) : ZMod M) = Pi.single i 1 := by
    dsimp [c]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, E.apply_symm_apply]
  refine ⟨c, fun v ↦ ?_⟩
  have hv : E ((rowForm c v : ℤ) : ZMod M) = (fun i ↦ (v i : ZMod (q i))) := by
    simp only [rowForm, Int.cast_sum, Int.cast_mul, map_sum, map_mul, hci, map_intCast]
    ext i
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne (Ne.symm hji)]
    · simp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← E.map_eq_zero_iff, hv, funext_iff]
  simp only [Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma rowForm_rows_comp {C J : Type*} [Fintype C] [Fintype J]
    (c : C → ℤ) (y : C → J → ℤ) (e : J → ℤ) :
    rowForm (fun j ↦ rowForm c (fun i ↦ y i j)) e =
      rowForm c (fun i ↦ rowForm (y i) e) := by
  simp only [rowForm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The actual integer matrix rows after appending independent binary guards. -/
def guardedRows {C J : Type*} [DecidableEq C] (y : C → J → ℤ)
    (A r : C → ℕ) (i : C) : J ⊕ (Σ i, Fin (r i)) → ℤ
  | Sum.inl j => (A i : ℤ) * y i j
  | Sum.inr ⟨k, j⟩ => if k = i then 2 ^ (j : ℕ) else 0

lemma rowForm_guardedRows {C J : Type*} [Fintype C] [Fintype J] [DecidableEq C]
    (y : C → J → ℤ) (A r : C → ℕ) (i : C) (e : J ⊕ (Σ i, Fin (r i)) → ℤ) :
    rowForm (guardedRows y A r i) e =
      (A i : ℤ) * rowForm (y i) (fun j ↦ e (Sum.inl j)) +
      binaryValue (fun j ↦ e (Sum.inr ⟨i, j⟩)) := by
  simp [rowForm, guardedRows, binaryValue, Fintype.sum_sum_type, Fintype.sum_sigma,
    ite_mul, Finset.mul_sum, mul_assoc]

/-- Guarded matrix kernel preservation stated on every individual appended
binary bit, not only on its packed integer value. -/
theorem guarded_rows_kernel_iff {C J : Type*} [Fintype C] [Fintype J] [DecidableEq C]
    (y : C → J → ℤ) (d B A r : C → ℕ) (K : (J → ℤ) → Prop)
    (hd : ∀ i, 0 < d i)
    (hR : ∀ i, (∑ j, |y i j|) < ((B i : ℤ) + 1) * d i)
    (hA : ∀ i, 2 ^ r i + B i ≤ A i)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) → (∀ i, (d i : ℤ) ∣ rowForm (y i) e) → K e)
    (hlift : ∀ e, K e → ∀ i, rowForm (y i) e = 0)
    (e : J ⊕ (Σ i, Fin (r i)) → ℤ) (he : ∀ j, |e j| ≤ 1) :
    (∀ i, ((A i * d i + 1 : ℕ) : ℤ) ∣ rowForm (guardedRows y A r i) e) ↔
      K (fun j ↦ e (Sum.inl j)) ∧ ∀ i j, e (Sum.inr ⟨i, j⟩) = 0 := by
  have hcore := guarded_kernel_iff y (fun i ↦ (d i : ℤ)) (fun i ↦ (2 : ℤ) ^ r i)
    (fun i ↦ (B i : ℤ)) (fun i ↦ (A i : ℤ)) K
    (fun i ↦ by exact_mod_cast hd i)
    (fun i ↦ by have := pow_pos (by norm_num : (0 : ℤ) < 2) (r i); omega)
    (fun i ↦ by positivity) hR (fun i ↦ by exact_mod_cast hA i)
    hkernel hlift (fun j ↦ e (Sum.inl j)) (fun i ↦ binaryValue (fun j ↦ e (Sum.inr ⟨i, j⟩)))
    (fun j ↦ he (Sum.inl j)) (fun i ↦ abs_binaryValue_lt _ (fun j ↦ he (Sum.inr ⟨i, j⟩)))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, rowForm_guardedRows]
  rw [hcore]
  constructor
  · rintro ⟨hK, hp⟩
    refine ⟨hK, fun i j ↦ ?_⟩
    exact congrFun (binaryValue_eq_zero _ (fun j ↦ he (Sum.inr ⟨i, j⟩)) (congrFun hp i)) j
  · rintro ⟨hK, hp⟩
    refine ⟨hK, funext fun i ↦ ?_⟩
    simp [binaryValue, rowForm, hp]


/-- The original kernel, with zero coefficients on all the newly appended bits. -/
def PaddedKernel {C J : Type*} (r : C → ℕ) (K : (J → ℤ) → Prop)
    (e : J ⊕ (Σ i, Fin (r i)) → ℤ) : Prop :=
  K (fun j ↦ e (Sum.inl j)) ∧ ∀ i j, e (Sum.inr ⟨i, j⟩) = 0

/-- Generic finite-product-to-cyclic encoding, including arbitrarily small cost
and coherent integer weights.  All statements about the kernel are explicitly
restricted to ternary inputs; the final integer-lift identity is unconditional
on the specified padded kernel. -/
theorem exists_cyclic_encoding_of_rows {J : Type*} [Fintype J]
    (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (y : Fin n → J → ℤ) (K : (J → ℤ) → Prop)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) → (∀ i, (d i : ℤ) ∣ rowForm (y i) e) → K e)
    (hlift : ∀ e, K e → ∀ i, rowForm (y i) e = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (r : Fin n → ℕ) (M : ℕ) (w : J ⊕ (Σ i, Fin (r i)) → ℤ),
      (∀ i, 1 ≤ r i) ∧ 0 < M ∧
      2 ^ (∑ i, r i) * (∏ i, d i) ≤ M ∧
      (M : ℝ) < (1 + η) * (2 : ℝ) ^ (∑ i, r i) * ∏ i, (d i : ℝ) ∧
      (∀ e, (∀ j, |e j| ≤ 1) → ((M : ℤ) ∣ rowForm w e ↔ PaddedKernel r K e)) ∧
      (∀ e, PaddedKernel r K e → rowForm w e = 0) := by
  classical
  let R : Fin n → ℤ := fun i ↦ ∑ j, |y i j|
  let B : Fin n → ℕ := fun i ↦ (R i / (d i : ℤ)).toNat
  have hBcast (i : Fin n) : (B i : ℤ) = R i / (d i : ℤ) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (Finset.sum_nonneg (fun j _ ↦ abs_nonneg _))
      (by positivity))
  have hR : ∀ i, (∑ j, |y i j|) < ((B i : ℤ) + 1) * d i := by
    intro i
    rw [hBcast]
    exact Int.lt_ediv_add_one_mul_self (R i) (by exact_mod_cast hd i)
  obtain ⟨r, A, hA, hcop, hcost⟩ := exists_cyclic_guards_near n d B hd hη
  let q : Fin n → ℕ := fun i ↦ A i * d i + 1
  have hq : ∀ i, 0 < q i := fun i ↦ by dsimp [q]; omega
  let M := ∏ i, q i
  have hM : 0 < M := Finset.prod_pos (fun i _ ↦ hq i)
  obtain ⟨c, hc⟩ := exists_crt_integer_row q hq hcop
  let w : J ⊕ (Σ i, Fin (r i)) → ℤ := fun j ↦ rowForm c (fun i ↦ guardedRows y A r i j)
  refine ⟨r, M, w, fun i ↦ (hA i).1, hM, ?_, hcost, ?_, ?_⟩
  · calc
      2 ^ (∑ i, r i) * (∏ i, d i) = ∏ i, (2 ^ r i * d i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ i, q i := by
        apply Finset.prod_le_prod (fun i _ ↦ Nat.zero_le _)
        intro i _
        have h := Nat.mul_le_mul_right (d i) ((Nat.le_add_right _ _).trans (hA i).2)
        dsimp [q]
        omega
  · intro e he
    change (M : ℤ) ∣ rowForm (fun j ↦ rowForm c (fun i ↦ guardedRows y A r i j)) e ↔ _
    rw [rowForm_rows_comp, hc]
    exact guarded_rows_kernel_iff y d B A r K hd hR (fun i ↦ (hA i).2) hkernel hlift e he
  · intro e hK
    have hz : ∀ i, rowForm (guardedRows y A r i) e = 0 := by
      intro i
      rw [rowForm_guardedRows, hlift _ hK.1 i]
      simp [binaryValue, rowForm, hK.2]
    change rowForm (fun j ↦ rowForm c (fun i ↦ guardedRows y A r i j)) e = 0
    rw [rowForm_rows_comp]
    simp_rw [hz]
    simp [rowForm]

/-- Adding zero-coefficient padding does not change the cardinality charge. -/
lemma padded_sum {C J : Type*} [Fintype C] [Fintype J] (r : C → ℕ)
    (e : J ⊕ (Σ i, Fin (r i)) → ℤ) (h : ∀ i j, e (Sum.inr ⟨i, j⟩) = 0) :
    (∑ j, e j) = ∑ j, e (Sum.inl j) := by
  rw [Fintype.sum_sum_type]
  simp [h]

lemma padded_ne_zero {C J : Type*} (r : C → ℕ)
    (e : J ⊕ (Σ i, Fin (r i)) → ℤ) (h : ∀ i j, e (Sum.inr ⟨i, j⟩) = 0)
    (hne : e ≠ 0) : (fun j ↦ e (Sum.inl j)) ≠ 0 := by
  intro hz
  apply hne
  funext j
  rcases j with j | ⟨i, j⟩
  · exact congrFun hz j
  · exact h i j

/-- A packaged physical lift with its exact normalized maximum. -/
theorem exists_physical_sumDistinct_set {J : Type*} [Fintype J]
    (w : J → ℤ) (K : (J → ℤ) → Prop) (charge : (J → ℤ) → ℤ)
    {M : ℤ} (hM : 0 < M)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) → M ∣ rowForm w e → K e)
    (hlift : ∀ e, K e → rowForm w e = 0)
    (hcharge : ∀ e, K e → (∑ j, e j) = -2 * charge e)
    (hsep : ∀ e, (∀ j, |e j| ≤ 1) → K e → e ≠ 0 → 2 ≤ |charge e|) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.Icc 1 N ∧ N ∈ A ∧
      Function.Injective (fun S : A.powerset ↦ S.val.sum id) ∧
      (N : ℝ) / 2 ^ A.card = (M : ℝ) / 2 ^ (Fintype.card J + 1) := by
  obtain ⟨r, hr⟩ := exists_physical_scale w hM
  obtain ⟨A, hcard, hbound, hmax, hinj⟩ :=
    physical_sumDistinct_set w K charge hM r hkernel hlift hcharge hsep hr
  have hD : (0 : ℤ) < 2 ^ (r + 1) * M := by positivity
  have hDc := Int.toNat_of_nonneg (le_of_lt hD)
  refine ⟨(2 ^ (r + 1) * M).toNat, A, by omega, hbound, hmax, hinj, ?_⟩
  have hcast : ((2 ^ (r + 1) * M).toNat : ℝ) = (2 : ℝ) ^ (r + 1) * (M : ℝ) := by
    exact_mod_cast hDc
  rw [hcast, hcard]
  exact physical_ratio (Fintype.card J) r (M : ℝ)


/-- End-to-end conditional bridge from specified finite abelian coordinate
rows and a separated cardinality charge to a genuine positive-natural DSS set. -/
theorem rows_to_sumDistinct {J : Type*} [Fintype J]
    (n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (y : Fin n → J → ℤ) (K : (J → ℤ) → Prop) (charge : (J → ℤ) → ℤ)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) → (∀ i, (d i : ℤ) ∣ rowForm (y i) e) → K e)
    (hlift : ∀ e, K e → ∀ i, rowForm (y i) e = 0)
    (hcharge : ∀ e, K e → (∑ j, e j) = -2 * charge e)
    (hsep : ∀ e, (∀ j, |e j| ≤ 1) → K e → e ≠ 0 → 2 ≤ |charge e|)
    {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.Icc 1 N ∧ N ∈ A ∧
      Function.Injective (fun S : A.powerset ↦ S.val.sum id) ∧
      (∏ i, (d i : ℝ)) / 2 ^ (Fintype.card J + 1) ≤ (N : ℝ) / 2 ^ A.card ∧
      (N : ℝ) / 2 ^ A.card < (1 + η) * (∏ i, (d i : ℝ)) / 2 ^ (Fintype.card J + 1) := by
  classical
  obtain ⟨r, M, w, _, hM, hlow, hupp, hker, hcoherent⟩ :=
    exists_cyclic_encoding_of_rows n d hd y K hkernel hlift hη
  let charge' (e : J ⊕ (Σ i, Fin (r i)) → ℤ) := charge (fun j ↦ e (Sum.inl j))
  have hcharge' : ∀ e, PaddedKernel r K e → (∑ j, e j) = -2 * charge' e := by
    intro e hK
    rw [padded_sum r e hK.2]
    exact hcharge _ hK.1
  have hsep' : ∀ e, (∀ j, |e j| ≤ 1) → PaddedKernel r K e → e ≠ 0 → 2 ≤ |charge' e| := by
    intro e he hK hne
    exact hsep _ (fun j ↦ he (Sum.inl j)) hK.1 (padded_ne_zero r e hK.2 hne)
  obtain ⟨N, A, hN, hbound, hmax, hinj, heq⟩ :=
    exists_physical_sumDistinct_set w (PaddedKernel r K) charge'
      (by exact_mod_cast hM) (fun e he hdiv ↦ (hker e he).mp hdiv)
      hcoherent hcharge' hsep'
  have heq' : (N : ℝ) / 2 ^ A.card =
      (M : ℝ) / 2 ^ (Fintype.card J + (∑ i, r i) + 1) := by
    simpa only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Int.cast_natCast] using heq
  have hpow : (2 : ℝ) ^ (Fintype.card J + (∑ i, r i) + 1) =
      (2 : ℝ) ^ (∑ i, r i) * 2 ^ (Fintype.card J + 1) := by
    rw [show Fintype.card J + (∑ i, r i) + 1 = (∑ i, r i) + (Fintype.card J + 1) by omega,
      pow_add]
  have hX : (0 : ℝ) < 2 ^ (∑ i, r i) := by positivity
  have hY : (0 : ℝ) < 2 ^ (Fintype.card J + 1) := by positivity
  have hlowR : (2 : ℝ) ^ (∑ i, r i) * (∏ i, (d i : ℝ)) ≤ (M : ℝ) := by exact_mod_cast hlow
  have hl : (∏ i, (d i : ℝ)) ≤ (M : ℝ) / 2 ^ (∑ i, r i) :=
    (le_div_iff₀ hX).mpr (by nlinarith only [hlowR])
  have hu : (M : ℝ) / 2 ^ (∑ i, r i) < (1 + η) * (∏ i, (d i : ℝ)) :=
    (div_lt_iff₀ hX).mpr (by nlinarith only [hupp])
  refine ⟨N, A, hN, hbound, hmax, hinj, ?_, ?_⟩
  · rw [heq', hpow]
    simpa only [div_div] using div_le_div_of_nonneg_right hl hY.le
  · rw [heq', hpow]
    simpa only [div_div] using div_lt_div_of_pos_right hu hY

/-- Fin-indexed coordinates, convenient for successive guard construction. -/
theorem finite_abelian_fin_coordinates (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (n : ℕ) (d : Fin n → ℕ),
      (∀ i, 1 < d i) ∧ Nonempty (G ≃+ ((i : Fin n) → ZMod (d i))) ∧
      Nat.card G = ∏ i, d i := by
  classical
  obtain ⟨C, hC, d, hd, ⟨E⟩, _⟩ := finite_abelian_coordinates G
  let e := (Fintype.equivFin C).symm
  let F : ((i : C) → ZMod (d i)) ≃+ ((i : Fin (Fintype.card C)) → ZMod (d (e i))) :=
    { (Equiv.piCongrLeft (fun i ↦ ZMod (d i)) e).symm with
      map_add' := by intros; rfl }
  let E' := E.trans F
  refine ⟨Fintype.card C, fun i ↦ d (e i), fun i ↦ hd (e i), ⟨E'⟩, ?_⟩
  rw [Nat.card_congr E'.toEquiv, Nat.card_pi]
  simp only [Nat.card_zmod]

/-- Generic finite-abelian-code to physical-DSS bridge.  The tree construction
is deliberately NOT assumed here: callers must prove output-code injectivity,
the exact cardinality-charge identity, and separation of every nonzero ternary
kernel vector.  Subject to those explicit hypotheses, the cost is arbitrarily
close to `|G| / 2^(number of original bits + 1)`.

The lower bound is weak to cover the trivial-group/empty-coordinate case. -/
theorem finite_abelian_to_sumDistinct {I J G : Type*} [Fintype I] [Fintype J]
    [AddCommGroup G] [Finite G] (P : Matrix I J ℤ) (φ : (I → ℤ) →+ G)
    (hinj : ∀ x y, (∀ j, IsBit (x j)) → (∀ j, IsBit (y j)) →
      φ (P.mulVec x) = φ (P.mulVec y) → P.mulVec x = P.mulVec y)
    (charge : (J → ℤ) → ℤ)
    (hcharge : ∀ e, P.mulVec e = 0 → (∑ j, e j) = -2 * charge e)
    (hsep : ∀ e, (∀ j, |e j| ≤ 1) → P.mulVec e = 0 → e ≠ 0 → 2 ≤ |charge e|)
    {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.Icc 1 N ∧ N ∈ A ∧
      Function.Injective (fun S : A.powerset ↦ S.val.sum id) ∧
      (Nat.card G : ℝ) / 2 ^ (Fintype.card J + 1) ≤ (N : ℝ) / 2 ^ A.card ∧
      (N : ℝ) / 2 ^ A.card < (1 + η) * (Nat.card G : ℝ) / 2 ^ (Fintype.card J + 1) := by
  classical
  obtain ⟨n, d, hd, ⟨E⟩, hcard⟩ := finite_abelian_fin_coordinates G
  have hd0 : ∀ i, 0 < d i := fun i ↦ lt_trans Nat.zero_lt_one (hd i)
  obtain ⟨Y, hY⟩ := exists_integer_matrix_lift d (fun i ↦ ne_of_gt (hd0 i)) E φ
  have hker : ∀ e, (∀ j, |e j| ≤ 1) →
      (∀ i, (d i : ℤ) ∣ rowForm ((Y * P) i) e) → P.mulVec e = 0 := by
    intro e he hdiv
    apply ternary_kernel_of_output_injective P φ hinj e he
    apply E.injective
    rw [map_zero]
    ext i
    have hy := hY (P.mulVec e) i
    rw [Matrix.mulVec_mulVec] at hy
    exact hy.symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdiv i))
  have hcoherent : ∀ e, P.mulVec e = 0 → ∀ i, rowForm ((Y * P) i) e = 0 := by
    intro e he i
    change ((Y * P).mulVec e) i = 0
    rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero]
    rfl
  have h := rows_to_sumDistinct n d hd0 (Y * P) (fun e ↦ P.mulVec e = 0) charge
    hker hcoherent hcharge hsep hη
  simpa only [hcard, Nat.cast_prod] using h


/-- The finite-instance companion to `card_quotient_range_mulVec`.  Thus a
nonsingular integer matrix supplies both the finite group and its exact order
without manually extracting Smith transformation matrices. -/
theorem finite_quotient_range_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℤ) (hL : L.det ≠ 0) :
    Finite ((I → ℤ) ⧸ LinearMap.range L.mulVecLin) :=
  Submodule.finiteQuotientOfFreeOfRankEq _
    (LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_of_det_ne_zero hL))

/-- The reverse interface for tree/lattice proofs which naturally establish
exact ternary kernels before they establish binary-output injectivity. -/
theorem output_injective_of_ternary_kernel {I J G : Type*} [Fintype J] [AddCommGroup G]
    (P : Matrix I J ℤ) (φ : (I → ℤ) →+ G)
    (hkernel : ∀ e, (∀ j, |e j| ≤ 1) → φ (P.mulVec e) = 0 → P.mulVec e = 0) :
    ∀ x y, (∀ j, IsBit (x j)) → (∀ j, IsBit (y j)) →
      φ (P.mulVec x) = φ (P.mulVec y) → P.mulVec x = P.mulVec y := by
  intro x y hx hy hxy
  have hφ : φ (P.mulVec (x - y)) = 0 := by
    rw [Matrix.mulVec_sub, map_sub, hxy, sub_self]
  have hP := hkernel (x - y) (fun j ↦ abs_sub_le_one_of_isBit (hx j) (hy j)) hφ
  rwa [Matrix.mulVec_sub, sub_eq_zero] at hP

end Erdos1.Encoding
