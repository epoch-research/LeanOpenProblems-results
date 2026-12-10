import FormalConjecturesUtil

/-!
# Boundary interpolation for the spherical two-dimensional motion packets

Use the complex quaternion boundary points `(1-I*b)*(1-I*a)`.  The real
quaternion `a` and `b` are pure units.  An off-antipodal boundary point,
normalized to scalar coordinate `1`, specifies its ordered pair uniquely:
its right and left eigenvalues at the two sites are both `I`, and a nonzero
difference of real quaternion sites remains invertible after complexification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Quaternion BigOperators Polynomial
open MvPolynomial

namespace Erdos1083.SphericalSection

abbrev A := ℍ[ℝ]
abbrev Q := ℍ[ℂ]
abbrev V := Fin 4 → ℂ
abbrev R := MvPolynomial (Fin 4) ℂ

/-- Complexification of a real quaternion. -/
def lift : A →+* Q where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] theorem lift_re (a : A) : (lift a).re = a.re := rfl
@[simp] theorem lift_imI (a : A) : (lift a).imI = a.imI := rfl
@[simp] theorem lift_imJ (a : A) : (lift a).imJ = a.imJ := rfl
@[simp] theorem lift_imK (a : A) : (lift a).imK = a.imK := rfl

/-- The scalar imaginary unit of the field, not a quaternion basis vector. -/
abbrev ii : Q := (Complex.I : ℂ)

theorem ii_sq : ii * ii = -1 := by
  rw [← Quaternion.coe_mul, Complex.I_mul_I]; simp

theorem ii_comm (x : Q) : ii * x = x * ii := Quaternion.coe_commutes ..

/-- Physical sites satisfy `a^2 = -1`; the two real purity conditions later
justify the affine chart and line direction. -/
def Good (a : A) : Prop := a.re = 0 ∧ Quaternion.normSq a = 1

theorem Good.sq {a : A} (h : Good a) : a * a = -1 := by
  have ha : a.im = a := Quaternion.ext _ _ h.1.symm rfl rfl rfl
  simpa [ha, pow_two, h.2] using Quaternion.im_sq a

theorem Good.lift_sq {a : A} (h : Good a) : lift a * lift a = -1 := by
  rw [← map_mul, h.sq]; simp

def boundaryFactor (a : A) : Q := 1 - ii * lift a

private theorem factor_right {a : A} (h : Good a) :
    boundaryFactor a * lift a = boundaryFactor a * ii := by
  have e := ii_comm (lift a)
  simp only [boundaryFactor, sub_mul, one_mul, mul_assoc, h.lift_sq]
  rw [← e, ← mul_assoc, ii_sq, mul_neg_one ii, neg_one_mul (lift a), sub_neg_eq_add, sub_neg_eq_add, add_comm]

private theorem factor_left {a : A} (h : Good a) :
    lift a * boundaryFactor a = ii * boundaryFactor a := by
  simp only [boundaryFactor, mul_sub, mul_one]
  rw [← mul_assoc, ← ii_comm, mul_assoc, h.lift_sq, ← mul_assoc, ii_sq, mul_neg_one ii, neg_one_mul (lift a), sub_neg_eq_add, sub_neg_eq_add, add_comm]

/-- Unnormalized null point on the packet. -/
def raw (a b : A) : Q := boundaryFactor b * boundaryFactor a

private theorem raw_right {a b : A} (h : Good a) : raw a b * lift a = raw a b * ii := by
  simp only [raw, mul_assoc, factor_right h]

private theorem raw_left {a b : A} (h : Good b) : lift b * raw a b = ii * raw a b := by
  simp only [raw, ← mul_assoc, factor_left h]

/-- Formula exhibiting the packet as an affine line, also at the complex
boundary parameter `-I`. -/
theorem raw_expand (a b : A) : raw a b = lift (1 - b*a) + (-ii) * lift (a+b) := by
  simp only [raw, boundaryFactor, sub_mul, mul_sub, mul_one, one_mul, map_sub, map_one,
    map_add, map_mul]
  have h : ii * lift b * (ii * lift a) = -(lift b * lift a) := by
    rw [← mul_assoc, mul_assoc ii (lift b), ← ii_comm, ← mul_assoc, ii_sq, neg_one_mul (lift b), neg_mul (lift b) (lift a)]
  rw [h, neg_mul ii (lift a + lift b), mul_add]; abel

@[simp] theorem raw_re {a b : A} (ha : Good a) (hb : Good b) :
    (raw a b).re = ((1 - b*a).re : ℝ) := by
  rw [raw_expand]; simp [ii, ha.1, hb.1]

/-- If there is no antipodal pair, the real scalar chart is defined. -/
theorem denom_pos {a b : A} (ha : Good a) (hb : Good b) (h : b ≠ -a) :
    0 < (1 - b*a).re := by
  have hpos : 0 < Quaternion.normSq (a+b) := lt_of_le_of_ne Quaternion.normSq_nonneg
    (Ne.symm (Quaternion.normSq_ne_zero.mpr (by intro H; exact h (by simpa using eq_neg_of_add_eq_zero_right H))))
  have A := ha.2; have B := hb.2
  simp only [Quaternion.normSq_def', Quaternion.re_add, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, ha.1, hb.1] at A B hpos
  simp [ha.1, hb.1]; nlinarith

def den (a b : A) : ℂ := ((1 - b*a).re : ℝ)

def packet (a b : A) (t : ℂ) : Q := ((den a b)⁻¹ : ℂ) • (lift (1 - b*a) + (t : Q) * lift (a+b))

def boundary (a b : A) : Q := (den a b)⁻¹ • raw a b

theorem packet_boundary (a b : A) : packet a b (-Complex.I) = boundary a b := by
  simp only [boundary, packet, raw_expand, Quaternion.coe_neg]

@[simp] theorem boundary_re {a b : A} (ha : Good a) (hb : Good b) (hn : den a b ≠ 0) :
    (boundary a b).re = 1 := by
  change (den a b)⁻¹ * (raw a b).re = 1
  rw [raw_re ha hb]; exact inv_mul_cancel₀ hn

private theorem boundary_ne {a b : A} (ha : Good a) (hb : Good b) (hn : den a b ≠ 0) :
    boundary a b ≠ 0 := by
  intro h; have H := congrArg (fun q : Q => q.re) h; simp [ha,hb,hn] at H

@[simp] theorem boundary_right {a b : A} (ha : Good a) : boundary a b * lift a = boundary a b * ii := by
  simp only [boundary, ← Quaternion.coe_mul_eq_smul, mul_assoc, raw_right ha]

@[simp] theorem boundary_left {a b : A} (hb : Good b) : lift b * boundary a b = ii * boundary a b := by
  simp only [boundary, ← Quaternion.coe_mul_eq_smul, ← mul_assoc]
  rw [← Quaternion.coe_commutes, ← Quaternion.coe_commutes (den a b)⁻¹ ii, mul_assoc, mul_assoc, raw_left hb]

private theorem defect_right_ne {a b c : A} (ha : Good a) (hb : Good b) (hn : den a b ≠ 0) (hc : c ≠ a) :
    boundary a b * (lift c - ii) ≠ 0 := by
  intro H
  have hz : boundary a b * lift (c - a) = 0 := by
    simpa [map_sub, mul_sub, boundary_right ha] using H
  have hu : IsUnit (lift (c-a)) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc)).map lift
  exact boundary_ne ha hb hn (hu.mul_left_eq_zero.mp hz)

private theorem defect_left_ne {a b c : A} (ha : Good a) (hb : Good b) (hn : den a b ≠ 0) (hc : c ≠ b) :
    (lift c - ii) * boundary a b ≠ 0 := by
  intro H
  have hz : lift (c - b) * boundary a b = 0 := by
    simpa [map_sub, sub_mul, boundary_left hb] using H
  have hu : IsUnit (lift (c-b)) := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc)).map lift
  exact boundary_ne ha hb hn (hu.mul_right_eq_zero.mp hz)

/-- Coordinate map used for ambient polynomials. Scalar-first, then `i,j,k`. -/
def coords : Q ≃ₗ[ℂ] V := QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)

private def linPoly (L : V →ₗ[ℂ] ℂ) : R :=
  ∑ i, L (Pi.single i 1) • X i

private theorem eval_linPoly (L : V →ₗ[ℂ] ℂ) (v : V) : eval v (linPoly L) = L v := by
  have hv : ∑ i, v i • (Pi.single i 1 : V) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_rhs => rw [← hv]
  simp only [linPoly, map_sum, map_smul, smul_eq_mul]
  simp [Algebra.smul_def, mul_comm]

private theorem linPoly_deg (L : V →ₗ[ℂ] ℂ) : (linPoly L).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ => ?_)
  exact (totalDegree_smul_le ..).trans (le_of_eq (totalDegree_X i))

private def rightM (a : Q) : Q →ₗ[ℂ] Q where
  toFun b := b * a
  map_add' := fun _ _ => add_mul ..
  map_smul' s b := by
    change (s • b) * a = s • (b * a)
    simp only [← Quaternion.coe_mul_eq_smul, mul_assoc]

private def leftM (a : Q) : Q →ₗ[ℂ] Q where
  toFun b := a * b
  map_add' := fun _ _ => mul_add ..
  map_smul' s b := by
    change a * (s • b) = s • (a * b)
    simp only [← Quaternion.coe_mul_eq_smul, ← mul_assoc]
    rw [Quaternion.coe_commutes]

private theorem coordWitness (T : Q →ₗ[ℂ] Q) (q : Q) (h : T q ≠ 0) :
    ∃ f : R, f.totalDegree ≤ 1 ∧ eval (coords q) f ≠ 0 ∧
      ∀ w, T w = 0 → eval (coords w) f = 0 := by
  have H : coords (T q) ≠ 0 := by simpa using h
  obtain ⟨i, hi⟩ : ∃ i, coords (T q) i ≠ 0 := by contrapose! H; exact funext H
  let L : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (coords.toLinearMap.comp (T.comp coords.symm.toLinearMap))
  refine ⟨linPoly L, linPoly_deg L, ?_, ?_⟩
  · simpa [eval_linPoly,L] using hi
  · intro w hw; simp [eval_linPoly,L,hw]

/-- Lagrange interpolation on the complex boundary of the motion-line family. -/
theorem exists_separator (S T : Finset A) (ha : ∀ a ∈ S, Good a)
    (hb : ∀ b ∈ T, Good b) (hn : ∀ a ∈ S, ∀ b ∈ T, den a b ≠ 0)
    {a b : A} (haS : a ∈ S) (hbT : b ∈ T) :
    ∃ f : R, f.totalDegree ≤ S.card + T.card ∧
      eval (coords (boundary a b)) f ≠ 0 ∧
      ∀ a' ∈ S, ∀ b' ∈ T, (a',b') ≠ (a,b) → eval (coords (boundary a' b')) f = 0 := by
  classical
  let q := boundary a b
  have hA : ∀ a' ∈ S.erase a, ∃ f : R, f.totalDegree ≤ 1 ∧ eval (coords q) f ≠ 0 ∧
      ∀ b' ∈ T, eval (coords (boundary a' b')) f = 0 := by
    intro c hc
    obtain ⟨f, hd, hq, hf⟩ := coordWitness (rightM (lift c - ii)) q
      (defect_right_ne (ha a haS) (hb b hbT) (hn a haS b hbT) (Finset.ne_of_mem_erase hc))
    exact ⟨f, hd, hq, fun d _ => hf _ (by simp [rightM,mul_sub, boundary_right (ha _ (Finset.mem_of_mem_erase hc))])⟩
  have hB : ∀ b' ∈ T.erase b, ∃ f : R, f.totalDegree ≤ 1 ∧ eval (coords q) f ≠ 0 ∧
      ∀ a' ∈ S, eval (coords (boundary a' b')) f = 0 := by
    intro c hc
    obtain ⟨f, hd, hq, hf⟩ := coordWitness (leftM (lift c - ii)) q
      (defect_left_ne (ha a haS) (hb b hbT) (hn a haS b hbT) (Finset.ne_of_mem_erase hc))
    exact ⟨f, hd, hq, fun d _ => hf _ (by simp [leftM,sub_mul, boundary_left (hb _ (Finset.mem_of_mem_erase hc))])⟩
  choose! f hf₁ hf₂ hf₃ using hA
  choose! g hg₁ hg₂ hg₃ using hB
  refine ⟨(∏ x ∈ S.erase a, f x) * (∏ y ∈ T.erase b, g y), ?_, ?_, ?_⟩
  · apply (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 hf₁).trans (by simp [Finset.card_erase_le]))
    · exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 hg₁).trans (by simp [Finset.card_erase_le]))
  · simp only [map_mul, map_prod]; exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr hf₂) (Finset.prod_ne_zero_iff.mpr hg₂)
  · intro c hc d hd hne; simp only [map_mul, map_prod, mul_eq_zero]
    by_cases hca : c = a
    · have hdb : d ≠ b := by rintro rfl; exact hne (by rw [hca])
      have hmem := Finset.mem_erase.mpr ⟨hdb,hd⟩
      exact Or.inr (Finset.prod_eq_zero hmem (hg₃ _ hmem c hc))
    · have hmem := Finset.mem_erase.mpr ⟨hca,hc⟩
      exact Or.inl (Finset.prod_eq_zero hmem (hf₃ _ hmem d hd))

/-- The homogeneous norm polynomial; it vanishes at the chosen rank-one boundary
point of each line, but is not identically zero on a packet. -/
def normPoly : R := ∑ i : Fin 4, (X i)^2

private theorem normPoly_deg : normPoly.totalDegree ≤ 2 := by
  apply (totalDegree_finsetSum ..).trans (Finset.sup_le fun i _ => ?_)
  simp [totalDegree_X_pow]

theorem eval_normPoly (q : Q) : eval (coords q) normPoly = Quaternion.normSq q := by
  simp [normPoly, Fin.sum_univ_four, Quaternion.normSq_def']; rfl

private theorem boundary_norm {a b : A} (ha : Good a) : Quaternion.normSq (boundary a b) = 0 := by
  have hi : Quaternion.normSq ii = -1 := by rw [Quaternion.normSq_coe, Complex.I_sq]
  have h1 : Quaternion.normSq (lift a) = 1 := by
    simpa only [Quaternion.normSq_def',lift_re,lift_imI,lift_imJ,lift_imK,
      ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_one] using congrArg Complex.ofReal ha.2
  have H := congrArg Quaternion.normSq (@boundary_right a b ha)
  simp only [map_mul, h1, hi, mul_one, mul_neg_one] at H
  linear_combination H / 2

def param (a b : A) : Fin 4 → ℂ[X] := fun i =>
  Polynomial.C ((den a b)⁻¹ * coords (lift (1-b*a)) i) +
    Polynomial.X * Polynomial.C ((den a b)⁻¹ * coords (lift (a+b)) i)

private theorem eval_param (a b : A) (t : ℂ) (i : Fin 4) :
    Polynomial.eval t (param a b i) = coords (packet a b t) i := by
  simp only [param, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, packet, Quaternion.coe_mul_eq_smul, map_smul, map_add, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

def restriction (a b : A) : R →ₐ[ℂ] ℂ[X] := aeval (param a b)

private theorem eval_restriction (a b : A) (t : ℂ) (f : R) :
    Polynomial.eval t (restriction a b f) = eval (coords (packet a b t)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [restriction]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp,restriction,eval_param] at *

private theorem restriction_norm_ne {a b : A} (hn : den a b ≠ 0) :
    restriction a b normPoly ≠ 0 := by
  intro H
  have H0 := congrArg (Polynomial.eval 0) H
  rw [eval_restriction, eval_normPoly] at H0
  have h0 : packet a b 0 = ((den a b)⁻¹ : ℂ) • lift (1-b*a) := by simp [packet]
  rw [h0, ← Quaternion.coe_mul_eq_smul, map_mul, Quaternion.normSq_coe, Polynomial.eval_zero] at H0
  have h1 : Quaternion.normSq (lift (1-b*a)) ≠ 0 := by
    have h2 : (1-b*a) ≠ 0 := by intro hz; apply hn; simp [den,hz]
    have H2 := Quaternion.normSq_ne_zero.mpr h2
    simpa only [Quaternion.normSq_def',lift_re,lift_imI,lift_imJ,lift_imK,
      ← Complex.ofReal_pow, ← Complex.ofReal_add, ne_eq, Complex.ofReal_eq_zero] using H2
  exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hn)) h1 H0

/-- Linear independence of the boundary-test polynomials times powers of an
ambient vanishing polynomial, on a family of parameterized lines. This
formulation can also be used on the planar Euclidean Cayley lines. -/
theorem linearIndependent_mul_boundary_pow {K ι : Type*} [Field K] [Fintype ι]
    (δ : ι → ι → K[X]) (G : ι → K[X]) (t : ι → K)
    (hdiag : ∀ i, (δ i i).eval (t i) ≠ 0)
    (hoff : ∀ i j, i ≠ j → (δ i j).eval (t j) = 0)
    (hG : ∀ i, G i ≠ 0) (hG0 : ∀ i, (G i).eval (t i) = 0) :
    ∀ m : ℕ, LinearIndependent K (fun (j : Fin m × ι) => fun i => δ j.2 i * G i ^ j.1.val) := by
  classical
  intro m
  rw [Fintype.linearIndependent_iff]
  induction m with
  | zero => exact fun c h ⟨k,i⟩ => Fin.elim0 k
  | succ m ih =>
    intro c hc
    have hf (i : ι) : (∑ j : ι, c (0,j) • δ j i) +
        (∑ k : Fin m, ∑ j : ι, c (k.succ,j) • (δ j i * G i ^ k.val)) * G i = 0 := by
      have H := congrFun hc i
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, pow_zero, mul_one,
        Finset.sum_mul, smul_mul_assoc, pow_succ, mul_assoc] using H
    have hc0 (i : ι) : c (0,i) = 0 := by
      have H := congrArg (Polynomial.eval (t i)) (hf i)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, hG0, mul_zero, add_zero,
        Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_zero] at H
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [hoff j i hji]) (by simp)] at H
      exact (mul_eq_zero.mp H).resolve_right (hdiag i)
    have htail : (∑ j : Fin m × ι,
        c (j.1.succ,j.2) • (fun i => δ j.2 i * G i ^ (j.1.val))) = 0 := by
      funext i; have H := hf i
      simp only [hc0, zero_smul, Finset.sum_const_zero, zero_add] at H
      simpa only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using
        (mul_eq_zero.mp H).resolve_right (hG i)
    rintro ⟨k,i⟩; refine Fin.cases (hc0 i) (fun k' => ?_) k
    exact ih (fun j => c (j.1.succ,j.2)) htail (k',i)

/-- For **every** subfamily `E` of a rectangular set of labels, the restrictions
to these motion lines have at least `m * E.card` independent degree-bounded
rows. The conclusion produces the rows explicitly so it works with any choice
of rank API for a truncated polynomial space. -/
theorem packet_restrictions_independent (S T : Finset A) (ha : ∀ a ∈ S, Good a)
    (hb : ∀ b ∈ T, Good b) (hn : ∀ a ∈ S, ∀ b ∈ T, den a b ≠ 0)
    (E : Finset (A × A)) (hE : E ⊆ S ×ˢ T) (m : ℕ) :
    ∃ f : Fin m × E → R,
      (∀ j, (f j).totalDegree ≤ S.card + T.card + 2*m) ∧
      LinearIndependent ℂ (fun j => fun e : E => restriction e.1.1 e.1.2 (f j)) := by
  classical
  have hA (e : E) : e.1.1 ∈ S := (Finset.mem_product.mp (hE e.2)).1
  have hB (e : E) : e.1.2 ∈ T := (Finset.mem_product.mp (hE e.2)).2
  choose f hdeg he ho using fun e : E => exists_separator S T ha hb hn (hA e) (hB e)
  let G : E → ℂ[X] := fun i => restriction i.1.1 i.1.2 normPoly
  let δ : E → E → ℂ[X] := fun i j => restriction j.1.1 j.1.2 (f i)
  have h0 (i : E) : (δ i i).eval (-Complex.I) ≠ 0 := by simpa [δ,eval_restriction,packet_boundary] using he i
  have h1 (i j : E) (hij : i ≠ j) : (δ i j).eval (-Complex.I) = 0 := by
    simpa [δ,eval_restriction,packet_boundary] using ho i _ (hA j) _ (hB j) (fun H => hij (Subtype.ext H.symm))
  have h2 (i : E) : G i ≠ 0 := restriction_norm_ne (hn _ (hA i) _ (hB i))
  have h3 (i : E) : (G i).eval (-Complex.I) = 0 := by
    simp [G,eval_restriction,packet_boundary,eval_normPoly,boundary_norm (ha _ (hA i))]
  refine ⟨fun j => f j.2 * normPoly^j.1.val, ?_, ?_⟩
  · intro j
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hdeg j.2) ((totalDegree_pow ..).trans
      (by nlinarith [normPoly_deg, j.1.isLt])))
  · simpa [δ,G] using linearIndependent_mul_boundary_pow δ G (fun _ => -Complex.I) h0 h1 h2 h3 m

end Erdos1083.SphericalSection
