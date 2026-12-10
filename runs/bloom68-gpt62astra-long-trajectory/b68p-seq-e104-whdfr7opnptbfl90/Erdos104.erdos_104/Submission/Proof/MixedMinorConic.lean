import Submission.Proof.MixedMinorNorm
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Polynomial.RingDivision

/-! # Private conics in isotropic coordinates

Over the field of rational functions in `W`, the radius-two conic about `(a,b)`
meets the generic horizontal line at the simple root `a + 4/(W-b)`. Its pole
at `W=b` distinguishes it both from the isotropic lines and the other conics.
-/

namespace MixedMinor
noncomputable section
variable {K : Type*} [Field K]
abbrev Pt (K : Type*) := K × K

def distSq (P Q : Pt K) : K := (P.1-Q.1)*(P.2-Q.2)

def dx (A : Pt K) : Plane K := MvPolynomial.X 0 - MvPolynomial.C A.1
def dy (A : Pt K) : Plane K := MvPolynomial.X 1 - MvPolynomial.C A.2
def rad (A : Pt K) : Plane K := (dx A * dy A) * (dx A * dy A - 4)
def atPt (P : Pt K) : Plane K →+* K := MvPolynomial.eval ![P.1,P.2]

@[simp] theorem atPt_dx (P A : Pt K) : atPt P (dx A) = P.1 - A.1 := by simp [dx, atPt]
@[simp] theorem atPt_dy (P A : Pt K) : atPt P (dy A) = P.2 - A.2 := by simp [dy, atPt]
@[simp] theorem atPt_C (P : Pt K) (c : K) : atPt P (MvPolynomial.C c) = c := by simp [atPt]

theorem deg_dx (A : Pt K) : (planeFiltration K).B 1 (dx A) := by
  right; have h := MvPolynomial.totalDegree_sub (MvPolynomial.X 0 : Plane K) (MvPolynomial.C A.1)
  simpa [dx] using h

theorem deg_dy (A : Pt K) : (planeFiltration K).B 1 (dy A) := by
  right; have h := MvPolynomial.totalDegree_sub (MvPolynomial.X 1 : Plane K) (MvPolynomial.C A.2)
  simpa [dy] using h

theorem deg_const (c : K) : (planeFiltration K).B 0 (MvPolynomial.C c) := Or.inr (by simp)

theorem deg_rad (A : Pt K) : (planeFiltration K).B 4 (rad A) := by
  let f := planeFiltration K
  have h : f.B 2 (dx A * dy A) := f.mul (deg_dx A) (deg_dy A)
  have h4 : f.B 2 (4 : Plane K) := by rw [← map_ofNat (MvPolynomial.C : K →+* Plane K) 4]; exact f.mono (show (0:ℤ) ≤ 2 by decide) (deg_const (4:K))
  exact f.mul h (f.sub h h4)

private abbrev Line (K : Type*) [Field K] := MvPolynomial (Fin 1) K
private abbrev L (K : Type*) [Field K] := FractionRing (Line K)
private abbrev emb := algebraMap (Line K) (L K)
private theorem emb_inj : Function.Injective (emb (K := K)) := IsFractionRing.injective ..
private def t (b : K) : Line K := MvPolynomial.X 0 - MvPolynomial.C b
private def c (a : K) : L K := emb (MvPolynomial.C a)
private def r (A : Pt K) : L K := c A.1 + 4 / emb (t A.2)
private theorem t_ne (b : K) : emb (t b) ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ ↦ b+1)) (emb_inj (h.trans emb.map_zero.symm))
  simp [t] at he

private theorem r_ne_c [CharZero K] (A : Pt K) (a : K) : r A ≠ c a := by
  intro h
  have he : emb ((MvPolynomial.C A.1 - MvPolynomial.C a)*t A.2+4) = 0 := by
    simp only [map_add,map_mul,map_sub,map_ofNat]
    unfold r c at h
    linear_combination emb (t A.2) * h - div_mul_cancel₀ (4:L K) (t_ne A.2)
  have h0 := emb_inj (he.trans emb.map_zero.symm)
  have h1 := congrArg (MvPolynomial.eval (fun _ ↦ A.2)) h0
  simp [t] at h1

private theorem r_ne [CharZero K] {A B : Pt K} (hd : A.2 ≠ B.2) : r A ≠ r B := by
  intro h
  have he : emb ((MvPolynomial.C A.1-MvPolynomial.C B.1)*t A.2*t B.2 +
      4*t B.2-4*t A.2) = 0 := by
    simp only [map_add,map_sub,map_mul,map_ofNat]
    unfold r c at h
    linear_combination emb (t A.2)*emb (t B.2)*h - emb (t B.2)*(div_mul_cancel₀ (4:L K) (t_ne A.2)) + emb (t A.2)*(div_mul_cancel₀ (4:L K) (t_ne B.2))
  have h0 := emb_inj (he.trans emb.map_zero.symm)
  have h1 := congrArg (MvPolynomial.eval (fun _ ↦ A.2)) h0
  simp [t, sub_ne_zero.mpr hd] at h1

private def horizontal : Plane K →+* Polynomial (L K) :=
  (Polynomial.mapRingHom emb).comp (MvPolynomial.finSuccEquiv K 1).toRingEquiv.toRingHom

private theorem horizontal_inj : Function.Injective (horizontal (K := K)) :=
  (Polynomial.map_injective _ emb_inj).comp (MvPolynomial.finSuccEquiv K 1).injective

private theorem horizontal_rad (A : Pt K) : horizontal (rad A) =
    Polynomial.C (emb (t A.2)) ^ 2 * (Polynomial.X - Polynomial.C (c A.1)) *
    (Polynomial.X - Polynomial.C (r A)) := by
  have hx : horizontal (dx A) = Polynomial.X - Polynomial.C (c A.1) := by
    simp [horizontal,dx,c,MvPolynomial.finSuccEquiv_apply]
  have hy : horizontal (dy A) = Polynomial.C (emb (t A.2)) := by
    simp [horizontal,dy,t,MvPolynomial.finSuccEquiv_apply]
    change Polynomial.map emb (Polynomial.C (MvPolynomial.X 0)) = _
    rw [Polynomial.map_C]
  have hr : Polynomial.C (r A) * Polynomial.C (emb (t A.2)) =
      Polynomial.C (c A.1) * Polynomial.C (emb (t A.2)) + 4 := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← map_ofNat Polynomial.C 4, ← Polynomial.C_add]
    congr 1; unfold r; rw [add_mul, div_mul_cancel₀ _ (t_ne _)]
  simp only [rad,map_mul,map_sub,map_ofNat,hx,hy]
  linear_combination Polynomial.C (emb (t A.2))*(Polynomial.X-Polynomial.C (c A.1))*hr

private theorem horizontal_ne (A : Pt K) : horizontal (rad A) ≠ 0 := by
  rw [horizontal_rad]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Polynomial.C_ne_zero.mpr (t_ne _)))
    (Polynomial.X_sub_C_ne_zero _)) (Polynomial.X_sub_C_ne_zero _)

private theorem root_order [CharZero K] {J : Type*} [DecidableEq J] (A : J → Pt K)
    (hd : Function.Injective fun j ↦ (A j).2) (j k : J) :
    Polynomial.rootMultiplicity (r (A j)) (horizontal (rad (A k))) = if j=k then 1 else 0 := by
  classical
  rw [horizontal_rad]
  have hC := Polynomial.C_ne_zero.mpr (t_ne (A k).2)
  have hX := Polynomial.X_sub_C_ne_zero (c (A k).1)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hC) hX)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 2 hC) hX),
    Polynomial.rootMultiplicity_eq_zero (p := Polynomial.C _ ^ 2) (by simpa [Polynomial.IsRoot] using pow_ne_zero 2 (t_ne (A k).2)),
    Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
  rw [if_neg (r_ne_c (A j) (A k).1)]
  by_cases h : j = k
  · subst k; simp
  · simp [h, r_ne (hd.ne h)]

/-- Every nonempty product has odd order on a private radius-two conic. This
is the independent-square-class assertion on the free plane. -/
theorem private_conics [CharZero K] {J : Type*} (A : J → Pt K)
    (hd : Function.Injective fun j ↦ (A j).2) : Independent (fun j ↦ rad (A j)) := by
  classical
  intro s hs x y h
  obtain ⟨j,hj⟩ := hs
  let v := horizontal (K := K)
  let p := fun k ↦ v (rad (A k))
  have hprod (u : Finset J) : ∏ k ∈ u, p k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ horizontal_ne (A k)
  have hord (u : Finset J) : Polynomial.rootMultiplicity (r (A j)) (∏ k ∈ u, p k) =
      ∑ k ∈ u, if j = k then 1 else 0 := by
    induction u using Finset.induction_on with
    | empty => simp [Polynomial.rootMultiplicity_eq_zero,Polynomial.IsRoot]
    | insert k u hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (horizontal_ne (A k)) (hprod u)), ih, root_order A hd]
  have ho : Polynomial.rootMultiplicity (r (A j)) (∏ k ∈ s, p k) = 1 := by simp [hord,hj]
  by_cases hy : y = 0
  · exact ⟨by simpa [hy] using h, hy⟩
  exfalso
  have hy' : v y ≠ 0 := fun h ↦ hy (horizontal_inj (h.trans v.map_zero.symm))
  have he := congrArg v h
  simp only [map_pow,map_mul,map_prod] at he
  change v x ^ 2 = (∏ k ∈ s, p k) * v y ^ 2 at he
  have hx' : v x ≠ 0 := fun hx ↦ (mul_ne_zero (hprod s) (pow_ne_zero 2 hy')) (by simpa [hx] using he.symm)
  have ho' := congrArg (Polynomial.rootMultiplicity (r (A j))) he
  simp only [pow_two,Polynomial.rootMultiplicity_mul (mul_ne_zero hx' hx'),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (hprod s) (mul_ne_zero hy' hy')),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hy' hy'), ho] at ho'
  omega

end
end MixedMinor
