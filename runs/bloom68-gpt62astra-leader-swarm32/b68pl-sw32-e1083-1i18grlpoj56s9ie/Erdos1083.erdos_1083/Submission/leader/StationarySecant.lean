import FormalConjecturesUtil

/-! # Algebraic stationary-secants in dimension three

A pair of cone equations gives a low-degree test for whether a tangent line
meets a fixed tangent line.  The equations are allowed to have singularities
at any of the secant points being tested.  The test and the bound work over
arbitrary field extensions, hence at generic points of a curve as well.
-/

namespace Erdos1083.StationarySecant
open MvPolynomial Matrix
open scoped Matrix

abbrev V (K : Type*) := Fin 3 → K
abbrev P (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K

section Linear
variable {K : Type*} [CommRing K]

/-- Cramer's identity in a form not requiring any nonzero minor. -/
theorem polarization (a b c v : V K) :
    (c ⬝ᵥ a ⨯₃ b) • v = (c ⬝ᵥ v) • (a ⨯₃ b) +
      (a ⬝ᵥ v) • (b ⨯₃ c) + (b ⬝ᵥ v) • (c ⨯₃ a) := by
  ext i
  fin_cases i <;> simp [vec3_dotProduct, cross_apply, Pi.smul_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

end Linear

section Algebra
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Gradient evaluated at a point over an extension. -/
noncomputable def grad (f : P k) (p : V K) : V K := fun i => aeval p (pderiv i f)

/-- Chain rule for a derivation of an extension field in polynomial coordinates. -/
theorem derive_aeval {σ : Type*} [Fintype σ] (D : Derivation k K K)
    (f : MvPolynomial σ k) (y : σ → K) :
    D (aeval y f) = ∑ i, aeval y (pderiv i f) * D (y i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j h =>
    simp only [map_mul, aeval_X, D.leibniz, smul_eq_mul, h, pderiv_mul, map_add,
      pderiv_X, add_mul, Finset.sum_add_distrib]
    simp only [Pi.single_apply, apply_ite, map_one, map_zero, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro i hi; ring

/-- The polynomial detecting stationary secants. `p` is a putative point on
one curve, and `u` its tangent. `f,g` vanish on the other curve. -/
noncomputable def test (f g : P k) (p u : V K) : P K :=
  let A : V (P K) := fun i => MvPolynomial.map (algebraMap k K) (pderiv i f)
  let B : V (P K) := fun i => MvPolynomial.map (algebraMap k K) (pderiv i g)
  let C₁ : V (P K) := fun i => MvPolynomial.C (u i)
  let C₂ : V (P K) := fun i => X i - MvPolynomial.C (p i)
  (C₁ ⨯₃ C₂) ⬝ᵥ A ⨯₃ B

@[simp] theorem eval_test (f g : P k) (p u y : V K) :
    eval y (test f g p u) = (u ⨯₃ (y-p)) ⬝ᵥ grad f y ⨯₃ grad g y := by
  simp [test, cross_apply, grad, eval_map, aeval_def]

/-- Nonvanishing test: an actual tangent `v` to the second curve fails the
stationary equation, and the two containing surfaces are transverse there. -/
theorem eval_test_ne_zero (f g : P k) (p u y v : V K)
    (hf : grad f y ⬝ᵥ v = 0) (hg : grad g y ⬝ᵥ v = 0)
    (hcross : grad f y ⨯₃ grad g y ≠ 0)
    (hskew : (u ⨯₃ (y-p)) ⬝ᵥ v ≠ 0) : eval y (test f g p u) ≠ 0 := by
  rw [eval_test]
  have h := polarization (grad f y) (grad g y) (u ⨯₃ (y-p)) v
  simp only [hf, hg, zero_smul, add_zero] at h
  intro hc
  rw [hc, zero_smul] at h
  exact (smul_ne_zero hskew hcross) h.symm

/-- At any nonzero tangent on a generator through a fixed apex, the test
vanishes.  Neither smoothness of either cone at the test point nor a
transversality hypothesis there is required. -/
theorem eval_test_zero_of_stationary (f g : P k) (p u y v : V K)
    (hf : grad f y ⬝ᵥ v = 0) (hg : grad g y ⬝ᵥ v = 0)
    (hv : v ≠ 0) (hstat : (u ⨯₃ (y-p)) ⬝ᵥ v = 0) : eval y (test f g p u) = 0 := by
  rw [eval_test]
  have h := polarization (grad f y) (grad g y) (u ⨯₃ (y-p)) v
  simp only [hstat, hf, hg, zero_smul, add_zero] at h
  exact (smul_eq_zero.mp h).resolve_right hv

/-- Differentiating the incidence `y=a+λ(x−a)` for a constant apex makes
the secant stationary relative to the tangent `Dx`. -/
theorem stationary_of_collinear (D : Derivation k K K) (x a : V K) (r : K)
    (ha : ∀ i, D (a i) = 0) :
    let y := a + r • (x-a)
    ((fun i => D (x i)) ⨯₃ (y-x)) ⬝ᵥ (fun i => D (y i)) = 0 := by
  let y := a + r • (x-a)
  change ((fun i => D (x i)) ⨯₃ (y-x)) ⬝ᵥ (fun i => D (y i)) = 0
  have hline : y - x = (r-1) • (x - a) := by ext i; dsimp [y]; ring
  have hvel : (fun i => D (y i)) = r • (fun i => D (x i)) + D r • (x - a) := by
    ext i
    simp [y, D.leibniz, ha, mul_comm]
  rw [hline, hvel, map_smul, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (_ ⨯₃ _) (fun i => D (x i)), dot_self_cross,
    dotProduct_comm (_ ⨯₃ _) (x - a), dot_cross_self]
  simp

/-- The stationary-secant elimination step directly in the sheet's field. -/
theorem eval_test_zero_of_collinear (D : Derivation k K K) (f g : P k)
    (x a y : V K) (ha : ∀ i, D (a i) = 0) (r : K) (hy : y = a + r • (x-a))
    (hf : aeval y f = 0) (hg : aeval y g = 0) (hmove : (fun i => D (y i)) ≠ 0) :
    eval y (test f g x (fun i => D (x i))) = 0 := by
  refine eval_test_zero_of_stationary f g _ _ _ _ ?_ ?_ hmove ?_
  · change (∑ i, aeval y (pderiv i f) * D (y i)) = 0
    rw [← derive_aeval, hf, map_zero]
  · change (∑ i, aeval y (pderiv i g) * D (y i)) = 0
    rw [← derive_aeval, hg, map_zero]
  · subst y
    apply stationary_of_collinear _ _ _ _ ha


/-- A partial derivative lowers the total degree, even at a repeated or
singular monomial cancellation. -/
lemma totalDegree_pderiv_le {σ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) (i : σ) :
    (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  classical
  apply Finset.sup_le
  intro m hm
  have h := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at h
  have hh := le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h))
  rw [Finsupp.sum_add_index'] at hh
  · simp at hh
    omega
  · exact fun _ => rfl
  · exact fun _ _ _ => rfl

lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (MvPolynomial.map φ f).totalDegree ≤ f.totalDegree := by
  exact Finset.sup_mono (support_map_subset _ _)

private lemma cross_degree {a b : V (P K)} {e f : ℕ}
    (ha : ∀ i, (a i).totalDegree ≤ e) (hb : ∀ i, (b i).totalDegree ≤ f) :
    ∀ i, ((a ⨯₃ b) i).totalDegree ≤ e+f := by
  have h i j := (totalDegree_mul (a i) (b j)).trans (Nat.add_le_add (ha i) (hb j))
  intro i; fin_cases i <;> apply (totalDegree_sub _ _).trans (max_le (h _ _) (h _ _))

private lemma dot_degree {a b : V (P K)} {e f : ℕ}
    (ha : ∀ i, (a i).totalDegree ≤ e) (hb : ∀ i, (b i).totalDegree ≤ f) :
    (a ⬝ᵥ b).totalDegree ≤ e+f := by
  apply totalDegree_finsetSum_le; intro i _hi
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (ha i) (hb i))

/-- Linear degree in the cone degree, uniform in coordinates and extension. -/
theorem degree_test (f g : P k) (p u : V K) {h : ℕ} (hh : 0 < h)
    (hf : f.totalDegree ≤ h) (hg : g.totalDegree ≤ h) :
    (test f g p u).totalDegree ≤ 2*h-1 := by
  unfold test
  have h₁ (i : Fin 3) : (C (σ := Fin 3) (u i)).totalDegree ≤ 0 := (totalDegree_C _).le
  have h₂ (i : Fin 3) : (X i-C (p i)).totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
  have h₃ (i : Fin 3) : (MvPolynomial.map (algebraMap k K) (pderiv i f)).totalDegree ≤ h-1 :=
    (totalDegree_map_le _ _).trans ((totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right hf 1))
  have h₄ (i : Fin 3) : (MvPolynomial.map (algebraMap k K) (pderiv i g)).totalDegree ≤ h-1 :=
    (totalDegree_map_le _ _).trans ((totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right hg 1))
  exact (dot_degree (cross_degree h₁ h₂) (cross_degree h₃ h₄)).trans (by omega)


/-- Coordinatewise extension of scalars on a vector. -/
def liftV (K : Type*) [Field K] [Algebra k K] (v : V k) : V K := fun i => algebraMap k K (v i)

@[simp] lemma liftV_dot (u v : V k) : liftV K u ⬝ᵥ liftV K v = algebraMap k K (u ⬝ᵥ v) := by
  simp [liftV, dotProduct]

@[simp] lemma liftV_eq_zero (u : V k) : liftV K u = 0 ↔ u = 0 := by
  simp [liftV, funext_iff]

private lemma mul_of_cross_zero {F : Type*} [Field F] {u v : V F} (hu : u ≠ 0)
    (h : u ⨯₃ v = 0) : ∃ c : F, c • u = v := by
  by_contra! hc
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr ((LinearIndependent.pair_iff' hu).mpr hc)) h

private lemma exists_perp (u : V k) : ∃ n : V k, n ≠ 0 ∧ n ⬝ᵥ u = 0 := by
  by_cases h : u 0 = 0
  · exact ⟨![1,0,0], fun he => one_ne_zero (congrFun he 0), by simp [h, Matrix.vecHead, Matrix.vecTail]⟩
  · exact ⟨![-u 1, u 0, 0], fun he => h (congrFun he 1), by
      simp [Matrix.vecHead, Matrix.vecTail]; ring⟩

/-- No constant plane on the indicated line contains `y`. For a generic
point `y` of a curve this means the curve is contained in none of the pencil
of planes through the line. -/
def NoPlane (p u : V k) (y : V K) : Prop :=
  ∀ n : V k, n ≠ 0 → n ⬝ᵥ u = 0 → liftV K n ⬝ᵥ (y-liftV K p) ≠ 0

/-- Projecting a curve from a fixed line to a pencil of planes cannot have
identically zero derivative unless the curve is contained in a member of the
pencil. Only the constants of the derivation are needed. -/
theorem skew_of_noPlane (D : Derivation k K K)
    (hconst : ∀ c : K, D c = 0 → ∃ d : k, algebraMap k K d = c)
    (p u : V k) (y : V K) (hu : u ≠ 0) (hp : NoPlane p u y) :
    (liftV K u ⨯₃ (y-liftV K p)) ⬝ᵥ (fun i => D (y i)) ≠ 0 := by
  let U := liftV K u
  let z := y-liftV K p
  let R := U ⨯₃ z
  let v : V K := fun i => D (y i)
  change R ⬝ᵥ v ≠ 0
  have hU : U ≠ 0 := fun h => hu ((liftV_eq_zero u).mp h)
  have hR : R ≠ 0 := by
    intro hh
    obtain ⟨t,ht⟩ := mul_of_cross_zero hU hh
    obtain ⟨n,hn,hnu⟩ := exists_perp u
    apply hp n hn hnu
    change liftV K n ⬝ᵥ z = 0
    rw [← ht, dotProduct_smul]
    simp [U, hnu]
  intro hs
  have hDU : ∀ i, D (U i) = 0 := fun i => D.map_algebraMap _
  have hDz (i) : D (z i) = v i := by simp [z, liftV, v]
  have hDR : (fun i => D (R i)) = U ⨯₃ v := by
    ext i
    fin_cases i <;> simp [R, cross_apply, D.leibniz, hDU, hDz]
  have hr : R ⨯₃ (fun i => D (R i)) = 0 := by
    rw [hDR, cross_cross_eq_smul_sub_smul', hs, zero_smul]
    simp [R]
  obtain ⟨c,hc⟩ := mul_of_cross_zero hR hr
  have hder (i) : D (R i) = c * R i := (congrFun hc i).symm
  obtain ⟨j,hj⟩ : ∃ j, R j ≠ 0 := by simpa [funext_iff] using hR
  have hrats (i) : ∃ d : k, algebraMap k K d = R i / R j := by
    apply hconst
    rw [D.leibniz_div, hder, hder]
    simp [smul_eq_mul, mul_left_comm (R j) c, mul_left_comm (R i) c, mul_comm (R i) (R j)]
  choose n hn using hrats
  have hn' : n ≠ 0 := by
    intro h
    have := hn j
    simp [h, hj] at this
  have hrep : R = R j • liftV K n := by
    ext i
    change R i = R j * algebraMap k K (n i)
    rw [hn]; field_simp
  have perpU : n ⬝ᵥ u = 0 := by
    have hp' : U ⬝ᵥ R = 0 := dot_self_cross _ _
    rw [hrep, dotProduct_smul] at hp'
    have hl := (smul_eq_zero.mp hp').resolve_left hj
    simp [U] at hl
    rwa [dotProduct_comm]
  apply hp n hn' perpU
  change liftV K n ⬝ᵥ z = 0
  have hz : z ⬝ᵥ R = 0 := dot_cross_self _ _
  rw [hrep, dotProduct_smul] at hz
  rw [dotProduct_comm]
  exact (smul_eq_zero.mp hz).resolve_left hj

/-- Transversality along the generic curve: two nonzero cone normals each
annihilate the curve tangent and their own ruling directions. They cannot be
parallel unless the curve is in a plane through the line joining the apices. -/
theorem normal_cross_ne_zero {b c : V k} (hbc : b ≠ c) (y n m : V K)
    (D : Derivation k K K) (hconst : ∀ t : K, D t = 0 → ∃ d : k, algebraMap k K d = t)
    (hp : NoPlane b (c-b) y) (hn : n ≠ 0) (hm : m ≠ 0)
    (hb : n ⬝ᵥ (y-liftV K b) = 0) (hc : m ⬝ᵥ (y-liftV K c) = 0)
    (ht : n ⬝ᵥ (fun i => D (y i)) = 0) : n ⨯₃ m ≠ 0 := by
  let v : V K := fun i => D (y i)
  let z := y-liftV K b
  let u := liftV K (c-b)
  have hskew := skew_of_noPlane D hconst b (c-b) y (sub_ne_zero.mpr hbc.symm) hp
  change (u ⨯₃ z) ⬝ᵥ v ≠ 0 at hskew
  intro hnm
  obtain ⟨t,htm⟩ := mul_of_cross_zero hn hnm
  have ht' : t ≠ 0 := by intro h; exact hm (htm.symm.trans (by simp [h]))
  have hnu : n ⬝ᵥ u = 0 := by
    rw [← htm, smul_dotProduct] at hc
    have hc' := (smul_eq_zero.mp hc).resolve_left ht'
    have : u = (y-liftV K b) - (y-liftV K c) := by ext i; simp [u, liftV]
    rw [this, dotProduct_sub, hb, hc', sub_zero]
  have h := polarization u z v n
  rw [dotProduct_comm v n,ht, dotProduct_comm u n,hnu, dotProduct_comm z n,hb] at h
  simp only [zero_smul, add_zero] at h
  rw [dotProduct_comm] at h
  exact hskew ((smul_eq_zero.mp h).resolve_right hn)


section ScalarExtension
variable {L : Type*} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

/-- Evaluate on a generic point of the *other* curve after enlarging the
field containing the first curve point and tangent. -/
theorem aeval_test (f g : P k) (p u : V K) (y : V L) :
    aeval y (test f g p u) = (liftV L u ⨯₃ (y-liftV L p)) ⬝ᵥ grad f y ⨯₃ grad g y := by
  have hm (F : P k) : aeval y (MvPolynomial.map (algebraMap k K) F) = aeval y F := by
    induction F using MvPolynomial.induction_on with
    | C r => simp [← IsScalarTower.algebraMap_apply k K L]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i h => simp only [map_mul, h, map_X, aeval_X]
  simp [test, cross_apply, grad, liftV, hm]

end ScalarExtension

/-- The ambient equation obtained by centering a homogeneous direction
equation at `a`. -/
noncomputable def centered (a : V k) (f : P k) : P k := aeval (fun i => X i - C (a i)) f

@[simp] lemma aeval_centered (a : V k) (f : P k) (y : V K) :
    aeval y (centered a f) = aeval (y-liftV K a) f := by
  rw [centered, comp_aeval_apply]
  congr 1
  ext i; simp [liftV]

@[simp] lemma pderiv_centered (a : V k) (f : P k) (i) :
    pderiv i (centered a f) = centered a (pderiv i f) := by
  classical
  unfold centered
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j h =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add, h, map_sub, pderiv_C, sub_zero, pderiv_X]
    by_cases hij : j = i <;> simp [hij]

@[simp] lemma grad_centered (a : V k) (f : P k) (y : V K) :
    grad (centered a f) y = grad f (y-liftV K a) := by ext i; simp [grad]

/-- Euler's identity for the cone normal, centered at an arbitrary apex. -/
theorem normal_radial (a : V k) (y : V K) {f : P k} {h : ℕ} (fhom : f.IsHomogeneous h)
    (hy : aeval y (centered a f) = 0) : grad (centered a f) y ⬝ᵥ (y-liftV K a) = 0 := by
  rw [grad_centered, dotProduct_comm]
  have he := congrArg (aeval (y-liftV K a)) fhom.sum_X_mul_pderiv
  simpa [dotProduct, grad, aeval_centered a f y ▸ hy] using he

/-- Using a *smallest-degree* nonzero homogeneous relation for the generic
directions guarantees a nonzero normal; no generic-smoothness theorem is
needed, even if the curve is situated in a singular intersection. -/
theorem normal_ne_zero_of_minimal [CharZero k] {a : V k} {y : V K} {f : P k} {h : ℕ}
    (hh : 0 < h) (hf : f ≠ 0) (fhom : f.IsHomogeneous h)
    (hmin : ∀ g : P k, g.IsHomogeneous (h-1) → aeval (y-liftV K a) g = 0 → g = 0) :
    grad (centered a f) y ≠ 0 := by
  rw [grad_centered]
  intro hgrad
  have H (i : Fin 3) : pderiv i f = 0 := hmin _ fhom.pderiv (congrFun hgrad i)
  have hsm := fhom.sum_X_mul_pderiv
  simp [H, nsmul_eq_mul, hh.ne', hf] at hsm

/-- Checking three actual curve points suffices to exclude *every* plane
through `p` and the generic point `y`, if the points span a plane missing `p`.
This formulation also works when the three points lie over a smaller field. -/
theorem noPlane_of_three_points (p u w₁ w₂ w₃ : V k) (y : V K)
    (hvol : (p-w₁) ⬝ᵥ (w₂-w₁) ⨯₃ (w₃-w₁) ≠ 0)
    (he : ∀ n : V k, liftV K n ⬝ᵥ (y-liftV K p) = 0 →
      n ⬝ᵥ (w₁-p) = 0 ∧ n ⬝ᵥ (w₂-p) = 0 ∧ n ⬝ᵥ (w₃-p) = 0) :
    NoPlane p u y := by
  intro n hn _ hc
  obtain ⟨h₁,h₂,h₃⟩ := he n hc
  have hp : (p-w₁) ⬝ᵥ n = 0 := by
    rw [dotProduct_comm, dotProduct_sub, sub_eq_zero]; exact (sub_eq_zero.mp (dotProduct_sub n w₁ p ▸ h₁)).symm
  have hb : (w₂-w₁) ⬝ᵥ n = 0 := by rw [dotProduct_comm, dotProduct_sub];
                                    simp only [dotProduct_sub, sub_eq_zero] at *; exact h₂.trans h₁.symm
  have hc : (w₃-w₁) ⬝ᵥ n = 0 := by rw [dotProduct_comm, dotProduct_sub];
                                    simp only [dotProduct_sub, sub_eq_zero] at *; exact h₃.trans h₁.symm
  have h := polarization (w₂-w₁) (w₃-w₁) (p-w₁) n
  simp only [hp,hb,hc,zero_smul,add_zero] at h
  exact (smul_ne_zero hvol hn) h


/-- Translation does not increase degree; no generic-position assumption. -/
theorem degree_centered (a : V k) (f : P k) : (centered a f).totalDegree ≤ f.totalDegree := by
  classical
  unfold centered
  conv_lhs => rw [f.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial]
  change (C _ * ∏ i ∈ m.support, (X i-C (a i)) ^ m i).totalDegree ≤ _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  have hh : (X i-C (a i)).totalDegree ≤ 1 := (totalDegree_sub_C_le _ _).trans (totalDegree_X i).le
  simpa using Nat.mul_le_mul_left (m i) hh

/-- If the nonzero vector `R` and its derivative are scalar multiples, then
the projectivization of `R` is defined over the field of constants. -/
theorem constant_direction (D : Derivation k K K)
    (hconst : ∀ c : K, D c = 0 → ∃ d : k, algebraMap k K d = c)
    (R : V K) (hR : R ≠ 0) (hcross : R ⨯₃ (fun i => D (R i)) = 0) :
    ∃ n : V k, ∃ t : K, R = t • liftV K n := by
  obtain ⟨c,hc⟩ := mul_of_cross_zero hR hcross
  have hder (i) : D (R i) = c * R i := (congrFun hc i).symm
  obtain ⟨j,hj⟩ : ∃ j, R j ≠ 0 := by simpa [funext_iff] using hR
  have hrats (i) : ∃ d : k, algebraMap k K d = R i / R j := by
    apply hconst
    rw [D.leibniz_div, hder, hder]
    simp [smul_eq_mul, mul_left_comm (R j) c, mul_left_comm (R i) c, mul_comm (R i) (R j)]
  choose n hn using hrats
  refine ⟨n, R j, ?_⟩
  ext i; change R i = R j * algebraMap k K (n i)
  rw [hn]; field_simp

/-- The tangent at the generic point of a nonlinear curve is not the ray
from a specified constant apex. -/
theorem nonradial_of_noLine (D : Derivation k K K)
    (hconst : ∀ c : K, D c = 0 → ∃ d : k, algebraMap k K d = c)
    (a : V k) (x : V K) (h : ∀ n : V k, ∀ t : K, x-liftV K a ≠ t • liftV K n) :
    (x-liftV K a) ⨯₃ (fun i => D (x i)) ≠ 0 := by
  have hR : x-liftV K a ≠ 0 := by simpa using h 0 0
  intro hc
  have hid : (fun i => D ((x-liftV K a) i)) = (fun i => D (x i)) := by ext i; simp [liftV]
  obtain ⟨n,t,ht⟩ := constant_direction D hconst (x-liftV K a) hR (hid ▸ hc)
  exact h _ _ ht

/-- All non-apex sheets over the generic ray move nontrivially. -/
theorem moving_of_nonradial (D : Derivation k K K) (a : V k) (x y : V K) (r : K)
    (hr : r ≠ 0) (hy : y = liftV K a + r • (x-liftV K a))
    (h : (x-liftV K a) ⨯₃ (fun i => D (x i)) ≠ 0) : (fun i => D (y i)) ≠ 0 := by
  let z := x-liftV K a
  let v : V K := fun i => D (x i)
  have hder : (fun i => D (y i)) = r • v + D r • z := by
    subst y; ext i; simp [v,z,liftV,D.leibniz,mul_comm]
  intro hn
  have hh : z ⨯₃ (fun i => D (y i)) = 0 := by rw [hn, map_zero]
  rw [hder, map_add, map_smul, map_smul, cross_self, smul_zero, add_zero] at hh
  exact (smul_ne_zero hr h) hh

/-- Two different rays through `x` cannot account for the same sheet away
from `x`. Scalar multiples of zero/order degeneracies need no division. -/
theorem no_common_sheet {a b x y : V K} {r s : K} (h : (x-a) ⨯₃ (x-b) ≠ 0)
    (hy : y ≠ x) (ha : y = a + r • (x-a)) (hb : y = b + s • (x-b)) : False := by
  have hr : y-x = (r-1) • (x-a) := by rw [ha]; module
  have hs : y-x = (s-1) • (x-b) := by rw [hb]; module
  have h1 : s-1 ≠ 0 := by intro hh; exact hy ((sub_eq_zero.mp (by simpa [hh] using hs : y-x=0)))
  have hh := congrArg ((crossProduct (x-a) : V K →ₗ[K] V K)) (hr.symm.trans hs)
  simp only [map_smul, cross_self, smul_zero] at hh
  exact (smul_ne_zero h1 h) hh.symm

/-- Distinct generic rays are disjoint away from `x`. -/
theorem pairwiseDisjoint_sheets (A : Finset (V k)) (Y : V k → Finset (V K)) (x : V K)
    (hgen : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (x-liftV K a) ⨯₃ (x-liftV K b) ≠ 0)
    (hy : ∀ a ∈ A, ∀ y ∈ Y a, y ≠ x ∧ ∃ r : K, y = liftV K a + r • (x-liftV K a)) :
    (A : Set (V k)).PairwiseDisjoint Y := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro y hya hyb
  obtain ⟨hn,r,hr⟩ := hy a ha y hya
  obtain ⟨_,s,hs⟩ := hy b hb y hyb
  exact no_common_sheet (hgen a ha b hb hab) hn hr hs


/-- The finite root count on an irreducible curve of degree `e` (the
zero-dimensional case of a Bézout cut, separated from the sheet argument). -/
def RootBound {L : Type*} [Field L] [Algebra K L] (gen : V L) (e : ℕ) : Prop :=
  ∀ (F : P K) (W : Finset (V K)), aeval gen F ≠ 0 →
    (∀ w ∈ W, (∀ G : P K, aeval gen G = 0 → eval w G = 0) ∧ eval w F = 0) →
    W.card ≤ F.totalDegree * e

/-- Packing generic sheets from distinct vertices. The concrete cuts at the
level of the sheets may be singular. The two generic witnesses to the common
normal at `gen` suffice to pay for *all* of them with a single equation. -/
theorem secant_sheet_budget {L : Type*} [Field L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] {e h : ℕ} (hh : 0 < h) (gen : V L) (hroot : RootBound (K := K) gen e)
    (D : Derivation k K K) (f g : P k) (hf : f.totalDegree ≤ h) (hg : g.totalDegree ≤ h)
    (x : V K) (v : V L) (hfg : aeval gen f = 0 ∧ aeval gen g = 0)
    (hfv : grad f gen ⬝ᵥ v = 0) (hgv : grad g gen ⬝ᵥ v = 0)
    (hn : grad f gen ⨯₃ grad g gen ≠ 0)
    (hskew : (liftV L (fun i => D (x i)) ⨯₃ (gen-liftV L x)) ⬝ᵥ v ≠ 0)
    (A : Finset (V k)) (Y : V k → Finset (V K))
    (hmove : ∀ a ∈ A, (x-liftV K a) ⨯₃ (fun i => D (x i)) ≠ 0)
    (hgen : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (x-liftV K a) ⨯₃ (x-liftV K b) ≠ 0)
    (hspec : ∀ a ∈ A, ∀ y ∈ Y a, ∀ G : P K, aeval gen G = 0 → eval y G = 0)
    (hray : ∀ a ∈ A, ∀ y ∈ Y a, y ≠ x ∧ ∃ r : K, r ≠ 0 ∧ y = liftV K a + r • (x-liftV K a)) :
    ∑ a ∈ A, (Y a).card ≤ (2*h-1)*e := by
  classical
  let J := test f g x (fun i => D (x i))
  have hJ : aeval gen J ≠ 0 := by
    rw [show J = test f g x (fun i => D (x i)) from rfl, aeval_test]
    let Cc := liftV L (fun i => D (x i)) ⨯₃ (gen-liftV L x)
    have hw := polarization (grad f gen) (grad g gen) Cc v
    simp only [hfv,hgv,zero_smul,add_zero] at hw
    intro hz
    rw [show Cc ⬝ᵥ grad f gen ⨯₃ grad g gen = 0 from hz, zero_smul] at hw
    exact (smul_ne_zero hskew hn) hw.symm
  have hbase (F : P k) : aeval gen (MvPolynomial.map (algebraMap k K) F) = aeval gen F := by
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, ← IsScalarTower.algebraMap_eq, ← aeval_eq_eval₂Hom]
  have hd := pairwiseDisjoint_sheets A Y x hgen fun a ha y hy => by
    obtain ⟨h,r,_,hr⟩ := hray a ha y hy; exact ⟨h,r,hr⟩
  rw [← Finset.card_biUnion hd]
  apply le_trans (hroot J (A.biUnion Y) hJ ?_) (Nat.mul_le_mul_right e (degree_test f g x _ hh hf hg))
  intro y hy
  obtain ⟨a,ha,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨_,r,hr,hray⟩ := hray a ha y hy
  have heval (F : P k) (hF : aeval gen F = 0) : aeval y F = 0 := by
    have := hspec a ha y hy (MvPolynomial.map (algebraMap k K) F) ((hbase F).trans hF)
    simpa [eval_map, aeval_def] using this
  refine ⟨hspec a ha y hy, ?_⟩
  exact eval_test_zero_of_collinear D f g x (liftV K a) y (fun i => D.map_algebraMap _) r hray
    (heval f hfg.1) (heval g hfg.2) (moving_of_nonradial D a x y r hr hray (hmove a ha))

/-- If each pair of vertices has at least `e` sheets in total after
multiplication by `h`, at most one vertex has fewer than `e/(2h)` sheets. -/
theorem discard_one_small {ι : Type*} (A : Finset ι) (d : ι → ℕ) (e h : ℕ)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≤ h*(d a + d b)) :
    ∃ A' ⊆ A, A.card ≤ A'.card+1 ∧ ∀ a ∈ A', e ≤ 2*h*d a := by
  classical
  by_cases he : ∃ a ∈ A, 2*h*d a < e
  · obtain ⟨a,ha,hl⟩ := he
    refine ⟨A.erase a, Finset.erase_subset _ _, (Finset.card_erase_add_one ha).ge, ?_⟩
    intro b hb
    obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hb
    have hp := hpair a ha b hb hba.symm
    nlinarith
  · exact ⟨A, le_rfl, by omega, fun a ha => Nat.le_of_not_gt fun h => he ⟨a,ha,h⟩⟩

/-- Common vertex bound for distinct curves; all distinct sheets are
available, except possibly at one apex. -/
theorem card_vertices_of_sheets {ι : Type*} (A : Finset ι) (d : ι → ℕ) (e h : ℕ)
    (he : 0 < e) (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≤ h*(d a + d b))
    (hsum : ∑ a ∈ A, d a ≤ (2*h-1)*e) : A.card ≤ 1 + 2*h*(2*h-1) := by
  classical
  obtain ⟨B,hBA,hcard,hB⟩ := discard_one_small A d e h hpair
  have hh : B.card*e ≤ (2*h*(2*h-1))*e := by
    calc
      _ = ∑ a ∈ B, e := by simp
      _ ≤ ∑ a ∈ B, 2*h*d a := Finset.sum_le_sum hB
      _ = 2*h*(∑ a ∈ B, d a) := (Finset.mul_sum ..).symm
      _ ≤ 2*h*(∑ a ∈ A, d a) := by gcongr
      _ ≤ 2*h*((2*h-1)*e) := Nat.mul_le_mul_left _ hsum
      _ = _ := by ring
  have := (mul_le_mul_iff_left₀ he).mp hh
  omega

/-- The one-curve bound has to omit the point `x` on every ray. Deg≥4h
allows this multiplicity loss and still gives a quadratic vertex bound. -/
theorem card_vertices_of_other_sheets {ι : Type*} (A : Finset ι) (d : ι → ℕ) (e h : ℕ)
    (he : 0 < e) (heh : 4*h ≤ e) (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → e ≤ h*(d a + d b))
    (hsum : ∑ a ∈ A, (d a - 1) ≤ (2*h-1)*e) : A.card ≤ 1 + 4*h*(2*h-1) := by
  classical
  obtain ⟨B,hBA,hcard,hB⟩ := discard_one_small A d e h hpair
  have hB' (a) (ha : a ∈ B) : e ≤ 4*h*(d a-1) := by
    have := hB a ha
    cases hd : d a with
    | zero => simp [hd] at this; omega
    | succ n => simp only [Nat.add_one_sub_one]; rw [hd] at this; nlinarith
  have hh : B.card*e ≤ (4*h*(2*h-1))*e := by
    calc
      _ = ∑ a ∈ B, e := by simp
      _ ≤ ∑ a ∈ B, 4*h*(d a-1) := Finset.sum_le_sum hB'
      _ = 4*h*(∑ a ∈ B, (d a-1)) := (Finset.mul_sum ..).symm
      _ ≤ 4*h*(∑ a ∈ A, (d a-1)) := by gcongr
      _ ≤ 4*h*((2*h-1)*e) := Nat.mul_le_mul_left _ hsum
      _ = _ := by ring
  have := (mul_le_mul_iff_left₀ he).mp hh
  omega

end Algebra

end Erdos1083.StationarySecant

#print axioms Erdos1083.StationarySecant.secant_sheet_budget
#print axioms Erdos1083.StationarySecant.normal_cross_ne_zero
#print axioms Erdos1083.StationarySecant.normal_ne_zero_of_minimal
#print axioms Erdos1083.StationarySecant.card_vertices_of_sheets
#print axioms Erdos1083.StationarySecant.card_vertices_of_other_sheets
