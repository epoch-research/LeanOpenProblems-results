import Submission.DigitLift14

/-! # From number-ring multiplication to the digitwise hue lemma

The multiplication matrix of an integral element has integer entries. Applying it to a
coefficient array agrees with multiplying the represented element; after evaluation at any
finite residue field this is the scalar action needed for the common-line hue. -/

namespace Erdos66.BasisHue
open Finset Erdos66.DigitLift
noncomputable section
variable {I R : Type*} [Fintype I] [CommRing R] (b : Module.Basis I ℤ R)

/-- Reconstruct an element of `R` from its integral coefficients. -/
def elem (v : I → ℤ) : R := ∑ i, v i • b i

@[simp] theorem repr_elem (v : I → ℤ) (i : I) : b.repr (elem b v) i = v i := by
  simpa only [Module.Basis.equivFun_apply, Module.Basis.equivFun_symm_apply, elem] using
    congrFun (b.equivFun.apply_symm_apply v) i

@[simp] theorem elem_repr (u : R) : elem b (b.repr u) = u := b.sum_repr u

omit [Fintype I] in
/-- `row b a v i` is row `v`, column `i` of the matrix of multiplication by `a`. -/
def row (a : R) (v i : I) : ℤ := b.repr (a*b i) v

theorem mul_elem (a : R) (v : I → ℤ) :
    a * elem b v = ∑ i, v i • (a*b i) := by
  simp [elem, mul_sum, zsmul_eq_mul, mul_left_comm]

@[simp] theorem repr_mul_elem (a : R) (v : I → ℤ) (j : I) :
    b.repr (a*elem b v) j = ∑ i, row b a j i * v i := by
  rw [mul_elem, ← Module.Basis.coord_apply, map_sum]
  apply sum_congr rfl; intro i _
  rw [map_zsmul]; exact Int.mul_comm ..

@[simp] theorem elem_row (a : R) (v : I → ℤ) :
    elem b (fun j ↦ ∑ i, row b a j i * v i) = a*elem b v := by
  have h : (fun j ↦ ∑ i, row b a j i * v i) = b.repr (a*elem b v) := funext (fun j ↦ (repr_mul_elem b a v j).symm)
  rw [h, elem_repr]

theorem repr_mul (a x : R) (j : I) : b.repr (a*x) j = ∑ i, row b a j i * b.repr x i :=
  by simpa using repr_mul_elem b a (b.repr x) j

variable {F : Type*} [Field F]

theorem map_elem (φ : R →+* F) (v : I → ℤ) :
    φ (elem b v) = embedVec F (fun i ↦ φ (b i)) v := by
  rw [elem, map_sum]; simp [embedVec, zsmul_eq_mul]

theorem embed_row (φ : R →+* F) (a : R) (v : I → ℤ) :
    embedVec F (fun i ↦ φ (b i)) (fun j ↦ ∑ i, row b a j i * v i) =
      φ a * embedVec F (fun i ↦ φ (b i)) v := by rw [← map_elem, elem_row, map_mul, map_elem]

/-- Shift the coefficients to a fixed nonnegative range, returning their natural values. -/
def shiftCoeffs (C : ℕ) (x : R) (i : I) : ℕ := (b.repr x i + C).toNat

omit [Fintype I] in
theorem cast_shiftCoeffs (C : ℕ) {x : R} (i : I) (hx : -(C:ℤ) ≤ b.repr x i) :
    (shiftCoeffs b C x i:ℤ) = b.repr x i+C := Int.toNat_of_nonneg (by omega)

omit [Fintype I] in
theorem shiftCoeffs_le_two_mul (C : ℕ) {x : R} (hx : ∀ i, |b.repr x i| ≤ C) (i : I) : shiftCoeffs b C x i ≤ 2*C := by
  dsimp [shiftCoeffs]; have h := abs_le.mp (hx i); omega

/-- Constant-cost whole-lift tag, in addition to the digitwise tag. The same
shifted nonnegative coordinates are used for both, so the radius does not affect the
palette cardinality when the bins have proportional width. -/
def wholeHue {K0 V : ℕ} (C : ℕ) (hV : 0 < V) (hCV : 2*C < K0*V)
    (x : R) (hx : ∀ i, |b.repr x i| ≤ C) : I → Fin 2 × Fin K0 :=
  fun i ↦ littleHue hV (shiftCoeffs b C x i) ((shiftCoeffs_le_two_mul b C hx i).trans_lt hCV)

omit [Fintype I] in
theorem wholeHue_data {K0 C V : ℕ} {hV : 0 < V} {hCV : 2*C < K0*V} {x y : R}
    {hx : ∀ i, |b.repr x i| ≤ C} {hy : ∀ i, |b.repr y i| ≤ C}
    (hxy : wholeHue b C hV hCV x hx = wholeHue b C hV hCV y hy) (i : I) :
    b.repr x i % 2 = b.repr y i % 2 ∧ |b.repr x i - b.repr y i| < V := by
  have he := congrFun hxy i
  have h1 : (shiftCoeffs b C x i:ℤ) % 2 = (shiftCoeffs b C y i:ℤ) % 2 := by
    exact_mod_cast congrArg (fun a : Fin 2 × Fin K0 ↦ a.1.val) he
  have h2 : (shiftCoeffs b C x i:ℤ) / V = (shiftCoeffs b C y i:ℤ) / V := by
    exact_mod_cast congrArg (fun a : Fin 2 × Fin K0 ↦ a.2.val) he
  have h3 := abs_sub_lt_of_ediv_eq (by exact_mod_cast hV) h2
  rw [cast_shiftCoeffs b C i (abs_le.mp (hx i)).1, cast_shiftCoeffs b C i (abs_le.mp (hy i)).1] at h1 h3
  exact ⟨by omega, by simpa only [add_sub_add_right_eq_sub] using h3⟩

theorem card_wholeHue [DecidableEq I] (K0 : ℕ) :
    Fintype.card (I → Fin 2 × Fin K0) = (2*K0)^(Fintype.card I) := by simp

/-- Raw field digit coordinates for the shifted array, before grouping into norm blocks. -/
def digitVal (φ : R →+* F) (C B : ℕ) (j : ℕ) (x : R) : F :=
  embedVec F (fun i ↦ φ (b i)) (fun i ↦ (digit B (shiftCoeffs b C x i) j:ℤ))

/-- The full finite-field common line from integral midpoint and (denominator-cleared)
  directional equalities of two colliding branch pairs. -/
theorem common_digit_line [NeZero (2:F)]
    (φ : R →+* F) (C K W B L : ℕ) (hW : 0 < W) (hB : 0 < B) (hBW : B ≤ K*W) (width : 2*C < B^L)
    (a c x y z t : R) (d lam mu : F) (hd : d ≠ 0) (hla : lam ≠ 0) (hmu : mu ≠ 0)
    (ha : φ a = d/lam) (hc : φ c = d/mu)
    (hx : ∀ i, |b.repr x i| ≤ C) (hy : ∀ i, |b.repr y i| ≤ C)
    (hz : ∀ i, |b.repr z i| ≤ C) (ht : ∀ i, |b.repr t i| ≤ C)
    (small : ∀ j, ((∑ i, |row b a j i|) + ∑ i, |row b c j i|)*(W:ℤ) < B)
    (hxy : digitHue I hW hB hBW L (shiftCoeffs b C x) = digitHue I hW hB hBW L (shiftCoeffs b C y))
    (hzt : digitHue I hW hB hBW L (shiftCoeffs b C z) = digitHue I hW hB hBW L (shiftCoeffs b C t))
    (hm : x+y=z+t) (hg : a*(x-y)=c*(z-t)) (j : Fin L) :
    let X := digitVal b φ C B j
    let w := (X x + X y)/2
    let g := (X x - X y)/(2*lam)
    X x = w+lam*g ∧ X y = w-lam*g ∧ X z = w+mu*g ∧ X t = w-mu*g := by
  let S := shiftCoeffs b C
  have hwidth (u : R) (hu : ∀ i, |b.repr u i| ≤ C) (i) : S u i < B^L :=
    (shiftCoeffs_le_two_mul b C hu i).trans_lt width
  have hcast (u : R) (hu : ∀ i, |b.repr u i| ≤ C) (i) : (S u i:ℤ) = b.repr u i + C :=
    cast_shiftCoeffs b C i (abs_le.mp (hu i)).1
  have hs (i : I) : S x i + S y i = S z i + S t i := by
    have h := congrArg (b.coord i) hm
    simp only [map_add, Module.Basis.coord_apply] at h
    have hx' := hcast x hx i; have hy' := hcast y hy i; have hz' := hcast z hz i; have ht' := hcast t ht i
    omega
  have hrows (j : I) : ∑ i, row b a j i * ((S x i:ℤ)- S y i) =
      ∑ i, row b c j i * ((S z i:ℤ)- S t i) := by
    simp_rw [hcast x hx, hcast y hy, hcast z hz, hcast t ht, add_sub_add_right_eq_sub]
    have h := congrArg (b.coord j) hg
    simpa [Module.Basis.coord_apply, repr_mul, map_sub, Finsupp.sub_apply] using h
  obtain ⟨hm', hg'⟩ := hue_digit_lift hW hB hBW (row b a) (row b c) _ _ _ _
    (hwidth x hx) (hwidth y hy) (hwidth z hz) (hwidth t ht) small hxy hzt hs hrows
  exact common_line (fun i ↦ φ (b i)) (fun v f ↦ ∑ i, row b a v i * f i)
    (fun v f ↦ ∑ i, row b c v i * f i) d lam mu hd hla hmu
    (fun f ↦ by rw [embed_row, ha]) (fun f ↦ by rw [embed_row, hc]) _ _ _ _
    (fun i ↦ by exact_mod_cast hm' i j) (fun v ↦ hg' v j)

/-- Optional constant-cost bins on *whole* lift coordinates suffice to upgrade modular
scaled-direction equality to equality in the integral order. The kernel hypothesis follows
from the determinant short-kernel estimate; `W0` is chosen proportional to the lift radius. -/
theorem exact_scaled_diff {S : Type*} [CommRing S] (φ : R →+* S) (bound W0 : ℤ) (hW0 : 0 < W0)
    (a c x y z t : R)
    (hker : ∀ r : R, (∀ i, |b.repr r i| ≤ bound) → φ r = 0 → r = 0)
    (small : ∀ j, ((∑ i, |row b a j i|) + ∑ i, |row b c j i|)*W0 ≤ bound)
    (hxy : ∀ i, b.repr x i/W0 = b.repr y i/W0)
    (hzt : ∀ i, b.repr z i/W0 = b.repr t i/W0)
    (hmod : φ (a*(x-y)) = φ (c*(z-t))) : a*(x-y)=c*(z-t) := by
  apply sub_eq_zero.mp; apply hker _ _ (by simpa using sub_eq_zero.mpr hmod)
  intro j; simp only [map_sub, Finsupp.sub_apply, repr_mul]
  have sm := small j
  rw [add_mul] at sm
  exact (abs_sub _ _).trans ((add_le_add (abs_row_sub_le hW0 (row b a j) _ _ hxy)
    (abs_row_sub_le hW0 (row b c j) _ _ hzt)).trans sm)

/-- Once all auxiliary embeddings jointly separate a box of integer coefficients,
some embedding and some digit distinguish any distinct pair of full lift elements. -/
theorem exists_digitVal_ne {H : Type*} (φ : H → (R →+* F)) (B L C : ℕ) (hB : 0 < B)
    (hw : 2*C < B^L) (x y : R) (hxy : x ≠ y) (hx : ∀ i, |b.repr x i| ≤ C) (hy : ∀ i, |b.repr y i| ≤ C)
    (hsep : ∀ v : I → ℤ, (∀ i, |v i| < (B:ℤ)) → (∀ h, φ h (elem b v) = 0) → v = 0) :
    ∃ (h : H) (j : Fin L), digitVal b (φ h) C B j x ≠ digitVal b (φ h) C B j y := by
  by_contra! he
  let diff := fun (j : Fin L) (i : I) ↦ ((digit B (shiftCoeffs b C x i) j:ℕ):ℤ) - (digit B (shiftCoeffs b C y i) j : ℕ)
  have hd (j : Fin L) : diff j = 0 := by
    apply hsep
    · intro i; rw [abs_lt]; dsimp [diff]
      have h1 := digit_lt hB (shiftCoeffs b C x i) j; have h2 := digit_lt hB (shiftCoeffs b C y i) j
      omega
    · intro h; rw [map_elem]; dsimp only [diff]; rw [embedVec_sub]
      exact sub_eq_zero.mpr (he h j)
  have heq (i) : shiftCoeffs b C x i = shiftCoeffs b C y i := by
    have hd' (j : Fin L) : (digit B (shiftCoeffs b C x i) j:ℤ) = (digit B (shiftCoeffs b C y i) j:ℤ) :=
      sub_eq_zero.mp (congrFun (hd j) i)
    have hv := congrArg (val (B:ℤ)) (funext hd')
    rw [val_digit hB L _ ((shiftCoeffs_le_two_mul b C hx i).trans_lt hw),
      val_digit hB L _ ((shiftCoeffs_le_two_mul b C hy i).trans_lt hw)] at hv
    exact_mod_cast hv
  apply hxy; apply b.repr.injective; ext i
  have hh := congrArg (fun a : ℕ ↦ (a : ℤ)) (heq i)
  simpa [cast_shiftCoeffs b C i (abs_le.mp (hx i)).1, cast_shiftCoeffs b C i (abs_le.mp (hy i)).1] using hh

/-- Simultaneous reduction maps detecting divisibility of the basis coordinates modulo
`ℓ` jointly separate every coefficient vector in the open box of radius `B ≤ ℓ`. -/
theorem sep_of_coord_dvd {H : Type*} (φ : H → (R →+* F)) {B ℓ : ℕ} (hB : B ≤ ℓ)
    (h : ∀ r : R, (∀ j, φ j r = 0) → ∀ i, (ℓ:ℤ) ∣ b.repr r i) :
    ∀ v : I → ℤ, (∀ i, |v i| < B) → (∀ j, φ j (elem b v) = 0) → v = 0 := by
  intro v hv he; funext i
  have hdiv := h (elem b v) he i
  rw [repr_elem] at hdiv
  exact Int.eq_zero_of_abs_lt_dvd hdiv ((hv i).trans_le (by exact_mod_cast hB))

end
end Erdos66.BasisHue
