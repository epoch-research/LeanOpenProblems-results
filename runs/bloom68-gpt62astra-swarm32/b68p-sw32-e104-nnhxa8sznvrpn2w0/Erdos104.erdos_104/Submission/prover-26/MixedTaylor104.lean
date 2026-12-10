import Submission.DerivationTaylor104
import Submission.EulerDeriv104
import Submission.TaylorDiscriminant104

/-!
# Mixed Taylor valuations on the tensor product of two function fields

If `k` is algebraically closed of characteristic zero and `F/k` has finite
transcendence degree, an arbitrary pair of embeddings of `F,G` into any common
overfield can be used as the constant coefficients of a mixed Taylor embedding of
`F ⊗[k] G` into a ring of power series. The whole column field `G` stays constant.
We obtain a uniform simple-zero obstruction on each mixed equal-coordinate fiber.
-/

namespace Erdos104.MixedTaylor
open PowerSeries
open scoped TensorProduct

noncomputable section

variable {k F G E : Type*} [Field k] [Field F] [Field G] [Field E]
  [Algebra k F] [Algebra k G] [Algebra k E]

/-- Include the coefficient field into power series as an algebra hom over `k`. -/
def constants (ψ : G →ₐ[k] E) : G →ₐ[k] PowerSeries E :=
  (IsScalarTower.toAlgHom k E (PowerSeries E)).comp ψ

@[simp] theorem constants_apply (ψ : G →ₐ[k] E) (g : G) : constants ψ g = C (ψ g) := rfl

variable [CharZero F]

/-- The Taylor series of `f`, with the row field coefficients embedded by `θ`. -/
def rows (δ : Derivation k F F) (θ : F →ₐ[k] E) : F →ₐ[k] PowerSeries E :=
  (mapAlgHom θ).comp (taylorHom δ)

@[simp] theorem coeff_rows (δ : Derivation k F F) (θ : F →ₐ[k] E) (f : F) (n : ℕ) :
    coeff n (rows δ θ f) = θ (δ^[n] f / (n.factorial : F)) := by
  simp [rows, mapAlgHom_apply]

@[simp] theorem constantCoeff_rows (δ : Derivation k F F) (θ : F →ₐ[k] E) (f : F) :
    constantCoeff (rows δ θ f) = θ f := by simp [← coeff_zero_eq_constantCoeff]

@[simp] theorem derivative_rows (δ : Derivation k F F) (θ : F →ₐ[k] E) (f : F) :
    derivative E (rows δ θ f) = rows δ θ (δ f) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_rows, coeff_rows, show (↑n + 1 : E) = θ (↑(n+1) : F) by simp,
    ← map_mul, Nat.factorial_succ, Nat.cast_mul, Function.iterate_succ_apply]
  congr 1
  field_simp

/-- Constants independent over `k` stay independent over the Taylor image of `F`.
Differentiate the shortest relation after normalizing one coefficient to one. -/
theorem sum_rows_constants_eq_zero {ι : Type*} (δ : Derivation k F F)
    (hδ : ∀ x : F, δ x = 0 → x ∈ Set.range (algebraMap k F)) (θ : F →ₐ[k] E)
    {b : ι → E} (hb : LinearIndependent k b) (s : Finset ι) (a : ι → F)
    (h : ∑ i ∈ s, rows δ θ (a i) * C (b i) = 0) : ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert j s hj ih =>
    by_cases ha : a j = 0
    · have h' : ∑ i ∈ s, rows δ θ (a i) * C (b i) = 0 := by simpa [hj, ha] using h
      exact fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ ha) (ih a h' i)
    · exfalso
      let u (i : ι) := (a j)⁻¹ * a i
      have hnorm : ∑ i ∈ insert j s, rows δ θ (u i) * C (b i) = 0 := by
        simpa [u, map_mul, Finset.mul_sum, mul_assoc] using congrArg (rows δ θ ((a j)⁻¹) * ·) h
      have hu : u j = 1 := inv_mul_cancel₀ ha
      have hdiff : ∑ i ∈ s, rows δ θ (δ (u i)) * C (b i) = 0 := by
        have H := congrArg (derivative E) hnorm
        simpa [hj, hu, Derivation.leibniz, smul_eq_mul, mul_comm] using H
      have hh : ∀ i ∈ insert j s, u i ∈ Set.range (algebraMap k F) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨1, by simp [hu]⟩
        · exact hδ _ (ih _ hdiff i hi)
      choose r hr using fun (i : ↥(insert j s)) => hh i i.2
      let r' (i : ι) := if h : i ∈ insert j s then r ⟨i,h⟩ else 0
      have hr' (i : ι) (hi : i ∈ insert j s) : algebraMap k F (r' i) = u i := by
        dsimp only [r']; rw [dif_pos hi]; exact hr ⟨i,hi⟩
      have hrel : ∑ i ∈ insert j s, r' i • b i = 0 := by
        convert! congrArg constantCoeff hnorm using 1
        · rw [map_sum]; apply Finset.sum_congr rfl
          intro i hi
          rw [map_mul, constantCoeff_C, constantCoeff_rows, ← hr' i hi, θ.commutes, Algebra.smul_def]
      have hz := linearIndependent_iff'.mp hb _ _ hrel j (Finset.mem_insert_self ..)
      simpa [hz, hu] using hr' j (Finset.mem_insert_self ..)

/-- The mixed Taylor model on the tensor product. -/
def tensorHom (δ : Derivation k F F) (θ : F →ₐ[k] E) (ψ : G →ₐ[k] E) :
    F ⊗[k] G →ₐ[k] PowerSeries E :=
  Algebra.TensorProduct.lift (rows δ θ) (constants ψ) fun _ _ => Commute.all ..

@[simp] theorem tensorHom_tmul (δ : Derivation k F F) (θ : F →ₐ[k] E) (ψ : G →ₐ[k] E)
    (a : F) (b : G) : tensorHom δ θ ψ (a ⊗ₜ[k] b) = rows δ θ a * C (ψ b) := rfl

/-- Arbitrary collisions between the original embeddings pose no problem after the
Taylor perturbation: the tensor hom is still injective. -/
theorem tensorHom_injective (δ : Derivation k F F)
    (hδ : ∀ x : F, δ x = 0 → x ∈ Set.range (algebraMap k F)) (θ : F →ₐ[k] E) (ψ : G →ₐ[k] E) :
    Function.Injective (tensorHom δ θ ψ) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let e := Module.Free.chooseBasis k G
  obtain ⟨v, rfl⟩ := TensorProduct.eq_repr_basis_right e x
  simp only [Finsupp.sum, map_sum, tensorHom_tmul] at hx
  have hli := e.linearIndependent.map' ψ.toLinearMap (LinearMap.ker_eq_bot_of_injective ψ.injective)
  have hv := sum_rows_constants_eq_zero δ hδ θ hli v.support v hx
  have hzero : v = 0 := by
    ext i
    by_cases hi : i ∈ v.support
    · exact hv i hi
    · simpa using (Finsupp.notMem_support_iff.mp hi)
  simp [hzero]

/-- The tensor-product ring is a domain if the fields admit maps to a
common overfield and one field admits a derivation with constant field `k`. -/
theorem tensor_isDomain (δ : Derivation k F F)
    (hδ : ∀ x : F, δ x = 0 → x ∈ Set.range (algebraMap k F)) (θ : F →ₐ[k] E) (ψ : G →ₐ[k] E) :
    IsDomain (F ⊗[k] G) :=
  (tensorHom_injective δ hδ θ ψ).isDomain _

end

section Obstruction

variable {k F G E K : Type*} [Field k] [Field F] [Field G] [Field E] [Field K]
  [Algebra k F] [Algebra k G] [Algebra k E]

/-- Squared separation as a polynomial in elements of the tensor-product coordinate ring. -/
noncomputable abbrev tensorSeparation (x : F × F) (y : G × G) : F ⊗[k] G :=
  let L : F →ₐ[k] F ⊗[k] G := Algebra.TensorProduct.includeLeft
  let R : G →ₐ[k] F ⊗[k] G := Algebra.TensorProduct.includeRight
  (L x.1 - R y.1) * (L x.2 - R y.2)

/-- The lens discriminant considered in the tensor ring. -/
noncomputable abbrev tensorDisc (x : F × F) (y : G × G) : F ⊗[k] G :=
  tensorSeparation (k := k) x y * (tensorSeparation x y - 4)

variable [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
  [CharZero k] [IsAlgClosed k] [FinTrdeg k F]

omit [IsAlgClosed k] [FinTrdeg k F] in
/-- Shared ramification at any specialization and for any exact-constants derivation
whose velocity is transverse to the chosen branch locus. -/
theorem mixed_branch_of_simple (θ : F →ₐ[k] E) (ψ : G →ₐ[k] E) (x x' : F × F) (y y' : G × G)
    (h : IsSquare (algebraMap (F ⊗[k] G) K (tensorDisc x y) /
      algebraMap (F ⊗[k] G) K (tensorDisc x' y')))
    (δ : Derivation k F F) (hδ : ∀ a, δ a = 0 → a ∈ Set.range (algebraMap k F))
    (hv₀ : (θ x.1 - ψ y.1) * (θ x.2 - ψ y.2) = 0 ∨ (θ x.1 - ψ y.1) * (θ x.2 - ψ y.2) = 4)
    (hv₁ : θ (δ x.1) * (θ x.2 - ψ y.2) + θ (δ x.2) * (θ x.1 - ψ y.1) ≠ 0) :
    (θ x'.1 - ψ y'.1) * (θ x'.2 - ψ y'.2) = 0 ∨ (θ x'.1 - ψ y'.1) * (θ x'.2 - ψ y'.2) = 4 := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let φ := tensorHom δ θ ψ
  let v := algebraMap (PowerSeries E) (LaurentSeries E)
  let T : K →+* LaurentSeries E := IsFractionRing.lift (g := v.comp φ.toRingHom)
    ((IsFractionRing.injective (PowerSeries E) (LaurentSeries E)).comp
      (tensorHom_injective δ hδ θ ψ))
  let A (p : F × F) := (rows δ θ p.1, rows δ θ p.2)
  let B (p : G × G) := (C (ψ p.1), C (ψ p.2))
  have hv (a : F × F) (b : G × G) : T (algebraMap (F ⊗[k] G) K (tensorDisc a b)) =
      v (TaylorDiscriminant.splitDisc (A a) (B b)) := by
    rw [show T (algebraMap (F ⊗[k] G) K (tensorDisc a b)) = v (φ (tensorDisc a b)) from
      IsFractionRing.lift_algebraMap ..]
    congr 1
    simp [tensorDisc, tensorSeparation, φ, A, B, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, TaylorDiscriminant.disc, TaylorDiscriminant.separation,
      map_ofNat]
  have H := IsSquare.map T h
  rw [map_div₀, hv, hv] at H
  have hOrd : (TaylorDiscriminant.splitDisc (A x) (B y)).order = 1 := by
    apply TaylorDiscriminant.disc_order_eq_one_iff.mpr
    constructor
    · simpa [A, B, TaylorDiscriminant.separation] using hv₀
    · simpa [A, B, TaylorDiscriminant.separation, coeff_one_mul, coeff_C] using hv₁
  simpa [A, B, TaylorDiscriminant.separation] using
    (TaylorDiscriminant.branch_of_isSquare_disc_div hOrd H).2

/-- Two discriminants in the same square class must ramify together. This
is a test at an *arbitrary* specialization of the two unary field factors
into one field `E`; their images need not be algebraically independent.
At a generic equal-first-coordinate place with mismatched second coordinates,
the other separation must specialize to `0` or `4`. -/
theorem mixed_branch_of_same_class (θ : F →ₐ[k] E) (ψ : G →ₐ[k] E) (x x' : F × F) (y y' : G × G)
    (h : IsSquare (algebraMap (F ⊗[k] G) K (tensorDisc x y) /
      algebraMap (F ⊗[k] G) K (tensorDisc x' y')))
    (hz : x.1 ∉ Set.range (algebraMap k F)) (h0 : θ x.1 = ψ y.1) (h₂ : θ x.2 ≠ ψ y.2) :
    (θ x'.1 - ψ y'.1) * (θ x'.2 - ψ y'.2) = 0 ∨ (θ x'.1 - ψ y'.1) * (θ x'.2 - ψ y'.2) = 4 := by
  obtain ⟨δ, hδ⟩ := EulerDeriv.exists_derivation_constants_eq k F
  apply mixed_branch_of_simple θ ψ x x' y y' h δ (fun a ha => (hδ a).mp ha)
  · simp [h0]
  · have hd : θ (δ x.1) ≠ 0 := (map_ne_zero θ).mpr (fun hx => hz ((hδ _).mp hx))
    simpa only [h0, sub_self, mul_zero, add_zero] using mul_ne_zero hd (sub_ne_zero.mpr h₂)

/-- Along a generic diameter, simple ramification is automatic. -/
theorem mixed_branch_four (θ : F →ₐ[k] E) (ψ : G →ₐ[k] E) (x x' : F × F) (y y' : G × G)
    (h : IsSquare (algebraMap (F ⊗[k] G) K (tensorDisc x y) /
      algebraMap (F ⊗[k] G) K (tensorDisc x' y')))
    (hz : x.1 ∉ Set.range (algebraMap k F))
    (d : E) (hd : d ^ 2 ∉ Set.range θ) (h₁ : ψ y.1 = θ x.1 + d) (h₂ : ψ y.2 = θ x.2 + 4/d) :
    (θ x'.1 - ψ y'.1) * (θ x'.2 - ψ y'.2) = 0 ∨ (θ x'.1 - ψ y'.1) * (θ x'.2 - ψ y'.2) = 4 := by
  obtain ⟨δ, hδ⟩ := EulerDeriv.exists_derivation_constants_eq k F
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hd₀ : d ≠ 0 := by rintro rfl; exact hd ⟨0, by simp⟩
  apply mixed_branch_of_simple θ ψ x x' y y' h δ (fun a ha => (hδ a).mp ha)
  · right; rw [h₁, h₂]; field_simp; ring
  · rw [h₁, h₂]; intro he
    field_simp at he
    have hh : d^2 * θ (δ x.2) = -4 * θ (δ x.1) := by linear_combination -he
    by_cases h0 : δ x.2 = 0
    · have hh' : θ (δ x.1) = 0 := by simpa [h0] using hh.symm
      exact hz ((hδ _).mp (θ.injective (hh'.trans θ.map_zero.symm)))
    · apply hd
      exact ⟨(-4) * (δ x.1) / (δ x.2), by
        rw [map_div₀, map_mul, map_neg, map_ofNat]; exact ((eq_div_iff ((map_ne_zero θ).mpr h0)).mpr hh).symm⟩

/-- If the mixed lens discriminant is a square in the generic product field,
specialization on the first-coordinate diagonal always agrees on second coordinates.
This is the fiberwise form of rational descent, without smoothness/étaleness assumptions. -/
theorem second_eq_of_mixed_square (θ : F →ₐ[k] E) (ψ : G →ₐ[k] E) (x : F × F) (y : G × G)
    (h : IsSquare (algebraMap (F ⊗[k] G) K (tensorDisc x y)))
    (hz : x.1 ∉ Set.range (algebraMap k F)) (h0 : θ x.1 = ψ y.1) : θ x.2 = ψ y.2 := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_contra h₂
  have he : tensorDisc (k := k) ((3, 1) : F × F) ((0,0) : G × G) = -3 := by
    simp only [tensorDisc,tensorSeparation,map_ofNat,map_one,map_zero,sub_zero,mul_one]
    ring
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : k) zero_lt_two
  have h3 : IsSquare ((-3) : K) := by
    let f : k →+* K := (algebraMap (F ⊗[k] G) K).comp (algebraMap k _)
    simpa only [map_neg, map_ofNat] using
      (isSquare_iff_exists_sq (-3:k)).mpr ⟨r,hr.symm⟩ |>.map f
  have H := mixed_branch_of_same_class θ ψ x (3,1) y (0,0)
    (show IsSquare (algebraMap (F ⊗[k] G) K (tensorDisc x y) / _) from by
      simpa only [he, map_neg, map_ofNat] using h.div h3) hz h0 h₂
  norm_num [map_ofNat] at H

end Obstruction
end Erdos104.MixedTaylor
