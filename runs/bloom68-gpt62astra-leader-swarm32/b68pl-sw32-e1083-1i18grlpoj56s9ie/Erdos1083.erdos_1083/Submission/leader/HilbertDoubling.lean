import FormalConjecturesUtil

/-!
# Filtered Hilbert doubling in a polynomial image

Partition monomial exponent space into boxes. Each box, after translation, fits in
one bounded total-degree simplex. This also proves doubling for evaluations on
any finite or infinite set and for coordinate rings of arbitrary affine schemes.
-/

namespace Erdos1083.Hilbert

open MvPolynomial Module
variable {σ K A : Type*} [Fintype σ] [Field K] [CommRing A] [Algebra K A]

/-- Degree `D` filtered image of a polynomial algebra map. -/
noncomputable def filteredImage (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) : Submodule K A :=
  (restrictTotalDegree σ K D).map φ.toLinearMap

instance (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) : Module.Finite K (filteredImage φ D) := by
  unfold filteredImage
  infer_instance

/-- The filtered Hilbert function of an image of a polynomial algebra. -/
noncomputable def imageHilbert (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) : ℕ :=
  finrank K (filteredImage φ D)

/-- Uniform filtered Hilbert doubling. The quotient-algebra target may be
infinite dimensional. The constant depends only on the number of variables and
on the integer dilation factor `C`. -/
theorem imageHilbert_mul_le (φ : MvPolynomial σ K →ₐ[K] A) (C D : ℕ) :
    imageHilbert φ (C * D) ≤
      (C * (Fintype.card σ + 1) + 1) ^ Fintype.card σ * imageHilbert φ D := by
  classical
  let d := Fintype.card σ
  let w := D / (d+1) + 1
  let N := C*(d+1)+1
  let I := σ → Fin N
  let e (i : I) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : σ => w * (i j).val)
  let V := filteredImage φ D
  let term (i : I) : V →ₗ[K] A :=
    (LinearMap.mul K A (φ (monomial (e i) 1))).comp V.subtype
  let block : (I → V) →ₗ[K] A := LinearMap.lsum K (fun _ : I => V) K term
  have hcover : filteredImage φ (C*D) ≤ block.range := by
    unfold filteredImage
    rw [Submodule.map_le_iff_le_comap, restrictTotalDegree, restrictSupport_eq_span,
      Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    change φ (monomial m 1) ∈ block.range
    change m.sum (fun _ n => n) ≤ C * D at hm
    rw [Finsupp.sum_fintype m _ (by simp)] at hm
    have hw : 0 < w := Nat.zero_lt_succ _
    have hdw : D ≤ (d+1)*w := (Nat.lt_mul_div_succ D (Nat.zero_lt_succ d)).le
    have hq (j : σ) : m j / w < N := by
      apply (Nat.div_lt_iff_lt_mul hw).2
      calc
        m j ≤ ∑ k, m k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ C * D := hm
        _ ≤ C * ((d+1) * w) := Nat.mul_le_mul_left C hdw
        _ < N * w := by dsimp only [N]; rw [Nat.add_one_mul (C*(d+1)) w, Nat.mul_assoc]; omega
    let i : I := fun j => ⟨m j / w, hq j⟩
    let u : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j : σ => m j % w)
    have hsplit : e i + u = m := by
      ext j
      exact Nat.div_add_mod _ _
    have hu : MvPolynomial.monomial u (1 : K) ∈ restrictTotalDegree σ K D := by
      rw [restrictTotalDegree, monomial_mem_restrictSupport]
      left
      change u.sum (fun _ n => n) ≤ D
      rw [Finsupp.sum_fintype u _ (by simp)]
      calc
        ∑ j, u j ≤ ∑ _ : σ, D / (d+1) := Finset.sum_le_sum fun j _ =>
          Nat.le_of_lt_succ (Nat.mod_lt (m j) hw)
        _ = d * (D/(d+1)) := by simp [d]
        _ ≤ (d+1)*(D/(d+1)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ D := by simpa [Nat.mul_comm] using Nat.div_mul_le_self D (d+1)
    let z : V := ⟨φ (monomial u 1), ⟨monomial u 1, hu, rfl⟩⟩
    refine ⟨Pi.single i z, ?_⟩
    dsimp only [block]
    rw [LinearMap.lsum_piSingle]
    change φ (monomial (e i) 1) * φ (monomial u 1) = φ (monomial m 1)
    rw [← map_mul, monomial_mul, hsplit, one_mul]
  calc
    imageHilbert φ (C*D) ≤ finrank K block.range := Submodule.finrank_mono hcover
    _ ≤ finrank K (I → V) := block.finrank_range_le
    _ = _ := by simp [I, V, imageHilbert, Module.finrank_pi_fintype, N, d]

end Erdos1083.Hilbert

#print axioms Erdos1083.Hilbert.imageHilbert_mul_le
