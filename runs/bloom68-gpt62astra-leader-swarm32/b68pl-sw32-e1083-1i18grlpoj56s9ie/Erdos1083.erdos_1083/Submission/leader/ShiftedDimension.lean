import Submission.ShiftedException

/-! # The dimension and primality of the intrinsic ideal do not need to be assumed

In the low-dimensional case the no-center finite projection has a hypothesis on `k[X]/J`,
where the dimension split was made on the *different* ring `E[t,y]/P`.  These really have
the same transcendence degree, and the descended ideal is prime, from the component
presentation alone.
-/

noncomputable section
namespace Erdos1083.MixedFrameField
open Set MvPolynomial Module
variable {k E L σ : Type} [Field k] [Field E] [Field L]
  [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]

/-- The extension/contraction identity for polynomial ideals, using only coefficient
linear functionals and no finiteness or closure hypothesis on the fields. -/
theorem newCoeffs_mem_map_iff (J : Ideal (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    BaseChange.newCoeffs E p ∈ J.map (BaseChange.newCoeffs E) ↔ p ∈ J := by
  refine ⟨?_, Ideal.mem_map_of_mem _⟩
  intro hp
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1:E) ≠ 0)
  have he := BaseChange.part_smul_map l (1:E) p
  simp [hl] at he
  simpa [he] using BaseChange.part_mem_of_mem_map l hp

/-- The kernel over `k` is exactly `J` when the kernel over `E` is its coefficient extension. -/
theorem ker_restrict_eq_of_ker_eq_map (x : σ → L) (J : Ideal (MvPolynomial σ k))
    (hJ : RingHom.ker (aeval (R:=E) x).toRingHom = J.map (BaseChange.newCoeffs E)) :
    RingHom.ker (aeval (R:=k) x).toRingHom = J := by
  ext p
  rw [← newCoeffs_mem_map_iff (E:=E) J p, ← hJ, RingHom.mem_ker, RingHom.mem_ker]
  change aeval (R:=k) x p = 0 ↔ aeval (R:=E) x (BaseChange.newCoeffs E p) = 0
  rw [BaseChange.newCoeffs, MvPolynomial.aeval_map_algebraMap]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- The dimension of a coordinate ring is the transcendence degree of its actual point field. -/
theorem trdeg_quotient_eq_pointField (x : σ → L) (J : Ideal (MvPolynomial σ k))
    (hJ : RingHom.ker (aeval (R:=k) x).toRingHom = J) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ J) = Algebra.trdeg k (pointField k x) := by
  let ψ := aeval (R:=k) x
  let A := Algebra.adjoin k (range x)
  have hA : A = ψ.range := Algebra.adjoin_range_eq_range_aeval ..
  have hn : Algebra.trdeg A (pointField k x) = 0 := trdeg_eq_zero_iff.mpr inferInstance
  rw [← trdeg_add_eq k A (A:=pointField k x), hn, add_zero,hA,← hJ]
  exact (Ideal.quotientKerEquivRange ψ).trdeg_eq

/-- At a scalar-extended stationary kernel, the original `k`-ideal is prime and its
quotient's exact cardinal transcendence degree is the `E`-dimension of the ambient
function field. -/
theorem prime_and_trdeg_of_ker_eq_map [Finite σ] (x : σ → L) (J : Ideal (MvPolynomial σ k))
    (hJ : RingHom.ker (aeval (R:=E) x).toRingHom = J.map (BaseChange.newCoeffs E))
    (hgen : IntermediateField.adjoin E (range x) = ⊤) :
    J.IsPrime ∧ Algebra.trdeg k (MvPolynomial σ k ⧸ J) = Algebra.trdeg E L := by
  have hj := ker_restrict_eq_of_ker_eq_map x J hJ
  exact ⟨hj ▸ RingHom.ker_isPrime (aeval (R:=k) x).toRingHom,
    (trdeg_quotient_eq_pointField x J hj).trans (trdeg_eq_of_ker_eq_map x J hJ hgen)⟩

end Erdos1083.MixedFrameField

namespace Erdos1083.ShiftedException
open Set MvPolynomial Matrix MixedFrameField NormField
variable {k E : Type} [Field k] [Field E] [Algebra k E] {d : ℕ}

/-- The actual ideal `J` produced by stationary descent is prime, with the identical
coordinate-ring dimension. A small `Affine.dim E P` therefore supplies exactly the
low-dimensional first-projection input, without additional assumptions on `J`. -/
theorem prime_and_trdeg_of_chart (P : Ideal (Pol d E)) [P.IsPrime] (J : Ideal (Pol d k))
    (U : Matrix (Fin d) (Fin d) E) (c : Fin d → E)
    (f : Pol d E →ₐ[E] Pol d E) (hf : IsShear U c f)
    (hP : (J.map (BaseChange.newCoeffs E)).map f.toRingHom = P) :
    J.IsPrime ∧ Algebra.trdeg k (Pol d k ⧸ J) = ((Algebra.trdeg E (Pol d E ⧸ P)).toNat : Cardinal) := by
  let z := fracCoord E P
  let v := physGen P U c
  have ht : transported z f = v := hf.transported_eq _
  have hI : RingHom.ker (aeval (R:=E) v).toRingHom = J.map (BaseChange.newCoeffs E) := ht ▸
    ker_transported z f hf.bijective _ P (ker_frac P) hP
  have hg : IntermediateField.adjoin E (range v) = ⊤ := ht ▸
    (adjoin_transported z f hf.bijective.2).trans (fracCoord_gen E P)
  obtain ⟨hp,hd⟩ := prime_and_trdeg_of_ker_eq_map v J hI hg
  exact ⟨hp,hd.trans (dim_eq P).symm⟩

end Erdos1083.ShiftedException
