import Submission.FrameSpecialize
import Submission.CayleyReal

/-! # Real realization of bounded-degree interpolation for translated Cayley frames -/

noncomputable section

open Matrix MvPolynomial
open scoped Matrix
namespace Erdos1083.RealFrame

open CayleyCenter FrameSpecialize

variable {d : ℕ} {F : Type} [Field F]
private abbrev P (d : ℕ) := MvPolynomial (Edge d) ℝ

private def den {R : Type*} [CommRing R] (u : Edge d → R) := (1 + skew u).det

private def num {R : Type*} [CommRing R] (u : Edge d → R) :=
  (1 - skew u) * (1 + skew u).adjugate

private theorem num_eq (u : Edge d → F) (hu : den u ≠ 0) :
    num u = den u • cayley u := by
  let h : IsUnit (1+skew u).det := hu.isUnit
  rw [cayley, Matrix.nonsing_inv_apply _ h, Matrix.mul_smul, smul_smul]
  simp [num, Units.val_inv_eq_inv_val, IsUnit.unit_spec, den, show (1+skew u).det ≠ 0 from hu]

private theorem map_den {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Edge d → R) : f (den u) = den (f ∘ u) := by
  simp only [den, RingHom.map_det, map_add, map_one, map_skew]

private theorem map_num {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Edge d → R) : f.mapMatrix (num u) = num (f ∘ u) := by
  simp only [num, map_mul, map_sub, map_one, map_skew, RingHom.map_adjugate, map_add]

private theorem map_num_apply {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (u : Edge d → R) (i j : Fin d) :
    f (num u i j) = num (f ∘ u) i j := congrFun (congrFun (map_num f u) i) j

private def visibleNumerator (x y : Fin d → ℝ) (j : Fin d) : P d :=
  den X * C (y j) - ∑ k, num X j k * C (x k)

/-- Visible translation `y − Ux` after extending the physical coordinates by `f`. -/
def visible {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (U : Matrix (Fin d) (Fin d) S) (x y : Fin d → R) :=
  f ∘ y - U *ᵥ (f ∘ x)

private theorem visibleNumerator_eq [Algebra ℝ F] (u : Edge d → F) (hu : den u ≠ 0)
    (x y : Fin d → ℝ) (j : Fin d) :
    aeval u (visibleNumerator x y j) = den u * visible (algebraMap ℝ F) (cayley u) x y j := by
  let ev := (aeval u (R := ℝ)).toRingHom
  have he : ev ∘ X = u := funext fun i => aeval_X (R := ℝ) u i
  have hd : ev (den (d := d) X) = den u := by rw [map_den, he]
  have hn (i k : Fin d) : ev (num X i k) = den u * cayley u i k := by
    rw [map_num_apply, he, num_eq u hu]; rfl
  change ev (den X * C (y j) - ∑ k, num X j k * C (x k)) = _
  simp only [map_sub, map_mul, map_sum, hd, hn, show ∀ c : ℝ, ev (C c) = algebraMap ℝ F c from
    fun c => aeval_C u c, visible, Pi.sub_apply, Function.comp_apply, mulVec, dotProduct,
    mul_sub, Finset.mul_sum, mul_assoc]

/-- Preservation of any finite family of blocks at one real **orthogonal** Cayley
frame, at the original test degree. Generic coordinates can be in any field over `ℝ`.
The only frame hypothesis is regularity of its Cayley denominator. -/
theorem specialize [Algebra ℝ F] {γ : Type*} {G : Finset γ} {I : γ → Type*}
    [∀ g, Fintype (I g)] (x y : ∀ g, I g → Fin d → ℝ) (D : γ → ℕ)
    (u : Edge d → F) (hu : (1+skew u).det ≠ 0)
    (H : ∀ g ∈ G, Interpolates (fun i => visible (algebraMap ℝ F) (cayley u) (x g i) (y g i))
      (D g)) : ∃ U : Matrix (Fin d) (Fin d) ℝ, Uᵀ * U = 1 ∧ U.det = 1 ∧
      ∀ g ∈ G, Interpolates (fun i => y g i - U *ᵥ x g i) (D g) := by
  let Y (g : γ) (i : I g) := visibleNumerator (x g i) (y g i)
  have h' g (hg : g ∈ G) : Interpolates (fun i j => aeval u (Y g i j)) (D g) := by
    simp only [Y, visibleNumerator_eq u hu]
    exact (H g hg).smul (show den u ≠ 0 from hu)
  obtain ⟨v, _, hv⟩ := specialize_blocks Y D u 1 (by simp) h'
  refine ⟨cayley v, (real_cayley_facts v).2.1, (real_cayley_facts v).2.2, fun g hg => ?_⟩
  have hD : den v ≠ 0 := real_regular v
  have hs := (hv g hg).smul (inv_ne_zero hD)
  have he i j : eval v (Y g i j) = den v * ((y g i - cayley v *ᵥ x g i) j) :=
    visibleNumerator_eq v hD _ _ _
  simpa only [he, inv_mul_cancel_left₀ hD] using hs

end Erdos1083.RealFrame
