import Submission.Proof.ChordDivisorChart

/-! # A simple mixed pole, on every separate sheet

`a` and `b` are independently prescribed residue embeddings; the only matching
condition is on the tested scalar. A private odd contact also distinguishes
square classes by dividing by any Laurent unit of order zero. -/
namespace Audit104.ChordDivisor
noncomputable section
open PowerSeries IntermediateField
open scoped LaurentSeries PowerSeries
variable {k Ω K : Type*} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]
variable {A B : IntermediateField k Ω}

def distance (s r : A) (t w : B) : ↥(A ⊔ B) :=
  (left A B s - right A B t) * (left A B r - right A B w)

def chord (s r : A) (t w : B) : ↥(A ⊔ B) := (4 - distance s r t w) / distance s r t w

theorem chord_swap (s r : A) (t w : B) : chord r s w t = chord s r t w := by
  simp only [chord, distance, mul_comm]

namespace Chart
variable {a : A →ₐ[k] K} {b : B →ₐ[k] K} {t : B} (S : Chart A B a b t)

def D (s r : A) (w : B) : K⟦X⟧ := (C (a s) - S.germ t) * (C (a r) - S.germ w)

theorem distance_image (s r : A) (w : B) : S.embed (distance s r t w) = (S.D s r w : K⸨X⸩) := by
  simp only [distance,D,map_mul,map_sub,S.onLeft,S.onRight]

theorem chord_image (s r : A) (w : B) : S.embed (chord s r t w) =
    ((4 - S.D s r w : K⟦X⟧) : K⸨X⸩) / (S.D s r w : K⸨X⸩) := by
  simp only [chord,map_div₀,map_sub,map_ofNat,S.distance_image]

theorem mismatch_contact {s r : A} {w : B} (he : a s = b t) (hm : a r ≠ b w) :
    coeff 0 (S.D s r w) = 0 ∧ coeff 1 (S.D s r w) ≠ 0 := by
  simp [D,he,S.line,coeff_zero_eq_constantCoeff,S.residue,sub_eq_zero, hm.symm]

include S in
/-- One mismatching sheet is enough, regardless of all other sheets. -/
theorem mismatch [CharZero K] {s r : A} {w : B} (he : a s = b t) (hm : a r ≠ b w) :
    ¬ IsSquare (chord s r t w) := by
  obtain ⟨h0,h1⟩ := S.mismatch_contact he hm
  intro hs
  have h := hs.map S.embed
  rw [S.chord_image] at h
  apply not_isSquare_of_contact _ _ (.inl ⟨?_,h0,h1⟩) h
  rw [map_sub,h0,sub_zero,coeff_zero_eq_constantCoeff,map_ofNat]; norm_num

theorem distance_jet (s r : A) (w : B) :
    constantCoeff (S.D s r w) = (a s-b t)*(a r-b w) ∧
    coeff 1 (S.D s r w) = -(a r-b w) - b (S.deriv w)*(a s-b t) := by
  constructor
  · simp [D,S.residue]
  · simp [D,coeff_one_mul,S.tangent,S.residue,S.normalized]; ring

/-- A regular numerator test on a chart at `D = 4`. -/
theorem simple_four [CharZero K] {s r : A} {w : B}
    (h0 : (a s-b t)*(a r-b w) = 4)
    (h1 : -(a r-b w) - b (S.deriv w)*(a s-b t) ≠ 0) : ¬ IsSquare (chord s r t w) := by
  intro hs
  have h := hs.map S.embed
  rw [S.chord_image] at h
  obtain ⟨hz,hd⟩ := S.distance_jet s r w
  apply not_isSquare_of_contact _ _ (.inr ⟨?_,?_,?_⟩) h
  · rw [coeff_zero_eq_constantCoeff,map_sub,map_ofNat,hz,h0,sub_self]
  · rw [map_sub,show (4 : K⟦X⟧) = C 4 from (map_ofNat C 4).symm,coeff_C,if_neg one_ne_zero,
      zero_sub,neg_ne_zero,hd]; exact h1
  · rw [coeff_zero_eq_constantCoeff,hz,h0]; norm_num

end Chart

/-- No chart, valuation, disjointness of the *target* images, or ramification
hypothesis is an input apart from the actual original-field independence. -/
theorem all_sheets [IsAlgClosed k] [CharZero k] (ind : Separate A B)
    {s r : A} {t w : B} (ht : Parameter k t) (hsq : IsSquare (chord s r t w))
    (a : A →ₐ[k] K) (b : B →ₐ[k] K) (he : a s = b t) : a r = b w := by
  have := Algebra.charZero_of_charZero k K
  obtain ⟨S⟩ := chart A B ht ind a b
  exact not_not.mp fun hm ↦ S.mismatch he hm hsq

end
end Audit104.ChordDivisor
