import Mathlib

noncomputable section
open ComplexConjugate Complex Polynomial
open scoped Polynomial
namespace HN.Grid

private abbrev B := ↥(algebraicClosure ℚ ℂ)

def algRet : ℂ →ₗ[↥(algebraicClosure ℚ ℂ)] ↥(algebraicClosure ℚ ℂ) :=
  (Algebra.linearMap B ℂ).leftInverse

@[simp] lemma algRet_apply (z:B) : algRet (z:ℂ) = z := by
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (algebraMap B ℂ).injective) z

@[simp] lemma algRet_rat (q:ℚ) : algRet (q:ℂ) = (q:B) := by
  convert algRet_apply (q:B) using 1
  simp

@[simp] lemma algRet_one : algRet 1 = 1 := by simpa using algRet_apply (1:B)

lemma algRet_mul (u:B) (z:ℂ) : algRet ((u:ℂ)*z) = u*algRet z := algRet.map_smul u z

lemma unit_rat_re_mem {u : ℂ} (hu : ‖u‖=1) (hr : ∃ q:ℚ, u.re=(q:ℝ)) :
    u ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨q,hq⟩ := hr
  apply mem_algebraicClosure_iff'.mpr
  refine ⟨X^2 - C (2*q)*X + 1, ?_, ?_⟩
  · monicity!
  · change aeval u (X^2 - C (2*q)*X + 1) = 0
    simp only [map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one]
    have h2 : (2*(q:ℂ)) = u+conj u := by rw [add_conj,hq]; push_cast; rfl
    have h1 : u*conj u=1 := by rw [mul_conj,normSq_eq_norm_sq,hu]; norm_num
    norm_num only [eq_ratCast, Rat.cast_ofNat]; rw [h2]; linear_combination -h1

end HN.Grid
