import Submission.Proof.VelocityReflectBase
import Submission.Proof.CrossPowerIso

/-! # The ordinary position walls have a linear incidence bill

A static table here is indexed by distinct sites. Two distinct witnesses per
site suffice; in particular a coincident pin circle does not escape the count.
-/
namespace Audit104.VelocityReflect
noncomputable section
open Finset
open scoped ComplexConjugate Classical

def Witnessed (P S : Finset ℂ) : Prop :=
  ∀ s ∈ S, ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist s p = 1 ∧ dist s q = 1

theorem Witnessed.mono {P S S' : Finset ℂ} (h : Witnessed P S) (hs : S' ⊆ S) : Witnessed P S' :=
  fun s hm ↦ h s (hs hm)

/-- Cost of a single circular position test, with arbitrary real radius. -/
theorem circle_card {P S : Finset ℂ} (h : Witnessed P S) (b : ℂ) (r : ℝ) :
    (S.filter (fun s ↦ dist s b = r)).card ≤ P.card * 2 := by
  let F (p : ℂ) := S.filter fun s ↦ p ≠ b ∧ dist s p = 1 ∧ dist s b = r
  refine (card_le_card (t := P.biUnion F) ?_).trans (card_biUnion_le_card_mul _ _ _ ?_)
  · intro s hs
    obtain ⟨hs,hd⟩ := mem_filter.mp hs
    obtain ⟨p,hp,q,hq,hpq,hsp,hsq⟩ := h s hs
    by_cases e : p = b
    · exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hs, e ▸ hpq.symm, hsq,hd⟩⟩
    · exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hs,e,hsp,hd⟩⟩
  · intro p _
    by_cases e : p = b
    · simp [F, e]
    · exact CrossPower.two_circle_card_le_two e fun s hs ↦ (mem_filter.mp hs).2.2

/-- `Re ((b-s)(b'-conj s)-1)=0`. Its leading quadratic form is `normSq s`.
Completing the square exhibits a genuine circle of positive radius. -/
def PoleCircle (b b' s : ℂ) := ((b-s)*(b'-conj s)).re = 1

theorem poleCircle_iff (b b' s : ℂ) : PoleCircle b b' s ↔
    dist s ((b+conj b')/2) = Real.sqrt (1 + Complex.normSq ((b-conj b')/2)) := by
  have hr : 0 ≤ 1 + Complex.normSq ((b-conj b')/2) := add_nonneg zero_le_one (Complex.normSq_nonneg _)
  rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr, dist_eq_norm, Complex.sq_norm]
  simp only [PoleCircle, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.add_re, Complex.add_im]
  constructor <;> intro h <;> linarith only [h]

theorem poleCircle_card {P S : Finset ℂ} (h : Witnessed P S) (b b' : ℂ) :
    (S.filter (PoleCircle b b')).card ≤ P.card * 2 := by
  simpa only [poleCircle_iff] using circle_card h ((b+conj b')/2) (Real.sqrt (1 + Complex.normSq ((b-conj b')/2)))

end
end Audit104.VelocityReflect
