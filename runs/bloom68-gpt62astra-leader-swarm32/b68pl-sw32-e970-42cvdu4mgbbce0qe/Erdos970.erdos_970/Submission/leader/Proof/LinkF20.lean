import Submission.Proof.F23
import Submission.Proof.Face20
import Submission.Proof.EArm23

/-! Instantiate the abstract host front with the genuine CRT interval square. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Host20
open Finset Real Masked23
noncomputable section

def cross : Cross := fun a H drop b L B X R ↦
  2*raw a H drop b L (Icc 1 B) (largePairs X R) + raw a H drop b L L (largePairs X R)

theorem verified_front : Front survivors cross := by
  obtain ⟨K,hK,hf⟩ := host_level
  refine ⟨K,hK,?_⟩
  intro L P B X R H hL hsf hP hB hBR hX hXR hBH hRH a drop b r hcrt Ω T hΩ hT hgain hbd herr
  have hD : Disjoint (Icc 1 B) L := disjoint_left.mpr (fun d hd hl ↦ (mem_Ioc.mp (hL hl)).1.not_ge (mem_Icc.mp hd).2)
  have hfac : ∀ n∈Icc 1 B ∪ L, n.primeFactors ⊆ P := by
    intro n hn p hp
    apply hP
    apply Nat.mem_primesLE.mpr
    refine ⟨?_, Nat.prime_of_mem_primeFactors hp⟩
    rcases mem_union.mp hn with hn | hn
    · exact (Nat.le_of_dvd (by have := (mem_Icc.mp hn).1; omega) (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.mp hn).2
    · exact (hsf n hn).2 p hp
  have hG0 : log (B+1:ℝ) ≤ gain (Icc 1 B) := by
    have h := (Erdos970.Harmonic23.mass_sum_harmonic.choose_spec.2 B).1
    exact le_trans (by simpa only [Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic B) h
  have hG1 : (∑d∈L,(d.totient:ℝ)⁻¹) = gain L := by
    apply sum_congr rfl
    intro d hd
    simp [Erdos970.Harmonic23.mass, (hsf d hd).1]
  apply hf (subset_refl (Icc 1 B)) (fun x hx ↦ mem_Icc.mpr ⟨by have := (mem_Ioc.mp (hL hx)).1; omega,(mem_Ioc.mp (hL hx)).2⟩)
      hD hfac hB hBR hX hXR hBH hRH a drop b r hcrt Ω T hΩ hT (hgain.trans (add_le_add hG0 hG1.le)) hbd herr

end
end Erdos970.Host20
