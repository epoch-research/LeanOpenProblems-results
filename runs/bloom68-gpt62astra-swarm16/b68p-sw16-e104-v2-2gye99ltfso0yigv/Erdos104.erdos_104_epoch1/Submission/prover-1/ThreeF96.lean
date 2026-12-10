import Submission.F96SupportReal
import Submission.ThreeCutoff
namespace Erdos104.ThreePort
open Finset F96SupportLift
attribute [local instance low] Classical.propDecidable
theorem threePower_of_cutoff {D B h : ℕ} (hc : Cutoff D B h) : ThreePower D (B+1) h := by
  intro F G H Q a b c n j _hj large ha hb hd stars supp
  let p (e : Q) := ![a e,b e,c e]
  let eqs := ![F.val,G.val,H.val]
  have cap (i : Fin 3) : (univ.image fun e => p e i).card ≤ n := by
    fin_cases i <;> first | exact ha | exact hb | exact hd
  have dif (e : Q) : Function.Injective (p e) := by
    obtain ⟨ab,ac,bc⟩ := (stars e).1
    intro i k eq
    fin_cases i <;> fin_cases k <;> first | rfl | exact False.elim (ab eq) | exact False.elim (ac eq) | exact False.elim (bc eq) | exact False.elim (ab eq.symm) | exact False.elim (ac eq.symm) | exact False.elim (bc eq.symm)
  have unit (e : Q) (i : Fin 3) : ‖p e i - e.val‖ = 1 := by
    rw [← dist_eq_norm']
    fin_cases i <;> first | exact (stars e).2.1 | exact (stars e).2.2.1 | exact (stars e).2.2.2
  have good (i : Fin 3) : eqs i ≠ 0 ∧ (eqs i).totalDegree ≤ D := by
    fin_cases i <;> first | exact F.property | exact G.property | exact H.property
  have on (e : Q) (i : Fin 3) : MvPolynomial.eval ![(p e i).re,(p e i).im] (eqs i) = 0 := by
    fin_cases i <;> first | exact (supp e).1 | exact (supp e).2.1 | exact (supp e).2.2
  by_contra! mass
  have hsmall := hc Q p eqs n j cap dif unit good on mass.le
  have hpos : 0 < (j+1)^h := by positivity
  rw [add_mul,one_mul] at large
  omega
end Erdos104.ThreePort
