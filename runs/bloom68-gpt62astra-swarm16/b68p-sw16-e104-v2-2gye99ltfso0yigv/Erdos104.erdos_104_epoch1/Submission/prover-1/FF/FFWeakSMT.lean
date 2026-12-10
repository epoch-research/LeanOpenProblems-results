import Submission.FF.FFLaurent
import Submission.FF.FFGlobalDeriv
import Submission.WeakSMT.InterpolatingJet

/-! A concrete weak moving-target truncation bound over a fixed function field. -/

namespace Erdos104.FFWeakSMT

open TauCeti Filter FFAtlas FFLaurent FFHeight FFGlobalDeriv Disc

variable {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
variable (hF : IsFunctionField k F) (D : Derivation k F F) (hD : D ≠ 0)

/-- The differential Laurent chart at each place has frame `e(Dπ)`. -/
noncomputable def chart (P : Place k F) : Chart F k D where
  e := localEmb hF D hD P
  lam := localEmb hF D hD P (D (π P))
  nlam := (map_ne_zero _).mpr (dπ_ne_zero hF D hD P)
  compat := localEmb_deriv hF D hD P

/-- The full global differential atlas, constructed from the function field. -/
noncomputable def atlas : Atlas F k (Place k F) where
  D := D
  c := chart hF D hD
  h := height k
  hzero s := by simpa [chart] using height_eq_finsum_pos hF s
  hpole s := by simp [Disc.pole, chart, height]
  loc s := by
    apply eventually_cofinite.mpr; simpa [chart] using Place.finite_setOf_ord_ne_zero hF s
  ram := by
    apply eventually_cofinite.mpr
    simp only [chart, order_localEmb]
    exact (finite_clock_defect hF D hD).subset (fun P hP => ⟨π P, ord_π P, hP⟩)

include hF in
/-- For arbitrary fixed targets `S` on a function field over algebraically closed
characteristic-zero constants, the total multiplicity above the first digit has
sublinear (in `|S|`) height cost. No genus or rank constraint on `F` is imposed. -/
theorem weak_truncation (S : Finset F) (d l : ℕ) (hS : S.card < (d+1)*(l+1)) :
    ∃ C : ℕ, ∀ (s : F) (T : Finset (Place k F)),
      ∑ P ∈ T, ∑ a ∈ S, ((P.ord (s-a)).toNat - 1) ≤ (d+2*l)*height k s + C := by
  obtain ⟨δ,hδ⟩ := exists_nonzero_derivation hF
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  simpa only [Disc.Atlas.bill, Disc.Chart.excess, atlas, chart, order_localEmb] using weak_SMT (atlas hF δ hδ) S d l hS

end Erdos104.FFWeakSMT

#print axioms Erdos104.FFWeakSMT.weak_truncation
