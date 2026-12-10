import Submission.PlanePatch12
/-! Literal sigma-row name equality versus the true pair of signed field coordinates,
including comparisons between distinct slot sectors at *different* hot sites. -/
namespace Erdos101.PrimaryGeo12
open Board12 RankRows12
variable {A D K F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D) (ω : World A D K)
    (v : Rank×K → F) (sv : Agrees (sig ω) v) (ad : Admits {z | hot ω z=1} ax v)
    {t : Fin 4 → Rank → ℤ} {Y J : Type*} [Nonempty Y]
    (leg : Codes.Legal t (rowCode ax go back ω) Y J) (cov : Codes.Covered (rowCode ax go back ω))

include ad sv
theorem sigma_row_point (x y : {x // Codes.hot (rowCode ax go back ω) x}) (i j : Fin 4) :
    Sigma.mk i ((Codes.coherent_decode leg cov).row i x) = Sigma.mk j ((Codes.coherent_decode leg cov).row j y) ↔
    valuation ax v x i = valuation ax v y j := by
  have hotx : hot ω x.val = 1 := by simpa [Codes.hot,rowCode] using x.property
  have hoty : hot ω y.val = 1 := by simpa [Codes.hot,rowCode] using y.property
  have key : ∀a b, valuation ax v x a=valuation ax v y b → a=b := by
    intro a b h
    rcases lt_trichotomy a b with hab|hab|hab
    · exact False.elim ((ad.pattern.ordered ⟨x.val,hotx⟩ ⟨y.val,hoty⟩ hab).ne (congrArg Prod.fst h))
    · exact hab
    · exact False.elim ((ad.pattern.ordered ⟨y.val,hoty⟩ ⟨x.val,hotx⟩ hab).ne (congrArg Prod.fst h.symm))
  constructor
  · intro h; obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp h
    exact (row_point ax go back ω v sv leg cov i x y).mp (eq_of_heq h)
  · intro h; obtain rfl := key i j h
    exact congrArg (Sigma.mk i) ((row_point ax go back ω v sv leg cov i x y).mpr h)
end Erdos101.PrimaryGeo12
