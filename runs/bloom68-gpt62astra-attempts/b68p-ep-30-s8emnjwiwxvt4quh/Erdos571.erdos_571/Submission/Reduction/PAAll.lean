import Submission.Reduction.PAUpper
import Submission.Light.PLLight
import Submission.Heavy.PHHeavy
import Submission.Construction.PBAll

/-! Optional concrete handoff. `PAUpper` alone is sufficient for the
reduction from `PP.LightBound` and `PP.HeavyBound`. Here we apply the
proved estimates and PB's conversion to a single ordinary graph. -/
namespace PP.PA
open SimpleGraph Filter Asymptotics
noncomputable section

/-- Arbitrary-host forcing for the budgeted private page, with the actual
light and heavy theorems substituted. -/
theorem budget_all_host {T : Page} {β : ℝ} (h : T.lo < T.hi) (hk : 2 ≤ T.k) (hb : 0 < β)
    (hshort : β*(T.k : ℝ) < 1) (hbudget : T.Budget β) (t : ℕ) : AllHost T t β :=
  all_host hb (PP.light T h hk β hb hshort hbudget) (PP.heavy T h hk) t

/-- Ordinary extremal number of the PB graph, for every positive multiplicity. -/
theorem power_upper {T : Page} {β : ℝ} (h : T.lo < T.hi) (hk : 2 ≤ T.k) (hb : 0 < β)
    (hshort : β*(T.k : ℝ) < 1) (hbudget : T.Budget β) (t : ℕ) (ht : 0 < t) :
    (fun n : ℕ => (extremalNumber n (PB.graph T t) : ℝ)) =O[atTop] (fun n => (n : ℝ)^(1+β)) :=
  extremal_upper hb (PP.light T h hk β hb hshort hbudget) (PP.heavy T h hk) t (PB.graph T t)
    (fun _ => (PB.packed_iff h ht).mp)

/-- Direct argument for `PB.Seed.theta` and `PB.bc_realization_of_upper`. -/
theorem seed_upper {T : Page} {β : ℝ} (S : PB.Seed T β) (t : ℕ) (ht : 0 < t) :
    (fun n : ℕ => (extremalNumber n (PB.graph T t) : ℝ)) =O[atTop] (fun n => (n : ℝ)^(1+β)) :=
  power_upper S.span S.length S.pos_beta S.short S.budget t ht

/-- Same upper for the labelled graph on `Fin (PB.order T t)`. -/
theorem labelled_upper {T : Page} {β : ℝ} (S : PB.Seed T β) (t : ℕ) (ht : 0 < t) :
    (fun n : ℕ => (extremalNumber n (PB.labelled T t) : ℝ)) =O[atTop] (fun n => (n : ℝ)^(1+β)) := by
  simpa only [extremalNumber_congr_right (PB.labelledIso T t)] using seed_upper S t ht

end
end PP.PA
