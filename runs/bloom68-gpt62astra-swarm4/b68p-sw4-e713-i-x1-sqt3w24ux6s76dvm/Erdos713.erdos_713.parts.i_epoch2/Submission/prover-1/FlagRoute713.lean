import Submission.FlagRouteSplice
import Submission.FlagGuardRealize
import Submission.FlagGuardFresh

/-! # Dense robust sample to containment of the fixed guarded graph

Only the sample and a bounded fresh-step property are inputs. The coarse subdivision,
all its paths, the hinge and every guarded line's square pages are chosen in the proof. -/
namespace FlagWalk
open Finset Function SimpleGraph FlagGraph713
variable {V : Type*} {G : SimpleGraph V}

/-- Main deterministic interface, for any positive length and positive divisor. -/
theorem contained_of_denseSample (C : Complex G) {T ell M N : ℕ} (hT : 0 < T) (hl : 0 < ell)
    (dvd : ell ∣ T) (hN : routeSize T ≤ N) (hM : routeSize T ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 100 * badPairs C ell M sample ≤ N*N) (fresh : Fresh C (guardBudget (T-2))) : H (T-2) ⊑ G := by
  obtain ⟨r⟩ := route_of_denseSample_pos C hT hl dvd hN hM sample inj dense
  exact contained_of_flagRoute C fresh r

/-- Kernel version of the deterministic interface. There is no extra sign or support
hypothesis on the stationary weights. -/
theorem contained_of_diffuse_denseSample (C : Complex G) {T ell M N : ℕ}
    (hT : 0 < T) (hl : 0 < ell) (dvd : ell ∣ T) (hN : routeSize T ≤ N) (hM : routeSize T ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 100 * badPairs C ell M sample ≤ N*N) {p : ℝ} (hd : C.diffuse p)
    (small : (guardBudget (T-2) : ℝ)*p < 1) : H (T-2) ⊑ G :=
  contained_of_denseSample C hT hl dvd hN hM sample inj dense (fresh_of_diffuse C hd small)

/-- Dyadic form: the graph, the sample size bound and both freshness budgets are all
fixed by `D`, not by the scale `s` returned by entropy. Includes `D=s=0`. -/
theorem contained_of_dyadic_denseSample (C : Complex G) {D s M N : ℕ}
    (hs : s ≤ D) (hN : routeSize (2^D) ≤ N) (hM : routeSize (2^D) ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 100 * badPairs C (2^s) M sample ≤ N*N) {p : ℝ} (hd : C.diffuse p)
    (small : (guardBudget (2^D-2) : ℝ)*p < 1) : H (2^D-2) ⊑ G :=
  contained_of_diffuse_denseSample C (Nat.two_pow_pos D) (Nat.two_pow_pos s) (Nat.pow_dvd_pow 2 hs)
    hN hM sample inj dense hd small

/-- The same embedding when `.01 N²` counts *unordered* bad pairs, each represented by
`i<j`. Symmetry used here is reversal of the cross-active paths, not of positive `K`. -/
theorem contained_of_denseUnorderedSample (C : Complex G) {T ell M N : ℕ} (hT : 0 < T) (hl : 0 < ell)
    (dvd : ell ∣ T) (hN : routeSize T ≤ N) (hM : routeSize T ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 100 * badUnorderedPairs C ell M sample ≤ N*N) (fresh : Fresh C (guardBudget (T-2))) : H (T-2) ⊑ G := by
  have d : 50 * badDistinctPairs C ell M sample ≤ N*N := by rw [badDistinctPairs_eq_twice]; omega
  obtain ⟨r⟩ := route_of_denseDistinctSample C hT hl dvd hN hM sample inj d
  exact contained_of_flagRoute C fresh r

/-- One blocker constant can be fixed before the scale is selected. -/
def totalBudget (T : ℕ) : ℕ := max (routeSize T) (guardBudget (T-2))

theorem contained_of_oneBudget_denseSample (C : Complex G) {T ell M N : ℕ}
    (hT : 0 < T) (hl : 0 < ell) (dvd : ell ∣ T) (hN : routeSize T ≤ N) (hM : totalBudget T ≤ M)
    (sample : Fin N → C.F) (inj : Injective (labels C sample))
    (dense : 100 * badPairs C ell M sample ≤ N*N) {p : ℝ} (hd : C.diffuse p)
    (small : (M:ℝ)*p < 1) : H (T-2) ⊑ G :=
  contained_of_denseSample C hT hl dvd hN ((le_max_left ..).trans hM) sample inj dense
    ((fresh_of_diffuse C hd small).mono ((le_max_right ..).trans hM))

end FlagWalk
