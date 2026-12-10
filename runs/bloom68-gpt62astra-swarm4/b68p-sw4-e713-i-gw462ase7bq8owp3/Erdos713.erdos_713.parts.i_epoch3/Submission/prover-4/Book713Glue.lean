import Submission.Book713GlueCoverage
import Submission.Book713GlueBase

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Actual book control at the ambient peeling scale and at the base extraction
scale. No finite control, counting, or stability hypotheses remain. -/
namespace Erdos713.Peel
open Filter Finset SimpleGraph
open scoped Classical

/-- Fix the requested base loss and peeling level first; one fixed positive
host tolerance and one large-order cutoff then work for every host graph. -/
theorem eventually_stableBase (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q : ℕ in atTop, ∀ L : SimpleGraph (Fin (5*q^2)), D9Free L →
      (1-δ)*25*(q : ℝ)^3 ≤ 2*(L.edgeFinset.card : ℝ) → StableBase L K ε := by
  obtain ⟨δ,hδ,h⟩ := Book713.eventually_hasCore_of_finiteControl (@Book713.finiteControl) K ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with q hq
  intro L hf hd
  apply stableBase_of_hasCore
  apply hq L ((free_iff_bookFree L).mp hf)
  simpa only [Book713.dartCount_eq,Nat.cast_mul,Nat.cast_ofNat] using hd

/-- Explicit theorem at the loss used by `OneSide.near_core`. -/
theorem actual_dense_base :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, ∀ q ≥ Q, ∀ L : SimpleGraph (Fin (5*q^2)), D9Free L →
      (1-δ)*25*(q : ℝ)^3 ≤ 2*(L.edgeFinset.card : ℝ) →
      ∃ b : ℕ, ∃ B : SimpleGraph (Fin b), Nonempty ((OneSide.blow B 5).Copy L) ∧
        b ≤ q^2 ∧ CodegUnique B ∧ (cycleGraph 4).Free B ∧
        (1-1/10^150)*(q : ℝ)^3 ≤ 2*(B.edgeFinset.card : ℝ) := by
  obtain ⟨δ,hδ,h⟩ := eventually_stableBase 0 (1/10^150) (by norm_num)
  refine ⟨δ,hδ,eventually_atTop.mp ?_⟩
  filter_upwards [h] with q hq
  intro L hf hd
  obtain ⟨b,B,how,card,unique,free,_,dense⟩ := hq L hf hd
  exact ⟨b,B,how,card,unique,free,dense⟩

/-- Single finite cutoff for composing the detector proof with a near-dense
D9-free remainder at any missing order `3*2^j`. No asymptotic parameter has to
be chosen as a function of the host. -/
theorem actual_d9_detector :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, ∀ j : ℕ, Q ≤ 3*2^j →
      ∀ L : SimpleGraph (Fin (5*(3*2^j)^2)), D9Free L →
      (1-δ)*25*((3 : ℝ)*2^j)^3 ≤ 2*(L.edgeFinset.card : ℝ) → Nonempty (OneSide.F.Copy L) := by
  obtain ⟨δ,hδ,h⟩ := eventually_stableBase 0 (1/10^150) (by norm_num)
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp h
  refine ⟨δ,hδ,max Q (10^160),?_⟩
  intro j hj L hf he
  apply detector_of_stableBase (le_trans (le_max_right ..) hj) (K := 0)
  apply hQ _ ((le_max_left ..).trans hj) L hf
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he

end Erdos713.Peel
