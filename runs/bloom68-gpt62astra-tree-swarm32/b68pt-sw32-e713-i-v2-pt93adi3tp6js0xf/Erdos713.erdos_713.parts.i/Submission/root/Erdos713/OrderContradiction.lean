import Submission.Erdos713.LiftOrder
import Submission.Erdos713.CoreOrder

/-! # The quotient of a free approximate blow-up cannot have an intermediate order -/
namespace Erdos713.BoolNet
open SimpleGraph Finset Filter
open scoped Classical

/-- Estimates requested of the quotient, at a precision fixed *before* choosing the blow-up
multiplicity. `I` and the bags may depend on the graph and its order. -/
structure PlaneBags {I U : Type} [Fintype I] (Q : SimpleGraph I) (G : SimpleGraph U)
    (C : I → Finset U) (K t q : ℕ) (δ : ℝ) : Prop where
  sep : ∀ ⦃i j x⦄, x∈C i → x∈C j → i=j
  room : ∀ i, t ≤ (C i).card + t/K
  miss : ∀ i j, Q.Adj i j → (((C i) ×ˢ (C j)).filter fun z ↦ ¬G.Adj z.1 z.2).card ≤ (t/K)^2
  lo : (1-δ)*(q:ℝ)^2 ≤ (Fintype.card I:ℝ)
  hi : (Fintype.card I:ℝ) ≤ (1+δ)*(q:ℝ)^2
  hd : ∀ i, (Dg Q i:ℝ) ≤ (1+δ)*q
  vol : (1-δ)*Fintype.card I*q ≤ ∑ i, (Dg Q i:ℝ)
  l1 : defect Q ≤ δ*(Fintype.card I:ℝ)^2

theorem bad_mid_bags (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ q0 : ℕ,
    ∀ {I U : Type} [Fintype I] [Nonempty U] {t j q : ℕ} (ht : liftMin k ≤ t) (hq : q0 ≤ q)
      (hj : q = oddOrder j) (G : SimpleGraph U) (hf : (test.graph k t).Free G) (Q : SimpleGraph I)
      (C : I → Finset U), ¬PlaneBags Q G C (liftMin k) t q δ := by
  obtain ⟨δ,hδ,hδ',q0,_,H⟩ := coreOrder.{0} (liftMin k) (1/10) (by norm_num) le_rfl
  obtain ⟨Q0,hQ0⟩ := exists_nat_ge q0
  refine ⟨δ,hδ,hδ',Q0,?_⟩
  intro I U _ _ t j q ht hq hj G hf Q C d
  obtain ⟨W,hW,_,lo,hi,hc⟩ := H Q q (hQ0.trans (by exact_mod_cast hq))
    d.lo d.hi d.hd d.vol d.l1
  have hn := no_failure_core ht hf C d.sep d.room d.miss W (CoreInduce.minDg_induce Q hW)
  refine oddOrder_gap (j:=j) ?_ ?_ (hc hn)
  · rw [←hj]; linarith
  · rw [←hj]; linarith

/-- Preparatory choice of a large multiplicity satisfying the independent divisibilities
from the stability and the lifting lemmas. -/
lemma multiple_atTop (m K T : ℕ) (hm : 0 < m) (hK : 0 < K) :
    ∃ t : ℕ, T ≤ t ∧ 0 < t ∧ m ∣ t ∧ K ∣ t := by
  refine ⟨m*K*(T+1),?_,by positivity, dvd_mul_of_dvd_left (dvd_mul_right m K) _,
    dvd_mul_of_dvd_left (dvd_mul_left K m) _⟩
  have hp : 0 < m*K := by positivity
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ hp)

end Erdos713.BoolNet
