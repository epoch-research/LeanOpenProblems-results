import Submission.Erdos713.OrderContradiction
import Submission.Erdos713.EarCover

/-! # Parameter order in the counterexample: choose the multiplicity before the host order -/
namespace Erdos713.BoolNet
open SimpleGraph Finset Filter
open scoped Classical

/-- Almost all of the degree sum remains after deleting the edges with too many disjoint ears. -/
def CanClean (k : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), (test.graph k t).Free G →
      (1-ε/10)*(n:ℝ)*Real.sqrt ((t:ℝ)*n) < 2*(G.edgeFinset.card:ℝ) →
      ∃ J : SimpleGraph (Fin n), J ≤ G ∧
        (1-ε)*(n:ℝ)*Real.sqrt ((t:ℝ)*n) ≤ ∑ v, (J.degree v:ℝ) ∧
        ∀ x y, J.Adj x y → ∀ r : ℕ, HasManyEars J x y r → (r:ℝ) ≤ (2+ε)*t

/-- The finite incidence stability statement at the accuracy needed for the arithmetic obstruction.
The integer `m` imposes a divisibility condition, not a restriction on the geometric order `q`.
-/
def CanReduce (K : ℕ) (δ : ℝ) : Prop := ∃ m : ℕ, 0 < m ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℕ,
  ∀ t ≥ T, m ∣ t → K ∣ t → ∃ Q0 : ℕ, ∀ q ≥ Q0, 0 < t → 0 < q →
    ∀ G : SimpleGraph (Fin (t*q^2)),
      (∀ x y, G.Adj x y → ∀ r : ℕ, HasManyEars G x y r → (r:ℝ) ≤ (2+ε)*t) →
      (1-ε)*(t*q^2:ℕ)*((t:ℝ)*q) ≤ ∑ v, (G.degree v:ℝ) →
      ∃ (I : Finset (Fin (t*q^2))) (Q : SimpleGraph I) (C : I → Finset (Fin (t*q^2))),
         PlaneBags Q G C K t q δ

lemma false_of_middle (k : ℕ) (hc : CanClean k) (hr : ∀ {K : ℕ} {δ : ℝ},
    0 < K → 0 < δ → δ ≤ 1 → CanReduce K δ) : ¬AllPure := by
  intro hp
  let K := liftMin k
  have hK : 0 < K := liftMin_pos k
  obtain ⟨δ,hδ,hδ',Q0,hQ⟩ := bad_mid_bags k
  obtain ⟨m,hm,ε,hε,T,red⟩ := hr hK hδ hδ'
  obtain ⟨t0,hct⟩ := eventually_atTop.mp (hc ε hε)
  obtain ⟨t,hlarge,ht,hm',hK'⟩ := multiple_atTop m K (max T (max K t0)) hm hK
  have hkt : K ≤ t := by omega
  obtain ⟨Q1,actual⟩ := red t (by omega) hm' hK'
  obtain ⟨N,hcn⟩ := eventually_atTop.mp (hct t (by omega))
  obtain ⟨j,q,n,_,hq,hn,hj,rfl,G,hf,hG⟩ := dense_midpoint hp k t (max Q0 (max Q1 1)) 0 N ht (ε/10) (by positivity)
  have hq' : 0 < q := by omega
  letI : Nonempty (Fin (t*q^2)) := Fin.pos_iff_nonempty.mp (by positivity)
  obtain ⟨J,hJG,hv,hbook⟩ := hcn _ hn G hf hG
  have hfJ : (test.graph k t).Free J := fun h => hf (h.trans (IsContained.of_le hJG))
  have hsq : Real.sqrt ((t:ℝ)*(t*q^2:ℕ)) = t*q := by
    push_cast
    rw [show (t:ℝ)*((t:ℝ)*q^2)=(t*q)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hsq] at hv
  obtain ⟨I,Q,C,bd⟩ := actual q (by omega) ht hq' J hbook hv
  exact hQ hkt (by omega) hj J hfJ Q C bd
end Erdos713.BoolNet
