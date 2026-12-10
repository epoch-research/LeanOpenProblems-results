import Submission.OrderBase
import Submission.OrderScreen
import Submission.OrderForce
import Submission.OrderScale

/-! # Order rigidity at the characteristic-two midpoints

A square-free, non-Fano-free ordinary graph cannot asymptotically attain the
pair-counting bound on vertex counts near twice a power of four.
-/

namespace Cap713
open SimpleGraph Filter
open scoped Classical Topology

theorem linear_of_cycle4_free {n : ℕ} {X : SimpleGraph (Fin n)}
    (hf : (cycleGraph 4).Free X) : OrderFrame.Linear X := by
  intro a b l m hal ham hbl hbm hab
  by_contra hlm
  apply hf
  refine ⟨⟨⟨![a,l,b,m], ?_⟩, ?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first
      | exact hal
      | exact hal.symm
      | exact ham
      | exact ham.symm
      | exact hbl
      | exact hbl.symm
      | exact hbm
      | exact hbm.symm
      | exact absurd h (by decide)
  · change Function.Injective ![a,l,b,m]
    have hal' := hal.ne
    have ham' := ham.ne
    have hbl' := hbl.ne
    have hbm' := hbm.ne
    intro i j e
    fin_cases i <;> fin_cases j <;> dsimp at e <;> first | rfl | contradiction | exact False.elim (hal' e.symm) | exact False.elim (ham' e.symm) | exact False.elim (hbl' e.symm) | exact False.elim (hbm' e.symm) | exact False.elim (hab e.symm) | exact False.elim (hlm e.symm)

theorem finite_fano_count {n w : ℕ} (X : SimpleGraph (Fin n)) (hl : OrderFrame.Linear X)
    (hf : N.Free X) (hd : ∀ v, X.degree v ≤ w) :
    n^4 ≤ (OrderFrame.fanoQuadrangles X).card + 200*(n^3 + n^2*w^3 +
      ((OrderDesign.missing X).card + n*w)*(n^2 + w^4)) := by
  have h₁ := OrderDesign.card_bases_bound X hl hd
  have h₂ := OrderDesign.card_readies_bound X hl hd
  have h₃ := OrderDesign.card_readies_le_fano X hl hf
  simp only [add_mul, mul_add] at h₁ h₂ ⊢
  omega

/-- Form for use on the peeled ordinary quotient of a cap-free host. -/
theorem order_not_midpoint (n k : ℕ → ℕ) (X : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop)
    (hnmid : Tendsto (fun i ↦ (n i : ℝ) / (2 * (4 : ℝ)^(k i))) atTop (𝓝 1))
    (hC4 : ∀ i, (cycleGraph 4).Free (X i)) (hN : ∀ i, N.Free (X i))
    (hdens : Tendsto (fun i ↦ (2 : ℝ) * (X i).edgeFinset.card / (n i : ℝ)^(3/2 : ℝ))
      atTop (𝓝 1)) : False :=
  OrderScale.not_midpoint_of_count 200 (fun _ _ Y ↦ finite_fano_count Y) n k X hn hnmid
    (fun i ↦ linear_of_cycle4_free (hC4 i)) hN hdens

end Cap713
