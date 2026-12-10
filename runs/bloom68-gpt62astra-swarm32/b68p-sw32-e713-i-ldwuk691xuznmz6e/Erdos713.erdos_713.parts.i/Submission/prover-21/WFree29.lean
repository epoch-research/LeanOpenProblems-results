import Submission.WPeak
import Submission.BallFree29

/-! # Uniform absence of the original two-swap pattern in the rounded quotient -/
open Filter SimpleGraph Finset Fintype
open scoped Classical symmDiff

namespace Erdos713.WPeak
universe u

private def roomBound (m M : ℕ) : ℝ :=
  2 * ((Fintype.card (WPattern.Point M) : ℝ)*(8*m)+Fintype.card (WPattern.Line M)+
      Fintype.card (WPattern.Point M)+(Fintype.card (WPattern.Point M))*(m*(m*5)))

/-- The quantifiers on `n` are uniform in the chosen quotient, its representatives, and the
small positive radius. `M=m` gives the graph family `F m hm` used by the lower bound. -/
theorem eventually_quotient_noHosted (m M : ℕ) {hm : 3 ≤ m} (hm' : 4 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (_ : (H m M hm).Free G)
      {I : Type u} (Q : I → I → Prop) (C : I → Finset (Fin n)) (cen rep : I → Fin n) (ε D : ℝ),
      ε ≤ 1/1000 → 0 < D → D^2 = (4*(m:ℝ))*n →
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
      (∀ i, cen i ∈ C i) → (∀ i, rep i ∈ C i) →
      (∀ i, (1-20*ε)*(4*(m:ℝ)) ≤ #(C i) ∧ (#(C i) : ℝ) ≤ (1+20*ε)*(4*m)) →
      (∀ i, |(G.degree (cen i) : ℝ)/D-1| ≤ ε) →
      (∀ i, ∀ x ∈ C i, (#(G.neighborFinset (cen i) ∆ G.neighborFinset x) : ℝ) ≤ 5*ε*D) →
      (∀ i j, Q i j → 15*#(C i) ≤ 16*((C i).filter fun x => G.Adj x (rep j)).card) →
      ¬ ClanLift.Hosted (@WPattern.Inc M) Q := by
  have hmpos : (1 : ℝ) ≤ 4*m := by exact_mod_cast (by omega : 1 ≤ 4*m)
  filter_upwards [((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (roomBound m M ^ 2)))] with n hn
  intro G h I Q C cen rep ε D hε hD hd dis cOK rOK size deg ball hQ
  refine PortGraph.noHosted (@WPattern.Inc M) (WPattern.slot hm) hm' G C cen rep Q (5*ε*D) D h dis
    cOK rOK ?_ hQ ?_ ?_ ?_ ?_ ?_
  · intro i
    have hi := size i
    push_cast
    have h1 := mul_le_mul_of_nonneg_right hε (m.cast_nonneg (α:=ℝ))
    constructor <;> nlinarith
  · intro i
    have hh := (abs_le.mp (deg i)).1
    have hdiv : 1-ε ≤ (G.degree (cen i):ℝ)/D := by linarith
    have := (le_div_iff₀ hD).mp hdiv
    nlinarith [mul_le_mul_of_nonneg_right hε hD.le]
  · intro i x hx
    convert! ball i x hx using 3
    ext v; simp only [mem_symmDiff]
  · have hp := mul_le_mul_of_nonneg_right hε (show 0 ≤ D by positivity)
    nlinarith
  · change roomBound m M ≤ D
    have hn' : roomBound m M ^ 2 ≤ (n:ℝ) := hn
    nlinarith [mul_le_mul_of_nonneg_right hmpos (n.cast_nonneg (α:=ℝ)), sq_nonneg (D + roomBound m M)]
  · apply PortGraph.at_most_three (WPattern.slot (m:=3) le_rfl)
    intro p l j h1 h2 hh
    exact WPattern.slot_eq le_rfl h1 h2 hh

end Erdos713.WPeak
#print axioms Erdos713.WPeak.eventually_quotient_noHosted
