import Submission.Proof.Work.CoreSetup31
import Submission.Proof.Work.BlueGood21
import Submission.Proof.Work.PromotionMask2
import Submission.Proof.Work12.SplitPacking

/-! .                                                                       -/
namespace Erdos1083.CoreMasks31

open Module (finrank)
open QuadraticMap PolarClaims5 CoreSetup31

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
variable (Q : QuadraticForm ℝ E) {d e k R L : ℕ}

open Classical in
/-- .                                                                           
                                                                                     -/
theorem blue_good (K : Space E) (hK : K ≤ H Q K) (hr : finrank ℝ K = k)
    (Y : Finset (Space E)) (hY : Good (RealCanon (associated Q)) d k R Y)
    (hstar : ∀ V ∈ Y, K ≤ V ∧ Perp (associated Q) V V) :
    Good (RealCanon (associated (quotQ Q K hK))) (d-k) 0 R (Y.image (push Q K)) :=
  BlueGood21.blue_good_associated ⟨associated_isSymm ℝ Q⟩ hK hr hY
    (fun V hv ↦ (hstar V hv).1) (fun V hv ↦ (perp_iff ..).mp (hstar V hv).2)

/-- .                                                                           
                                                                             -/
theorem precharge (hN : finrank ℝ E = 2*d+2) (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1)
    (he : e < d) (hk : k < d) (hR : 1 ≤ R) (hL : 2 ≤ L)
    (X Y : Finset (Space E)) (hY : Good (RealCanon (associated Q)) d k R Y)
    (S : Finset (Space E × Space E)) (hS : S ⊆ ordinary (associated Q) d e k R L X Y) :
    ∃ T ⊆ S, (∀ z ∈ T, ∀ M, MaxNull (associated Q) d M → z.1 ≤ M → z.2 ≤ M →
      ¬ Rich Y (d-k) R L M) ∧ S.card ≤ T.card + L*4*R^((d-e)+(d-k)-1) := by
  obtain ⟨T, hTS, hclean, hbill⟩ := PromotionMask2.clean S hS he
    (SplitPacking.good_packing Q hN hp hn hk hR hL Y hY)
  exact ⟨T, hTS, fun z hz M hm hx hy rich ↦ hclean z hz ⟨M, hm, hx, hy, rich⟩, hbill⟩

end Erdos1083.CoreMasks31
