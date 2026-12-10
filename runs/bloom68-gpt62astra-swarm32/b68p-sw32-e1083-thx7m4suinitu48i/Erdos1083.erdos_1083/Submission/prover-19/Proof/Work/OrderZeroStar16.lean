import Submission.Proof.Work.CoreStarLeft31
import Submission.Proof.Work.CommonNullStar16

/-! .                                                 

                                                                                
                                                                             
                                                                           
                                                                           
-/

namespace Erdos1083.OrderZeroStar16
open PolarClaims5

/-- .                                                                              -/
theorem red_star_price {d e L : ℕ} {ε : ℝ} (hed : e < d) (hL : 2 ≤ L) (hε : 0 ≤ ε)
    (lower : SplitClaim RealCanon (d-e) 0 0 L ε) :
    ∃ C : ℝ, 0 < C ∧ CommonNullStar16.RedStarPrice d e L ε C :=
  CoreStar31.red_bare_star hed hL hε lower

end Erdos1083.OrderZeroStar16
