import Submission.CKMainKernel
import Submission.CKCleanReady
import Submission.CKLight
/-! # Forcing from the heavy and light alternatives -/
open SimpleGraph Filter Asymptotics Fintype
namespace Erdos571.CK


/-- A large enough degree at exponent `1/(l+1+δ)` forces a model of the
one-step anchored length-`l+1` subdivision of any connected bipartite
obstruction of old exponent `2−δ`. -/
theorem force_model_of_old_upper {U : Type} [Fintype U] (H : SimpleGraph U) (c : U → Bool)
    (hc : IsColor H c) (hconn : H.Connected) (l : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hold : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)^(2-δ))) :
    RegularForces (fun G ↦ Nonempty (AnchorModel H c l G)) (1/((l:ℝ)+1+δ)) := by
  apply regularForces_of_cases _ (by positivity) _ (fun G d L ↦ Ready G l d L)
  · intro K hK
    obtain ⟨L, d₀, hall⟩ := clean_ready H c l K hK
    exact ⟨L, d₀, fun G _ d _ hd₀ hd hb hneg ↦ hall G d hd₀ hd hb hneg⟩
  · intro K L hK
    obtain ⟨C, hall⟩ := light_force H c hc hconn l δ hδ hδ' hold K L hK
    exact ⟨C,fun G _ d _ hd _ hscale hR ↦ hall G d hd hR hscale⟩

end Erdos571.CK
