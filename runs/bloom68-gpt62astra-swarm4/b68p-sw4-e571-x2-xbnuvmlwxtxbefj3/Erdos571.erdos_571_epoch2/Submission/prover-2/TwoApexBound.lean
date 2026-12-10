import Submission.LightThresholds
import Submission.CleanWords
import Submission.ApexBound

/-! # The two-apex transform reduces to forcing the obstruction for a heavy path family -/

namespace Erdos571.Routing
open SimpleGraph Filter Asymptotics

theorem two_apex_upper_of_heavy {V E : Type*} (L : Apex.Pattern V E) (k : ℕ) (x : ℝ)
    (hconn : L.graph.Connected) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hBigO : (fun n : ℕ ↦ (extremalNumber n L.graph : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)^(1+x)))
    (hheavy : HeavyStep L k) :
    (fun n : ℕ ↦ (extremalNumber n (L.subGraph k) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ)^(1+(1/((k:ℝ)+2-x)))) :=
  two_apex_upper_of_clean L k x hconn hx0 hx1 hBigO
    (cleanData_of_layers L k (hasLightLayers_of_heavy L k hheavy))

end Erdos571.Routing
