import Submission.HeavyPatchBase713
import Submission.HTStrict713

/-! Optional adapter to the §3 counting lane. No rewrites are needed: the
exceptional wedge weights and common neighbor sets agree definitionally. -/
namespace HeavyTag713
open scoped Classical
variable {V : Type*} [Fintype V]

theorem strict_commonN_eq (G : SimpleGraph V) (x z : V) : HT713.commonN G x z = joinSet G x z := rfl

theorem strict_badW_eq (G Γ : SimpleGraph V) : HT713.badW G Γ = failedWeight G Γ := rfl

end HeavyTag713
