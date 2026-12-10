import Submission.Topology23
import Submission.DenseShell9
import Submission.ArmCopy16
import Submission.QuadNoHonest14
import Submission.C3Actual18

/-! # Obstruction to a proper five-hue coloring with dense open cores -/

namespace HN
open Set

/-- A proper five-coloring of the plane cannot have dense open cores which accumulate
at every point of their assigned hue. -/
theorem no_dense_five (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i))
    (hD : Dense (⋃ i, U i)) (c : ℂ → Fin 5)
    (hc : ∀ x y : ℂ, ‖x-y‖ = 1 → c x ≠ c y)
    (hcU : ∀ i x, x ∈ U i → c x = i) (hcl : ∀ x, x ∈ closure (U (c x))) : False := by
  classical
  have hind (i : Fin 5) {a b : ℂ} (ha : a ∈ U i) (hb : b ∈ U i) : dist a b ≠ 1 := by
    simpa only [Complex.dist_eq] using HonestLF.denseNoUnit hc hcU i ha hb
  have hmiss (x : ℂ) : ∃ i, x ∉ closure (U i) := not_forall.mp (no_five U hO hD (fun i => @hind i) x)
  have hb := @binary_locally_constant _ c (fun x y h => hc x y (by simpa only [Complex.dist_eq] using h))
  have hdust := isTotallyDisconnected_tripleLocus U hO c hc hcU hcl (tripleDust_binary c hb)
  apply no_cover_of_geometry U hO hD c hc hcU hdust
    (HonestLF.dense_cyclic_finite U hO hD c hc hcU hcl CoverEndpoint.compact_square.isBounded) hmiss
  · intro p h
    obtain ⟨r,T,hp,hpre,hnon,hpair⟩ := ArmReroute.triangleArms_of_armCycle _ h
    exact noC3Actual18 U hO c hc hcU hcl r r.injective T hp hpre hnon hpair
  · intro p h
    obtain ⟨e,he⟩ := hmiss p
    obtain ⟨C⟩ := ArmReroute.honestCopy_of_armCycle (n:=1) U hdust h
    exact HonestLF.no_honest_quad U hO hD (fun i => @hind i) C he
      (HonestLF.denseExclusion hc hcU hcl p) (HonestLF.denseTransverse hO hc hcU p)
      (HonestLF.denseMixedGaps hO hD hc hcU he) HonestLF.densePhase

end HN
