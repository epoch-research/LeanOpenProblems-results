import Submission.DenseShell9
import Submission.Topology23
import Submission.ArmCopy16
import Submission.QuadNoHonest14
import Submission.C3Actual18

/-! # The dense open five-color model is impossible. -/
namespace HN
open Set HonestLF

theorem no_dense_model9 (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i)) (hD : Dense (⋃ i,U i))
    (c : ℂ → Fin 5) (hc : ∀ z w : ℂ, ‖z-w‖=1 → c z ≠ c w)
    (hcU : ∀ i z, z ∈ U i → c z = i) (hcl : ∀ z, z ∈ closure (U (c z))) : False := by
  have hAvoid (i : Fin 5) {z w : ℂ} (hz : z ∈ U i) (hw : w ∈ U i) : dist z w ≠ 1 :=
    fun he => denseNoUnit hc hcU i hz hw (by simpa only [Complex.dist_eq] using he)
  have hmiss (x : ℂ) : ∃ i, x ∉ closure (U i) := by
    simpa only [Classical.not_forall] using no_five U hO hD (fun i => @hAvoid i) x
  have hb := @binary_locally_constant _ c (fun x y h => hc x y (by simpa only [Complex.dist_eq] using h))
  have dust := isTotallyDisconnected_tripleLocus U hO c hc hcU hcl (tripleDust_binary c hb)
  apply no_cover_of_geometry U hO hD c hc hcU dust
    (dense_cyclic_finite U hO hD c hc hcU hcl CoverEndpoint.compact_square.isBounded) hmiss
  · intro x hx
    obtain ⟨r,T,hp,ht,hn,hs⟩ := ArmReroute.triangleArms_of_armCycle (fun i => closure (U i)) hx
    exact noC3Actual18 U hO c hc hcU hcl r r.injective T hp ht hn hs
  · intro x hx
    obtain ⟨C⟩ := ArmReroute.honestCopy_of_armCycle (n:=1) U dust hx
    obtain ⟨e,he⟩ := hmiss x
    exact no_honest_quad U hO hD (fun i=>@hAvoid i) C he (denseExclusion hc hcU hcl x)
      (denseTransverse hO hc hcU x) (denseMixedGaps hO hD hc hcU he) densePhase
end HN
