import Submission.C4SingleGeom14
import Submission.ShellTrans4

namespace HN
open Set Erdos508.ShellTrans C4Cert

/-- No unit circle can meet on a dense set the following alternative: either the angular
point supports hue `e`, or it supports both hues `a` and `b`. -/
theorem no_single_diagonal_shell (U : Fin 5 → Set ℂ)
    (ho : ∀ i, IsOpen (U i)) (hd : Dense (⋃ i, U i))
    (hind : ∀ i, ∀ {x y : ℂ}, x∈U i → y∈U i → dist x y≠1)
    (p : ℂ) {a b e : Fin 5} (hab:a≠b) (hae:a≠e) (hbe:b≠e)
    (h : Dense {u : Circle | p+(u:ℂ)∈closure (U e) ∨
      (p+(u:ℂ)∈closure (U a) ∧ p+(u:ℂ)∈closure (U b))}) : False := by
  classical
  let z : Fin 34 → ℂ := fun v=>(V v).z
  obtain ⟨r,hr,hsep⟩ := exists_good_rotation U ho hind p z
  let M (i : Fin 34) := mask U (p+r*z i)
  have cl : IsClosed {u : Circle | p+(u:ℂ)∈closure (U e) ∨
        (p+(u:ℂ)∈closure (U a) ∧ p+(u:ℂ)∈closure (U b))} :=
    (isClosed_closure.union (isClosed_closure.inter isClosed_closure)).preimage
      (continuous_const.add continuous_subtype_val)
  apply no_single_masks M (fun _=>mask_nonempty U hd _) hab hae hbe _ hsep
  intro i hi
  let w : Circle := ⟨r*z i, mem_sphere_zero_iff_norm.mpr (by rw [norm_mul,hr,show ‖z i‖=1 from hi,mul_one])⟩
  have hw := cl.closure_eq ▸ h w
  change p+r*z i∈closure (U e) ∨ (p+r*z i∈closure (U a) ∧ p+r*z i∈closure (U b)) at hw
  simpa only [M,mem_mask] using hw

end HN
