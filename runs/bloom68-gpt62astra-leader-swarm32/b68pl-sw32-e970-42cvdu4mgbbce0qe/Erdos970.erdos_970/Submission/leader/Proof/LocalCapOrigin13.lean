import Submission.Proof.LocalCap20
import Submission.Proof.CapCatch13

/-! Apply the actual normalized square cap to the translated `Feed`.
The analytic signed input is not proved or postulated here. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Origin13
open Finset Filter Real Host20

/-- Bring f524's cap at β = 2c back to f459's `H / price H c` convention. -/
theorem structured_of_local_cap {cross : Cross}
    (paired : PairedExit (fun a H P r => ((Ico a (a+H)).filter fun x => ∀ p ∈ P, ¬Int.ModEq p x (r p)).card) cross)
    (signed : SignedInput cross) : StructuredCap := by
  intro δ κ hδ hκ
  obtain ⟨t,ht,hcap⟩ := local_cap paired signed δ κ hδ hκ
  refine ⟨t,ht,?_⟩
  intro c hc
  filter_upwards [hcap (2*c) (by positivity)] with H hrow
  intro w N Q U C r h D E Z hw hQU hN F _ hnum
  have hp : Population δ κ t H r :=
    ⟨w,N,Q,U,C,h,D,E,Z,hw,by simpa only [Nat.cast_max] using hQU,hN,hnum,F⟩
  have hle := hrow r hp
  rw [← bound_rewrite (2*c) H] at hle
  simpa only [onHost, safe, nat_floor_real_sqrt_eq_nat_sqrt, show 2*c/2=c by ring] using hle

end Erdos970.Origin13
