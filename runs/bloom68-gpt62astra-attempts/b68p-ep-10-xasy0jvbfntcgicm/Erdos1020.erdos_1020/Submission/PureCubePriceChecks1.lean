import Submission.PureCubePriceData

/-! Batched checks of upper-envelope prices. -/
namespace Erdos1020.Blocks.Cube.Pure
open Mixed
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem quotes14 : allN (fun j => quoteOK (672+j)) 48 := by decide +kernel
private theorem quotes15 : allN (fun j => quoteOK (720+j)) 48 := by decide +kernel
private theorem quotes16 : allN (fun j => quoteOK (768+j)) 48 := by decide +kernel
private theorem quotes17 : allN (fun j => quoteOK (816+j)) 48 := by decide +kernel
private theorem quotes18 : allN (fun j => quoteOK (864+j)) 48 := by decide +kernel
private theorem quotes19 : allN (fun j => quoteOK (912+j)) 48 := by decide +kernel
private theorem quotes20 : allN (fun j => quoteOK (960+j)) 48 := by decide +kernel
private theorem quotes21 : allN (fun j => quoteOK (1008+j)) 48 := by decide +kernel
private theorem quotes22 : allN (fun j => quoteOK (1056+j)) 48 := by decide +kernel
private theorem quotes23 : allN (fun j => quoteOK (1104+j)) 48 := by decide +kernel
private theorem quotes24 : allN (fun j => quoteOK (1152+j)) 48 := by decide +kernel
private theorem quotes25 : allN (fun j => quoteOK (1200+j)) 48 := by decide +kernel
private theorem quotes26 : allN (fun j => quoteOK (1248+j)) 48 := by decide +kernel
private theorem quotes27 : allN (fun j => quoteOK (1296+j)) 48 := by decide +kernel
private theorem group (k : Fin 14) : allN (fun j => quoteOK (672+48*k.val+j)) (min 48 (2573-(672+48*k.val))) := by
  fin_cases k
  · exact quotes14
  · exact quotes15
  · exact quotes16
  · exact quotes17
  · exact quotes18
  · exact quotes19
  · exact quotes20
  · exact quotes21
  · exact quotes22
  · exact quotes23
  · exact quotes24
  · exact quotes25
  · exact quotes26
  · exact quotes27
theorem quotePart1 {j : ℕ} (lo : 672 ≤ j) (hi : j < 1344) : quoteOK j := by
  let k := (j-672)/48
  have hk : k < 14 := by dsimp [k]; omega
  have hh := of_allN (group ⟨k,hk⟩) (i := (j-672)%48) (by dsimp [k]; omega)
  change quoteOK (672+48*k+(j-672)%48) at hh
  rwa [show 672+48*k+(j-672)%48 = j by dsimp [k]; omega] at hh
end Erdos1020.Blocks.Cube.Pure
