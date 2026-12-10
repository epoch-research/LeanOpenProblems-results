import Submission.PureCubePriceData

/-! Batched checks of upper-envelope prices. -/
namespace Erdos1020.Blocks.Cube.Pure
open Mixed
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem quotes0 : allN (fun j => quoteOK (0+j)) 48 := by decide +kernel
private theorem quotes1 : allN (fun j => quoteOK (48+j)) 48 := by decide +kernel
private theorem quotes2 : allN (fun j => quoteOK (96+j)) 48 := by decide +kernel
private theorem quotes3 : allN (fun j => quoteOK (144+j)) 48 := by decide +kernel
private theorem quotes4 : allN (fun j => quoteOK (192+j)) 48 := by decide +kernel
private theorem quotes5 : allN (fun j => quoteOK (240+j)) 48 := by decide +kernel
private theorem quotes6 : allN (fun j => quoteOK (288+j)) 48 := by decide +kernel
private theorem quotes7 : allN (fun j => quoteOK (336+j)) 48 := by decide +kernel
private theorem quotes8 : allN (fun j => quoteOK (384+j)) 48 := by decide +kernel
private theorem quotes9 : allN (fun j => quoteOK (432+j)) 48 := by decide +kernel
private theorem quotes10 : allN (fun j => quoteOK (480+j)) 48 := by decide +kernel
private theorem quotes11 : allN (fun j => quoteOK (528+j)) 48 := by decide +kernel
private theorem quotes12 : allN (fun j => quoteOK (576+j)) 48 := by decide +kernel
private theorem quotes13 : allN (fun j => quoteOK (624+j)) 48 := by decide +kernel
private theorem group (k : Fin 14) : allN (fun j => quoteOK (0+48*k.val+j)) (min 48 (2573-(0+48*k.val))) := by
  fin_cases k
  · exact quotes0
  · exact quotes1
  · exact quotes2
  · exact quotes3
  · exact quotes4
  · exact quotes5
  · exact quotes6
  · exact quotes7
  · exact quotes8
  · exact quotes9
  · exact quotes10
  · exact quotes11
  · exact quotes12
  · exact quotes13
theorem quotePart0 {j : ℕ} (lo : 0 ≤ j) (hi : j < 672) : quoteOK j := by
  let k := (j-0)/48
  have hk : k < 14 := by dsimp [k]; omega
  have hh := of_allN (group ⟨k,hk⟩) (i := (j-0)%48) (by dsimp [k]; omega)
  change quoteOK (0+48*k+(j-0)%48) at hh
  rwa [show 0+48*k+(j-0)%48 = j by dsimp [k]; omega] at hh
end Erdos1020.Blocks.Cube.Pure
