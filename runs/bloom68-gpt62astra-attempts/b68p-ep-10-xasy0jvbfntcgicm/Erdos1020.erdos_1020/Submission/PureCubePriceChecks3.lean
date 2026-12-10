import Submission.PureCubePriceData

/-! Batched checks of upper-envelope prices. -/
namespace Erdos1020.Blocks.Cube.Pure
open Mixed
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem quotes42 : allN (fun j => quoteOK (2016+j)) 48 := by decide +kernel
private theorem quotes43 : allN (fun j => quoteOK (2064+j)) 48 := by decide +kernel
private theorem quotes44 : allN (fun j => quoteOK (2112+j)) 48 := by decide +kernel
private theorem quotes45 : allN (fun j => quoteOK (2160+j)) 48 := by decide +kernel
private theorem quotes46 : allN (fun j => quoteOK (2208+j)) 48 := by decide +kernel
private theorem quotes47 : allN (fun j => quoteOK (2256+j)) 48 := by decide +kernel
private theorem quotes48 : allN (fun j => quoteOK (2304+j)) 48 := by decide +kernel
private theorem quotes49 : allN (fun j => quoteOK (2352+j)) 48 := by decide +kernel
private theorem quotes50 : allN (fun j => quoteOK (2400+j)) 48 := by decide +kernel
private theorem quotes51 : allN (fun j => quoteOK (2448+j)) 48 := by decide +kernel
private theorem quotes52 : allN (fun j => quoteOK (2496+j)) 48 := by decide +kernel
private theorem quotes53 : allN (fun j => quoteOK (2544+j)) 29 := by decide +kernel
private theorem group (k : Fin 12) : allN (fun j => quoteOK (2016+48*k.val+j)) (min 48 (2573-(2016+48*k.val))) := by
  fin_cases k
  · exact quotes42
  · exact quotes43
  · exact quotes44
  · exact quotes45
  · exact quotes46
  · exact quotes47
  · exact quotes48
  · exact quotes49
  · exact quotes50
  · exact quotes51
  · exact quotes52
  · exact quotes53
theorem quotePart3 {j : ℕ} (lo : 2016 ≤ j) (hi : j < 2573) : quoteOK j := by
  let k := (j-2016)/48
  have hk : k < 12 := by dsimp [k]; omega
  have hh := of_allN (group ⟨k,hk⟩) (i := (j-2016)%48) (by dsimp [k]; omega)
  change quoteOK (2016+48*k+(j-2016)%48) at hh
  rwa [show 2016+48*k+(j-2016)%48 = j by dsimp [k]; omega] at hh
end Erdos1020.Blocks.Cube.Pure
