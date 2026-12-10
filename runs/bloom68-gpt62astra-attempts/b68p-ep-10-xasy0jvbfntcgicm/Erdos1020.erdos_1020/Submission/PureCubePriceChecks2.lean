import Submission.PureCubePriceData

/-! Batched checks of upper-envelope prices. -/
namespace Erdos1020.Blocks.Cube.Pure
open Mixed
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem quotes28 : allN (fun j => quoteOK (1344+j)) 48 := by decide +kernel
private theorem quotes29 : allN (fun j => quoteOK (1392+j)) 48 := by decide +kernel
private theorem quotes30 : allN (fun j => quoteOK (1440+j)) 48 := by decide +kernel
private theorem quotes31 : allN (fun j => quoteOK (1488+j)) 48 := by decide +kernel
private theorem quotes32 : allN (fun j => quoteOK (1536+j)) 48 := by decide +kernel
private theorem quotes33 : allN (fun j => quoteOK (1584+j)) 48 := by decide +kernel
private theorem quotes34 : allN (fun j => quoteOK (1632+j)) 48 := by decide +kernel
private theorem quotes35 : allN (fun j => quoteOK (1680+j)) 48 := by decide +kernel
private theorem quotes36 : allN (fun j => quoteOK (1728+j)) 48 := by decide +kernel
private theorem quotes37 : allN (fun j => quoteOK (1776+j)) 48 := by decide +kernel
private theorem quotes38 : allN (fun j => quoteOK (1824+j)) 48 := by decide +kernel
private theorem quotes39 : allN (fun j => quoteOK (1872+j)) 48 := by decide +kernel
private theorem quotes40 : allN (fun j => quoteOK (1920+j)) 48 := by decide +kernel
private theorem quotes41 : allN (fun j => quoteOK (1968+j)) 48 := by decide +kernel
private theorem group (k : Fin 14) : allN (fun j => quoteOK (1344+48*k.val+j)) (min 48 (2573-(1344+48*k.val))) := by
  fin_cases k
  · exact quotes28
  · exact quotes29
  · exact quotes30
  · exact quotes31
  · exact quotes32
  · exact quotes33
  · exact quotes34
  · exact quotes35
  · exact quotes36
  · exact quotes37
  · exact quotes38
  · exact quotes39
  · exact quotes40
  · exact quotes41
theorem quotePart2 {j : ℕ} (lo : 1344 ≤ j) (hi : j < 2016) : quoteOK j := by
  let k := (j-1344)/48
  have hk : k < 14 := by dsimp [k]; omega
  have hh := of_allN (group ⟨k,hk⟩) (i := (j-1344)%48) (by dsimp [k]; omega)
  change quoteOK (1344+48*k+(j-1344)%48) at hh
  rwa [show 1344+48*k+(j-1344)%48 = j by dsimp [k]; omega] at hh
end Erdos1020.Blocks.Cube.Pure
