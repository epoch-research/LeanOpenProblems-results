import Submission.E571.Interfaces
import Submission.E571.LightWindow
import Submission.E571.LightCopy
import Submission.E571.LightScale

/-! # Light-window transfer for Erdős 571

The heavy implication is consumed at successively chosen thresholds. In the
absence of a layout this supplies clean paths; a pinned, thinned window routes
all edges of an ordinary dense bipartite graph. Its uncolored extremal bound
suffices because the input pattern is connected. -/
namespace E571
open SimpleGraph

/-- The two-apex length-`k` substitution is forced at regular degree scale
`n^(1/(k+1-s))`. All constants are fixed before the host is supplied. -/
theorem regularForces_of_heavyStep {P : Pattern} {k : ℕ} {s : ℝ}
    (hk : 1 ≤ k) (hs : 0 ≤ s) (hs' : s < 1) (hc : P.graph.Connected)
    (hu : P.Upper s) (hh : HeavyStep P k) : RegularForces P k (1/((k : ℝ)+1-s)) := by
  classical
  obtain ⟨A,hA,hupper⟩ := hu
  intro K hK
  obtain ⟨f,d,hf,_,supply⟩ := Light.clean_supply hh hK
  let L := Light.windowLoss k K (f k)
  obtain ⟨C,hC,scale⟩ := Light.density_scale hk hs' hA L d
  refine ⟨C,hC,?_⟩
  intro V _ _ G _ D hd hscale
  let n := Fintype.card V
  obtain ⟨hdD,hD,hstrict⟩ := scale n D Fintype.card_pos hscale
  by_contra hn
  obtain ⟨W,hv,⟨route⟩,hcount⟩ := Light.extract_window hk hf hD (fun x => (hd x).1)
    (supply V G D hdD hd hn)
  have hfree : P.graph.Free W.graph := fun h => hn (Light.layout_of_copy hc h route)
  have he : (Fintype.card W.E : ℝ) ≤ A*(2*(D : ℝ))^(1+s) := calc
    (Fintype.card W.E : ℝ) ≤ W.graph.edgeFinset.card := by exact_mod_cast Light.named_edges_le W
    _ ≤ (extremalNumber (Fintype.card W.V) P.graph : ℝ) := by exact_mod_cast card_edgeFinset_le_extremalNumber hfree
    _ ≤ _ := hupper _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hv) (by linarith)) hA.le
  have lower : (D : ℝ)^(k+2) ≤ (L : ℝ)*n*(Fintype.card W.E : ℝ) := by exact_mod_cast hcount
  exact hstrict.not_ge (lower.trans (mul_le_mul_of_nonneg_left he (by positivity)))

end E571
