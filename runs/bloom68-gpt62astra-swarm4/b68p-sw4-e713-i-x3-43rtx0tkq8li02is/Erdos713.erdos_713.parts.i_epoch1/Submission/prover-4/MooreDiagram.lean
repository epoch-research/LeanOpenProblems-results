import Submission.MooreTrim
import Submission.FanDiagram
import Submission.LatinRigidity

/-! At the valley orders, a nearly extremal ordinary graph with few repeated paths
contains the full projected nine-bundle diagram. -/

namespace Erdos713.Moore.Trim
set_option exponentiation.threshold 300
open SimpleGraph Erdos713.Geom
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A dense frame in an `H0`-free graph has alphabet size close to a power of two. -/
theorem frame_power (H : SimpleGraph I) [DecidableRel H.Adj] (F : Frame H) {k q : ℕ}
    (hq : 10^14 ≤ q) (hd : DenseAt H F k q) (hfree : H0.Free H) :
    ∃ e : ℕ, 9*F.K ≤ 10*2^e ∧ 9*2^e ≤ 10*F.K := by
  let _ : Nonempty (Fin F.K) := ⟨0, F.K_pos hd.occupied⟩
  simpa using Latin.power_of_triples F.T F.T_cell F.T_row F.T_col (F.T_rect hfree)
    (by simpa only [Fintype.card_fin] using (Nat.mul_le_mul_right _ hq).trans hd.holes)

/-- Raw Valley theorem. No maximum-degree or local goodness hypothesis on `Q`. -/
theorem valley_diagram (Q : SimpleGraph I) [DecidableRel Q.Adj] {j : ℕ}
    (hv : Valley (Fintype.card I) j) (hk : Kmin ≤ (Fintype.card I).sqrt)
    (he : (1-delta)*Fintype.card I*Real.sqrt (Fintype.card I) ≤ (Fintype.card Q.Dart:ℝ))
    (hr : (repeatMass Q:ℝ) ≤ delta*(Fintype.card I:ℝ)^2) : Nonempty (Fan.Diagram Q) := by
  let k := (Fintype.card I).sqrt
  let P := prepare_fixed Q hk he hr
  have hkk : 10000 ≤ k := (by decide : 10000 ≤ Kmin).trans hk
  have hscale := Scale.of_sqrt (show 2 ≤ (Fintype.card I).sqrt by change 2 ≤ k; omega)
  obtain ⟨f⟩ := P.ready.copy_of_power_rigidity (by decide) hscale hv
    (fun F _ hd hf ↦ frame_power _ F (by rfl) hd hf)
  let T := trimmed Q
  obtain ⟨D⟩ := Fan.diagram_of_good_subcopy T P.core_le f hkk
    (hscale.square.trans (by omega)) P.trim_cap (LocalGood T k rowPrec) P.good
    (fun x hx ↦ (Finset.card_le_card (Fan.unjoined_subset_misses T x)).trans (hx.aux_misses (by decide)))
    (fun x y hx _ hxy ↦ hx.aux_codeg (by decide) y hxy)
  exact ⟨⟨D.lab, fun hp ↦ P.trim_le (D.adj hp)⟩⟩

end Erdos713.Moore.Trim
