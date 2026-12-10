import Submission.R970.PacketHead6
import Submission.R970.PaidHead10
import Submission.R970.MarkedGraphFields10
import Submission.R970.DirtyDictionary6Scale
import Submission.R970.DirtyDictionary6Slab
import Submission.R970.CleanSlab15

/-! Assemble the marked-column estimate on the original signed dyadic family. -/
namespace Erdos970.ColumnJoin6
open Filter Real MarkedBox12 Joint12

/-- The three rates and the support exponent J are absolute. The Fourier cutoff,
number of axes and mesh exponent may depend on the large fixed A. Only after
those choices is H taken sufficiently large, simultaneously for all actual
dyads and for every signed translate. -/
theorem payoff_of_supply (pay : PaidHead10.Supply) (packet : Schedule) : ColumnPayoff := by
  obtain ⟨rates, J, many⟩ := pay
  apply columnPayoff_of_forall
  refine ⟨rates, Filter.Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ)] with A hA
  obtain ⟨K, _, payK⟩ := many A hA
  obtain ⟨s, hs, Cg, hCg, ready⟩ := packet J K A hA
  refine ⟨s, hs, Cg, hCg, ?_⟩
  have hlog := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1000:ℝ)
  filter_upwards [payK s, ready, DirtyDictionary6.eventually_slab Cg (3*(K:ℝ)+1) A familyCoeff (1/4)
    (by linarith) familyCoeff_pos (by norm_num), CleanSlab15.eventually_quarter s, hlog]
    with H payAt packetAt dictAt cleanAt hL
  intro j Q lo hi B dim S c a
  change 1000 ≤ log (H:ℝ) at hL
  have hL₁ : 1 ≤ log (H:ℝ) := by linarith only [hL]
  have hQ : 2 ≤ Q := (show 2 ≤ log (H:ℝ) by linarith only [hL]).trans
    ((self_le_rpow_of_one_le hL₁ (by linarith only [hA] : 1 ≤ A)).trans lo)
  obtain ⟨D, _, _, paid, covers⟩ := dictAt (fun _ => -a)
  obtain ⟨Ts,sub,loss,atTag⟩ := cleanAt dim lo hi c paid a
  refine ⟨Ts,sub,loss,?_⟩
  intro T hT
  have ht := sub hT
  obtain ⟨_,term,_,econ,sel⟩ := atTag T hT
  have hrho := DirtyDictionary6.density_lower hL (K:ℝ)
  simp only [rpow_natCast] at hrho
  have inc := covers dim (c.shape T ht) hrho
  have pkt := packetAt dim c ht hL₁ hQ hi term (-a) _ D econ sel inc
  have rad := c.radius T ht
  rw [dim.level] at rad
  refine payAt Q lo hi (T.R B.η B.X) ?_ ?_ T.m (B.terms T) (grid B.η T.axes)
    (c.graphFields10 dim hL₁ ht) (-a) pkt
  · simpa only [show (37/100:ℝ) = 0.37 by norm_num] using rad.1
  · simpa only [show (43/100:ℝ) = 0.43 by norm_num] using rad.2

end Erdos970.ColumnJoin6
