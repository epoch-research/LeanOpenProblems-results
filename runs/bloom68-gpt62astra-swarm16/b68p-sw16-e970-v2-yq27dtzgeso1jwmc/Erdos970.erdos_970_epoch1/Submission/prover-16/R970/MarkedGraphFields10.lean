import Submission.R970.GraphFields10
import Submission.R970.DirtyCofactor6Inputs12
import Submission.R970.SlabScale12

/-! # The actual certified f326 tag, including the precise original micro-dyad -/
namespace MarkedBox12.Config.Certified
open Erdos970.GraphFields10 MarkedBox12 Finset Real
variable {B : Config} {S : Finset (List ℕ)} {s H : ℕ} {Cg Q W : ℝ}

theorem graphFields10 (c : B.Certified S (Q^(0.8:ℝ)) W) (dim : Slab12.Dims B s H Cg Q)
    (hL : (1:ℝ) ≤ log H) {T : Tag} (hT : T ∈ B.tags S) :
    Fields s H Q (T.R B.η B.X) T.m (B.terms T) (grid B.η T.axes) := by
  refine ⟨fun P => ?_, fun P hP u hu => ?_⟩
  · rw [Config.terms, MarkedBox12.mem_interval (T.R_pos B.η B.hX)]
    constructor <;> rintro ⟨p,lo,hi⟩ <;> exact ⟨p,by linarith only [lo],by linarith only [hi]⟩
  · have act := c.actual _ (mem_biUnion.mpr ⟨T,hT,B.mem_parents.mpr ⟨P,hP,u,hu,rfl⟩⟩)
    obtain ⟨lo,hi⟩ := dim.dyad_mul act
    have hpos := dim.q_pos
    have htop : B.hi ≤ (log H)^(0.08:ℝ) := dim.upper.le.trans
      (rpow_le_rpow_of_exponent_le hL (by norm_num [LowerFlow12.Flow.Yhi]))
    obtain ⟨len,logs,_⟩ := c.cofactorInputs6 hT hP hu
    refine ⟨dim.size ▸ len.le, fun p hp => (logs p hp).trans htop,
      (div_le_iff₀ (by positivity)).mpr (hi.trans_eq (mul_comm ..)),
      (le_div_iff₀ hpos).mpr ((mul_comm ..).trans_le lo.le),act.squarefree, fun p hp hd => ?_⟩
    exact act.rough p ((Nat.mem_primeFactorsList_iff_dvd act.squarefree.ne_zero hp).mpr hd)

end MarkedBox12.Config.Certified
