import Submission.Wedge
import Submission.Marked
import Submission.Unmarked
import Submission.Long

/-! In the dimension model a full rank wedge has independent outer vertices. -/
namespace EP713
open Finset
open scoped Classical
variable {V : Type}

theorem World.sharp (W : World V) : Sharp W := by
  apply wedge_reduction W
  intro G d L M x y t c P w R hz hne B H
  obtain ⟨k,hk⟩ := exists_nat_gt (4/w)
  obtain ⟨r,Hr,_⟩ := grow_track R hz B.wide H k
  apply no_long Hr R hz hne B ((div_lt_iff₀ B.pos).mp hk)
  intro i n hi
  apply (Hr.sub R.toIsDim hi).saturates R (turned_zero hz i) (turned_ne hne i) (B.turn i)
  have hm := no_marks R hz hne B H
  rcases P.turn_alt i with e|e <;> rw [e]
  · exact hm
  · exact ⟨hm.2,hm.1⟩

end EP713
