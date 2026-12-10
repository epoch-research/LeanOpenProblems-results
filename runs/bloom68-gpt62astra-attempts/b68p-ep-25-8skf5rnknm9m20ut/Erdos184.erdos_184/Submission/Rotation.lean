import Submission.Interfaces
import Submission.PRPivot
import Submission.PRSegment

/-! Pósa's rotations give a cycle containing a nonempty set with small
closed neighborhood. -/
namespace EG184

open PR in
theorem rotationGoal : RotationGoal := by
  intro V E hE hV hdeg
  obtain ⟨n, p, hp, hl⟩ := exists_longest (E := E) hV
  obtain ⟨j, q, hj, hq, hc, hs⟩ := suffix_witness hp hl (hdeg (p n) (hp.inside n le_rfl))
  have hsum : j+(n-j) = n := by omega
  have hbase : Reach E n p p := .base
  let S := ends V E n p
  refine ⟨segment q j (n-j), S, cover n p S, hq.segment_nodup _ _ hsum.le, ?_,
    hq.segment_ce _ _ hsum.le (by simpa only [hsum] using hc), ⟨p n, hbase.end_mem hp⟩, ?_,
    sub_cover, cover_sub hp (fun _ hv => (mem_ends.mp hv).1), cover_card hp, ?_⟩
  · rw [length_segment]; omega
  · intro v hv
    obtain ⟨i, hji, hin, he⟩ := hs v hv
    exact List.mem_toFinset.mpr (mem_segment.mpr ⟨i, hji, by simpa only [hsum] using hin, he⟩)
  · exact fun _ hv => nbr_covered hE hp hl hv

end EG184
