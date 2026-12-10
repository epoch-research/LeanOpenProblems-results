import Submission.Tangent.Data
/-! Kernel-verified resolution certificate. -/
namespace HN508.Tangent
set_option maxRecDepth 200000
set_option maxHeartbeats 0
private theorem checked_0 : (List.range 48).all (fun j => checkOne clauses (firstId+(0+j)) (traceStep (0+j))) := by decide +kernel
private theorem checked_1 : (List.range 48).all (fun j => checkOne clauses (firstId+(48+j)) (traceStep (48+j))) := by decide +kernel
private theorem checked_2 : (List.range 48).all (fun j => checkOne clauses (firstId+(96+j)) (traceStep (96+j))) := by decide +kernel
private theorem checked_3 : (List.range 48).all (fun j => checkOne clauses (firstId+(144+j)) (traceStep (144+j))) := by decide +kernel
private theorem checked_4 : (List.range 48).all (fun j => checkOne clauses (firstId+(192+j)) (traceStep (192+j))) := by decide +kernel
private theorem checked_5 : (List.range 48).all (fun j => checkOne clauses (firstId+(240+j)) (traceStep (240+j))) := by decide +kernel
private theorem checked_6 : (List.range 48).all (fun j => checkOne clauses (firstId+(288+j)) (traceStep (288+j))) := by decide +kernel
private theorem checked_7 : (List.range 48).all (fun j => checkOne clauses (firstId+(336+j)) (traceStep (336+j))) := by decide +kernel
private theorem checked_8 : (List.range 48).all (fun j => checkOne clauses (firstId+(384+j)) (traceStep (384+j))) := by decide +kernel
private theorem checked_9 : (List.range 48).all (fun j => checkOne clauses (firstId+(432+j)) (traceStep (432+j))) := by decide +kernel
private theorem checked_10 : (List.range 48).all (fun j => checkOne clauses (firstId+(480+j)) (traceStep (480+j))) := by decide +kernel
private theorem checked_11 : (List.range 48).all (fun j => checkOne clauses (firstId+(528+j)) (traceStep (528+j))) := by decide +kernel
private theorem checked_12 : (List.range 48).all (fun j => checkOne clauses (firstId+(576+j)) (traceStep (576+j))) := by decide +kernel
private theorem checked_13 : (List.range 48).all (fun j => checkOne clauses (firstId+(624+j)) (traceStep (624+j))) := by decide +kernel
private theorem checked_14 : (List.range 48).all (fun j => checkOne clauses (firstId+(672+j)) (traceStep (672+j))) := by decide +kernel
private theorem checked_15 : (List.range 48).all (fun j => checkOne clauses (firstId+(720+j)) (traceStep (720+j))) := by decide +kernel
private theorem checked_16 : (List.range 48).all (fun j => checkOne clauses (firstId+(768+j)) (traceStep (768+j))) := by decide +kernel
private theorem checked_17 : (List.range 48).all (fun j => checkOne clauses (firstId+(816+j)) (traceStep (816+j))) := by decide +kernel
private theorem checked_18 : (List.range 48).all (fun j => checkOne clauses (firstId+(864+j)) (traceStep (864+j))) := by decide +kernel
private theorem checked_19 : (List.range 48).all (fun j => checkOne clauses (firstId+(912+j)) (traceStep (912+j))) := by decide +kernel
private theorem checked_20 : (List.range 48).all (fun j => checkOne clauses (firstId+(960+j)) (traceStep (960+j))) := by decide +kernel
private theorem checked_21 : (List.range 48).all (fun j => checkOne clauses (firstId+(1008+j)) (traceStep (1008+j))) := by decide +kernel
private theorem checked_22 : (List.range 48).all (fun j => checkOne clauses (firstId+(1056+j)) (traceStep (1056+j))) := by decide +kernel
private theorem checked_23 : (List.range 32).all (fun j => checkOne clauses (firstId+(1104+j)) (traceStep (1104+j))) := by decide +kernel
theorem noBase (v : ℕ → Prop) (h : ∀ j < firstId, Sat v (clauses j)) : False := by
 apply certificate (proof := traceStep) (count := stepCount) h _ (by decide +kernel) (by decide +kernel)
 intro j hj
 unfold stepCount at hj
 by_cases hb0 : j < 48
 · have hv := List.all_eq_true.mp checked_0 (j-0) (List.mem_range.mpr (by omega))
   rwa [show 0+(j-0)=j by omega] at hv
 by_cases hb48 : j < 96
 · have hv := List.all_eq_true.mp checked_1 (j-48) (List.mem_range.mpr (by omega))
   rwa [show 48+(j-48)=j by omega] at hv
 by_cases hb96 : j < 144
 · have hv := List.all_eq_true.mp checked_2 (j-96) (List.mem_range.mpr (by omega))
   rwa [show 96+(j-96)=j by omega] at hv
 by_cases hb144 : j < 192
 · have hv := List.all_eq_true.mp checked_3 (j-144) (List.mem_range.mpr (by omega))
   rwa [show 144+(j-144)=j by omega] at hv
 by_cases hb192 : j < 240
 · have hv := List.all_eq_true.mp checked_4 (j-192) (List.mem_range.mpr (by omega))
   rwa [show 192+(j-192)=j by omega] at hv
 by_cases hb240 : j < 288
 · have hv := List.all_eq_true.mp checked_5 (j-240) (List.mem_range.mpr (by omega))
   rwa [show 240+(j-240)=j by omega] at hv
 by_cases hb288 : j < 336
 · have hv := List.all_eq_true.mp checked_6 (j-288) (List.mem_range.mpr (by omega))
   rwa [show 288+(j-288)=j by omega] at hv
 by_cases hb336 : j < 384
 · have hv := List.all_eq_true.mp checked_7 (j-336) (List.mem_range.mpr (by omega))
   rwa [show 336+(j-336)=j by omega] at hv
 by_cases hb384 : j < 432
 · have hv := List.all_eq_true.mp checked_8 (j-384) (List.mem_range.mpr (by omega))
   rwa [show 384+(j-384)=j by omega] at hv
 by_cases hb432 : j < 480
 · have hv := List.all_eq_true.mp checked_9 (j-432) (List.mem_range.mpr (by omega))
   rwa [show 432+(j-432)=j by omega] at hv
 by_cases hb480 : j < 528
 · have hv := List.all_eq_true.mp checked_10 (j-480) (List.mem_range.mpr (by omega))
   rwa [show 480+(j-480)=j by omega] at hv
 by_cases hb528 : j < 576
 · have hv := List.all_eq_true.mp checked_11 (j-528) (List.mem_range.mpr (by omega))
   rwa [show 528+(j-528)=j by omega] at hv
 by_cases hb576 : j < 624
 · have hv := List.all_eq_true.mp checked_12 (j-576) (List.mem_range.mpr (by omega))
   rwa [show 576+(j-576)=j by omega] at hv
 by_cases hb624 : j < 672
 · have hv := List.all_eq_true.mp checked_13 (j-624) (List.mem_range.mpr (by omega))
   rwa [show 624+(j-624)=j by omega] at hv
 by_cases hb672 : j < 720
 · have hv := List.all_eq_true.mp checked_14 (j-672) (List.mem_range.mpr (by omega))
   rwa [show 672+(j-672)=j by omega] at hv
 by_cases hb720 : j < 768
 · have hv := List.all_eq_true.mp checked_15 (j-720) (List.mem_range.mpr (by omega))
   rwa [show 720+(j-720)=j by omega] at hv
 by_cases hb768 : j < 816
 · have hv := List.all_eq_true.mp checked_16 (j-768) (List.mem_range.mpr (by omega))
   rwa [show 768+(j-768)=j by omega] at hv
 by_cases hb816 : j < 864
 · have hv := List.all_eq_true.mp checked_17 (j-816) (List.mem_range.mpr (by omega))
   rwa [show 816+(j-816)=j by omega] at hv
 by_cases hb864 : j < 912
 · have hv := List.all_eq_true.mp checked_18 (j-864) (List.mem_range.mpr (by omega))
   rwa [show 864+(j-864)=j by omega] at hv
 by_cases hb912 : j < 960
 · have hv := List.all_eq_true.mp checked_19 (j-912) (List.mem_range.mpr (by omega))
   rwa [show 912+(j-912)=j by omega] at hv
 by_cases hb960 : j < 1008
 · have hv := List.all_eq_true.mp checked_20 (j-960) (List.mem_range.mpr (by omega))
   rwa [show 960+(j-960)=j by omega] at hv
 by_cases hb1008 : j < 1056
 · have hv := List.all_eq_true.mp checked_21 (j-1008) (List.mem_range.mpr (by omega))
   rwa [show 1008+(j-1008)=j by omega] at hv
 by_cases hb1056 : j < 1104
 · have hv := List.all_eq_true.mp checked_22 (j-1056) (List.mem_range.mpr (by omega))
   rwa [show 1056+(j-1056)=j by omega] at hv
 by_cases hb1104 : j < 1136
 · have hv := List.all_eq_true.mp checked_23 (j-1104) (List.mem_range.mpr (by omega))
   rwa [show 1104+(j-1104)=j by omega] at hv
 omega
end HN508.Tangent
