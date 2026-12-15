import Submission.Canvas
import Submission.Sharp
namespace EP713
open Finset
open scoped Classical
variable {V : Type}
theorem ray_seed (W : World V) : ∃ L M, L ≠ M ∧ W.d {L,M} = 4 ∧
    ∃ x c y, Draw W.G (relD W.d {L,M}) L M x c y := by
  obtain ⟨L,t,x,⟨_,hL,ht,halt⟩,hr⟩ := W.repeated
  have hLt := W.sharp hL ht hr
  have dt : W.d {t} = 2 := by
    dcalc [hLt,W.poly.sub {L} {t},W.vertex L,W.vertex t]
  have dtx : W.d {t,x} = 3 := by
    dcalc [hr,W.poly.sm {L} {t} {x},W.neighbor hL.symm,W.neighbor ht,dt]

  -- Copy the left incidence over t to obtain the right carrier and endpoint.
  obtain ⟨f,hf⟩ := W.replicate {t} {L,x}
  have hLMt : W.d {L,f L,t} = 6 := by
    dcalc [hf.middle W.poly (C := {L,t}) {L} (by dsub) (by dsub),hLt,dt]
  have hLM : W.d {L,f L} = 4 := by
    dcalc [hLMt,W.poly.sub {L,f L} {t},dt,W.poly.sub {L} {f L},W.vertex L,W.vertex (f L)]
  have hne : L ≠ f L := by
    intro e
    rw [← e] at hLM
    dcalc [hLM,W.vertex L]

  -- A fresh neighbor of t adds one more rank even over both carriers.
  obtain ⟨g,hg⟩ := W.replicate {t} {L,f L}
  refine ⟨L,f L,hne,hLM,x,g x,f x,t,hL,hf.adj hL,ht,?_,?_,halt,?_,?_⟩
  · exact hf.fix t (mem_singleton_self _) ▸ hf.adj ht
  · exact hg.fix t (mem_singleton_self _) ▸ hg.adj ht
  · dcalc [hLMt,hLM]
  · dcalc [hg.fresh1 x,hLMt,hLM,dtx,dt]
end EP713
