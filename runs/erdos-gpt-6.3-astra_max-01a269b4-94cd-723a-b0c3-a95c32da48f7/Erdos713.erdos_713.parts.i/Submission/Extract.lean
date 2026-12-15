import Submission.RayData
import Submission.Seed
import Submission.RayTile

namespace EP713
open Finset
open scoped Classical
variable {V : Type}

/-- Contract two generic carriers and remember only the incidences and
rank laws of their projected arrows. -/
theorem World.canvas (W : World V) : Nonempty (Canvas V) := by
  obtain ⟨L,M,hne,hS,hstart⟩ := ray_seed W
  let d := relD W.d {L,M}
  have R := W.room.relRoom {L,M}
  have hz : d {L,M} = 0 := by simp [d,relD]
  refine ⟨W.G,d,R.toIsDim,Draw W.G d L M,hstart,?_,draw_pair hS,?_,?_,
    draw_blocked R hz hne (ray_data hS)⟩
  · rintro x c y ⟨t,h⟩
    exact (ray_data hS h).toArrowData
  · rintro x c y ⟨t,h⟩
    obtain ⟨z,hne,hL,ht⟩ := h.alt
    exact ⟨z,hne,t,hL,h.onM,ht,h.ty,h.tc,⟨x,hne.symm,h.onL,h.tx⟩,h.dt,h.dtc⟩
  intro A B
  obtain ⟨f,hf,hL,hM⟩ := R.copyLM A B hz
  refine ⟨f,hf,?_⟩
  rintro x c y ⟨t,h⟩
  obtain ⟨z,hne,hl,ht⟩ := h.alt
  refine ⟨f t,hL ▸ hf.adj h.onL,hM ▸ hf.adj h.onM,hf.adj h.tx,hf.adj h.ty,hf.adj h.tc,
    ⟨f z,hf.inj.ne hne,hL ▸ hf.adj hl,hf.adj ht⟩,?_,?_⟩
  · simpa only [image_singleton] using (hf.dim {t}).trans h.dt
  · simpa only [image_insert,image_singleton] using (hf.dim {t,c}).trans h.dtc
end EP713
