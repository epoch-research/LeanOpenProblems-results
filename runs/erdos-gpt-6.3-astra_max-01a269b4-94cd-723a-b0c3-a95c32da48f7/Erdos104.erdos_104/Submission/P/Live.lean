import Submission.P.Crop
import Submission.P.Transport

noncomputable section
namespace Erdos104.P
open Erdos104 D A M W T Z H Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

theorem mem_body {w : View a} {e : Edge} : e ∈ body w ↔ e ∈ w.E ∧ w.pt e ∈ box a := mem_cut

theorem mem_core {w : View a} {p : Pair} : p ∈ core w ↔ p ∈ w.P ∧ w.x p ∈ box a := mem_cut

theorem body_flags (w : View a) : marked (body w) = marked w.E ∩ core w := by
  have eq (e : Edge) (he : e ∈ w.E) (p : Pair) (hp : p ∈ dots e) :
      p ∈ core w ↔ w.pt e ∈ box a := by
    have hP : p ∈ w.P := (dotted w.page.marks).1 (Finset.mem_biUnion.mpr ⟨e,he,hp⟩)
    rw [mem_core,and_iff_right hP,View.pt,View.x,View.x,(dotted w.page.marks).2.1 e he p hp]
  ext p
  simp only [marked, Finset.mem_biUnion, Finset.mem_inter, mem_body]
  constructor
  · rintro ⟨e,⟨he,h⟩,hp⟩; exact ⟨⟨e,he,hp⟩,(eq e he p hp).mpr h⟩
  · rintro ⟨⟨e,he,hp⟩,h⟩; exact ⟨e,⟨he,(eq e he p hp).mp h⟩,hp⟩

lemma keep_pay (z : Lens Y C F) : (fun i => flag (keep z i)) = inner z Y.z := by
  funext i p; unfold flag keep inner Pulse.z flag; simp only [Finset.mem_inter]; split_ifs <;> simp_all

lemma Pulse_bound (Y : Pulse a τ) : Bounded Y.s Y.z := ⟨1,one_pos,by
  refine Eventually.of_forall fun i p _ => ?_; unfold Pulse.z flag;split <;> simp⟩

theorem Crop.live (w : Crop z) : Live w.B.s w.B.E (keep z) τ := by
  have hu : w.B.s.U = z.U := congrArg T.Time.U w.time
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨δ,hδ,h⟩ := w.edges
    refine ⟨δ,hδ,?_⟩
    rw [hu]
    simpa only [Book.s, Stream.c, Rows.clock,w.size] using h
  · rw [hu]
    filter_upwards [Y.t.inherit.eventually Y.live.sub] with i hi
    rw [w.sub,body_flags]
    exact ⟨Finset.inter_subset_inter hi.1 (Finset.Subset.refl _),
      Finset.inter_subset_right.trans (w.inside i).1⟩
  · rw [keep_pay]; exact w.slow (Pulse_bound Y) z.bank.onLine
  · convert w.move z.bank.freq using 1
    funext i p
    rw [w.sub,body_flags]
    simp only [inner, keep, Pulse.w,Pulse.z,flag,Finset.mem_inter,View.E,Lens.atI,Book.E]
    split_ifs <;> simp_all

def Crop.pulse (w : Crop z) : Pulse a τ := ⟨w.B,keep z,w.live⟩

lemma Crop.Ueq (w : Crop z) : w.pulse.U = z.U := congrArg T.Time.U w.time
end Erdos104.P
