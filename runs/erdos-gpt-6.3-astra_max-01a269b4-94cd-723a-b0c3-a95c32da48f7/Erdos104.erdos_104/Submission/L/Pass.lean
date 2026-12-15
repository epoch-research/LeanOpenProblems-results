import Submission.L.Base

noncomputable section
namespace Erdos104.L
open Erdos104 D A M W T Z H P Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

private lemma slot_core {v : View a} {e : Edge} (he : e ∈ body v) (j : R) :
    slot e j ∈ core v := by
  have hs : slot e j ∈ marked (body v) := Finset.mem_biUnion.mpr ⟨e, he, in_dots e j⟩
  rw [body_flags] at hs
  exact (Finset.mem_inter.mp hs).2

theorem low_pass {f : Fee} (hf : Fine Y C f) (w : Crop z) :
    Low w.pulse (fun i => f (parent i)) := by
  obtain ⟨L, hL, hcount⟩ := w.count
  change Tendsto (fun i => (∑ e ∈ w.B.E i, |f (parent i) e|) / w.B.size i ^ 2) w.pulse.U (𝓝 0)
  rw [w.Ueq]
  refine tendsto_order.mpr ⟨fun _ hr => Eventually.of_forall fun i => hr.trans_le ?_, ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)
  intro ε hε
  let δ := ε / 2 / L
  have hδ : 0 < δ := div_pos (half_pos hε) hL
  filter_upwards [hcount, z.charge, Y.t.inherit.eventually (hf δ hδ)] with i hi hc hfi
  refine lt_of_le_of_lt ((div_le_iff₀ (sq_pos_of_pos (w.B.pos i))).mpr ?_) (half_lt_self hε)
  rw [w.sub, w.size]
  -- The first slots charge distinct pairs of the core.
  have hinj : Set.InjOn (fun e => slot e 0) ↑(body (z.atI i)) := by
    intro e he d hd hed
    change slot e 0 = slot d 0 at hed
    exact (T.dotted (z.atI i).page.marks).2.2 e (mem_body.mp he).1 d (mem_body.mp hd).1
      _ (in_dots e 0) (hed.symm ▸ in_dots d 0)
  have hsub : (body (z.atI i)).image (fun e => slot e 0) ⊆ core (z.atI i) := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    exact slot_core he 0
  calc
    _ ≤ ∑ e ∈ body (z.atI i), δ * C (parent i) (slot e 0) :=
      Finset.sum_le_sum fun e he => hfi e (mem_body.mp he).1
    _ = δ * ∑ p ∈ (body (z.atI i)).image (fun e => slot e 0), C (parent i) p := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ δ * (L * (k i : ℝ)^2) := by
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans hi) hδ.le
      exact fun p hp _ => zero_le_one.trans (hc p (mem_core.mp hp).1)
    _ = _ := by rw [← mul_assoc, show δ * L = ε / 2 from div_mul_cancel₀ _ hL.ne']

private lemma slope_pass (w : Crop z) (i : ℕ) : slope w.pulse i = slope Y (parent i) := by
  funext p
  exact congrArg (fun b : Scene a => b.m p.1) (w.eq i)

private lemma inner_core {i : ℕ} {p : Pair} (hp : p ∈ core (z.atI i)) (f : Pay) :
    inner z f i p = f (parent i) p := by
  simp only [P.inner, flag, if_pos hp, one_mul]

theorem scalar_pass {f : Pay} (hf : Scalar Y f) (hp : Paid Y C f) (w : Crop z) :
    Scalar w.pulse (inner z f) := by
  refine ⟨?_, w.slow hf.bound hp.calm, ?_⟩
  · obtain ⟨B, hB, hb⟩ := hf.bound
    refine ⟨B, hB, ?_⟩
    change ∀ᶠ i in w.pulse.U, ∀ p ∈ (w.B.s i).P, |inner z f i p| ≤ B
    rw [w.Ueq]
    filter_upwards [Y.t.inherit.eventually hb] with i hi p hpi
    by_cases h : p ∈ core (z.atI i)
    · rw [inner_core h]
      exact hi p ((w.inside i).2 hpi)
    · simpa [P.inner, flag, h] using hB.le
  · have hs := low_pass hp.fine w
    unfold Low at hs ⊢
    refine hs.congr' (Eventually.of_forall fun i => ?_)
    refine congrArg (fun x => x / w.pulse.size i ^ 2) (Finset.sum_congr rfl fun e he => ?_)
    change e ∈ w.B.E i at he
    rw [w.sub] at he
    have hr : read (inner z f) i e = read f (parent i) e :=
      funext fun j => inner_core (slot_core he j) f
    have hm : read (slope w.pulse) i e = read (slope Y) (parent i) e :=
      funext fun j => congrFun (slope_pass w i) (slot e j)
    simp only [err, hr, hm]

def Lab.pass (h : Lab Y ι) (hh : EquippedLab h C) (w : Crop z) : Lab w.pulse ι where
  h j := inner z (h.h j)
  ok j := scalar_pass (h.ok j) (hh.paid j) w
  o := h.o
  m := h.m
  normed := by
    rw [w.Ueq]
    filter_upwards [Y.t.inherit.eventually h.normed] with i hi p hp
    obtain ⟨ha, hc⟩ := Finset.mem_inter.mp hp
    rw [inner_core hc, inner_core hc, slope_pass]
    exact hi p ha

end Erdos104.L
