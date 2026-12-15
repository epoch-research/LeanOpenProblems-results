import Submission.U.Inside
import Submission.U.Certification
import Submission.U.Spread
import Submission.U.Typical
import Submission.U.Velocity
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}
variable {s : Seed h z} {x : Source h z} {α δ k' : ℝ}

lemma integrable (ht : 0 < τ) (hs : Sane h z) (g : Motion x k') :
    k' = 0 ∧ ∃ A, Free h.m (loci h) A ∧ ∀ l : Line z, central l →
      through h.m A (h.val l) l.b (g.Q.val l) := by
  obtain ⟨hk,A,r,ha,hr,hi⟩ := g.inner ht hs g.shows (fun {_ _ _ _} => g.spot_spec ht hs)
  exact ⟨hk,A,ha,g.spread ht hs ha hr hi (fun _ => typical hs.eq g.Q)⟩

/-- No bending at the prescribed scale, even after allowing for all
integrable motions and exceptional curves in the minimizing norm. -/
theorem exclude_source (ht : 0 < τ) (hs : Sane h z) (x : Source h z) : False := by
  obtain ⟨α,δ,hr⟩ := abundance ht hs
  obtain ⟨s⟩ := seed hs
  obtain ⟨b⟩ := best s x hr.1
  obtain ⟨k',g,hk,hb⟩ := b.motion ht hs hr
  obtain ⟨rfl,A,ha,hg⟩ := integrable ht hs g
  let W := fun i => b.A i + b.σ i • A
  have ht' : Tendsto W z.U (𝓝 0) := by
    simpa using (b.tend_zero ht hs hr).add (b.tiny.smul (tendsto_const_nhds (x := A)))
  have cheap : ∀ᶠ i in z.U, CheapOn s x.p i (W i) (b.σ i/4) α := by
    apply cheap_of s x.p (A := W) (r := fun i => b.σ i/4) hr.1
    intro l hl t
    have hd := hb l hl t
    rw [hg l hl,(L.normed hs.eq hl.active).2] at hd
    have hw := s.conv _ hl
    have hf : Tendsto (fun i => affine h.m A (s.val i (l.seq i)).1 (s.val i (l.seq i)).2 (x.p i (t.e i)))
        z.U (𝓝 (affine h.m A (h.val l) l.b (l.point t.X))) :=
      ((J.affine_cont h.m).tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        (hw.fst_nhds.prodMk_nhds (hw.snd_nhds.prodMk_nhds (t.position x.correct))))
    have H := hd.sub hf
    rw [sub_self] at H
    filter_upwards [H.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1/4)] with i hi
    have he : residual s x.p (W i) i (l.seq i) (t.e i) =
        (b.speed i (l.seq i) (t.e i) - affine h.m A (s.val i (l.seq i)).1
          (s.val i (l.seq i)).2 (x.p i (t.e i))) * b.σ i := by
      simp only [Best.speed, W,residual,affine_plus,sub_mul,div_mul_cancel₀ _ (b.pos i).ne']; ring
    rw [he,abs_mul,abs_of_pos (b.pos i)]
    exact (mul_le_mul_of_nonneg_right hi (b.pos i).le).trans_eq (by ring)
  obtain ⟨i,hi,hn,hc,hs',hk'⟩ := (b.bound.and (b.nice.and (cheap.and
    ((ht'.norm.eventually_le_const (by simp : ‖(0:Params ι)‖ < 1)).and
    (hk.eventually_le_const (by norm_num : (0:ℝ) < 1/4)))))).exists
  have hp := b.pos i
  have hle := hi (W i) (hn.1.add (ha.scale _)) hs' (b.σ i/4)
    (by linarith only [(div_le_iff₀ hp).mp hk']) hc
  linarith
end Erdos104.U
