import Submission.U.Touch
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}

structure Best (s : Seed h z) (x : Source h z) (α : ℝ) where
  σ : ℕ → ℝ
  A : ℕ → Params ι
  pos : ∀ i, 0 < σ i
  bound : ∀ᶠ i in z.U, ∀ B : Params ι, Free h.m (loci h) B → ‖B‖ ≤ 1 →
    ∀ r, x.ρ i ≤ r → CheapOn s x.p i B r α → σ i ≤ 2*r
  nice : ∀ᶠ i in z.U, Free h.m (loci h) (A i) ∧ ‖A i‖ ≤ 1 ∧
    x.ρ i ≤ σ i ∧ CheapOn s x.p i (A i) (σ i) α
  tiny : Tendsto σ z.U (𝓝 0)

lemma cheap_of (s : Seed h z) (p : Dots) {A : ℕ → Params ι} {r : ℕ → ℝ} {α : ℝ} (ha : 0 < α)
    (hc : ∀ l : Line z, central l → ∀ t : Touch l,
      ∀ᶠ i in z.U, |residual s p (A i) i (l.seq i) (t.e i)| ≤ r i) :
    ∀ᶠ i in z.U, CheapOn s p i (A i) (r i) α := by
  by_contra hn
  let bad := fun i => (center z i).filter fun v => ¬ ok s p (A i) i v (r i)
  have pop : Pop z bad := by
    refine ⟨⟨α,ha,?_⟩,a.K+1,Eventually.of_forall fun i => ?_⟩
    · exact (Ultrafilter.eventually_not.mpr hn).mono fun _ hi => (lt_of_not_ge hi).le
    · exact (Finset.filter_subset _ _).trans (centers z i)
  obtain ⟨l,hl⟩ := pop.witness
  have hcen : central l := hl.mono fun _ hi => (Finset.mem_filter.mp hi).1
  have hbad := hl.mono fun _ hi => (Finset.mem_filter.mp hi).2
  unfold ok at hbad
  push Not at hbad
  obtain ⟨e,he⟩ := Time.choose (t := z.time) hbad
  let t : Touch l := {
    e := e
    mem := he.mono fun _ hi => (Finset.mem_filter.mp hi.1).1
    loc := ⟨width a,he.mono fun _ hi => (Finset.mem_filter.mp hi.1).2⟩
    along := by
      filter_upwards [l.fixed,he] with i hr hi
      rw [← hr]
      exact hi.2.1 }
  obtain ⟨i,hi,hc'⟩ := (he.and (hc l hcen t)).exists
  exact (not_lt.mpr hc') hi.2.2

theorem residual_tend (s : Seed h z) (hp : Correct z p) {A : ℕ → Params ι} {L : Params ι}
    (ha : Tendsto A z.U (𝓝 L)) (hl : central l) (t : Touch l) :
    Tendsto (fun i => residual s p (A i) i (l.seq i) (t.e i)) z.U
      (𝓝 (-affine h.m L (h.val l) l.b (l.point t.X))) := by
  have hm : h.val l h.m = l.m := by
    have ht : Tendsto (fun i => h.h h.m (parent i) (l.home i)) z.U (𝓝 l.m) := by
      refine l.slope.congr' ?_
      filter_upwards [Y.t.inherit.eventually h.normed,hl.active] with i hi hact
      exact (hi _ hact).2.symm
    exact ht.limUnder_eq
  have hu := s.conv l hl
  have hq := t.position hp
  have hc := ((affine_cont h.m).tendsto _).comp
    (ha.prodMk_nhds (hu.fst_nhds.prodMk_nhds (hu.snd_nhds.prodMk_nhds hq)))
  have hd := (hq.snd_nhds.sub ((tendsto_pi_nhds.mp hu.fst_nhds h.m).mul hq.fst_nhds)).sub hu.snd_nhds
  have hz : (l.point t.X).2 - h.val l h.m * (l.point t.X).1 - l.b = 0 := by
    rw [hm]; simp
  rw [← zero_sub (affine _ _ _ _ _),← hz]
  exact hd.sub hc

theorem best (s : Seed h z) (x : Source h z) {α : ℝ} (ha : 0 < α) : Nonempty (Best s x α) := by
  let good (i : ℕ) (r : ℝ) (B : Params ι) := Free h.m (loci h) B ∧ ‖B‖ ≤ 1 ∧
    x.ρ i ≤ r ∧ CheapOn s x.p i B r α
  let S (i : ℕ) := {r : ℝ | ∃ B, good i r B}
  have feasible (r : ℝ) (hr : 0 < r) : ∀ᶠ i in z.U, r ∈ S i := by
    have hc : ∀ᶠ i in z.U, CheapOn s x.p i 0 r α := by
      apply cheap_of s x.p (A := fun _ => 0) (r := fun _ => r) ha
      intro l hl t
      have ht := residual_tend s x.correct (A := fun _ => 0) tendsto_const_nhds hl t
      have hz : -affine h.m 0 (h.val l) l.b (l.point t.X) = 0 := by simp [affine]
      rw [hz] at ht
      filter_upwards [Metric.tendsto_nhds.mp ht r hr] with i hi
      rw [Real.dist_eq,sub_zero] at hi
      exact hi.le
    filter_upwards [x.tiny.eventually (gt_mem_nhds hr),hc] with i hi hcheap
    exact ⟨0,free_zero _ _,by simp,le_of_lt hi,hcheap⟩
  have pick (i : ℕ) : ∃ (σ : ℝ) (A : Params ι), 0 < σ ∧
      ((S i).Nonempty → good i σ A ∧ ∀ r ∈ S i, σ ≤ 2*r) := by
    by_cases hne : (S i).Nonempty
    · have hb : x.ρ i ∈ lowerBounds (S i) := by
        rintro r ⟨B,hB⟩
        exact hB.2.2.1
      have hp := (x.pos i).trans_le (le_csInf hne hb)
      obtain ⟨σ,⟨A,hA⟩,hσ⟩ := exists_lt_of_csInf_lt hne (show sInf (S i) < 2*sInf (S i) by linarith)
      refine ⟨σ,A,(x.pos i).trans_le hA.2.2.1,fun _ => ⟨hA,fun r hr => ?_⟩⟩
      exact hσ.le.trans (mul_le_mul_of_nonneg_left (csInf_le ⟨_,hb⟩ hr) (by norm_num))
    · exact ⟨1,0,one_pos,fun hn => (hne hn).elim⟩
  choose σ A hpos hmin using pick
  have hs := (feasible 1 one_pos).mono fun i hi => hmin i ⟨1,hi⟩
  refine ⟨⟨σ,A,hpos,?_,hs.mono fun _ hi => hi.1,?_⟩⟩
  · filter_upwards [hs] with i hi B hf hb r hr hc
    exact hi.2 r ⟨B,hf,hb,hr,hc⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hs,feasible (ε/3) (by positivity)] with i hi hr
    rw [Real.dist_eq,sub_zero,abs_of_pos (hpos i)]
    linarith only [hε,hi.2 _ hr]

end Erdos104.U
