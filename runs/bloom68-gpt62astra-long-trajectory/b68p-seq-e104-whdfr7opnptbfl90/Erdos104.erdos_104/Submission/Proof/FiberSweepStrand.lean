import Submission.Proof.FiberSweepLimit

/-! Positive vertical derivative links between two labels. With simple
endpoints, an increasing-horizontal limiting link can fail only through a
charged point (not through an ordinary fold). -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Set Filter MvPolynomial
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

def frame (b : ℝ×ℝ) (u v : ℝ) : Point := ![b.1,b.2,u,v]

theorem continuous_frame : Continuous (fun z : (ℝ×ℝ)×(ℝ×ℝ) => frame z.1 z.2.1 z.2.2) := by
  apply continuous_pi; intro j; fin_cases j <;> dsimp [frame] <;> fun_prop

private theorem frame_slide (b : ℝ×ℝ) (u v h k : ℝ) : shift (slide (frame b u v) h) k=frame b (u+h) (v+k) := by
  funext i; fin_cases i <;> rfl

private theorem no_fold_pass (F : P4) (b : ℝ×ℝ) (v : ℝ → ℝ) (cv : Continuous v) {lo hi u : ℝ}
    (hu : u ∈ Ioo lo hi) (roots : ∀ s ∈ Ioo lo hi, eval (frame b s (v s)) F=0)
    (hv : eval (frame b u (v u)) (pderiv 3 F)=0) (hvv : 0<eval (frame b u (v u)) (pderiv 3 (pderiv 3 F))) :
    eval (frame b u (v u)) (pderiv 2 F)=0 := by
  let x := frame b u (v u)
  by_contra nz
  let dir : ℝ := if 0<eval x (pderiv 2 F) then 1 else -1
  have pdir : 0<dir*eval x (pderiv 2 F) := by
    dsimp only [dir]; split_ifs with h
    · simpa using h
    · simpa using (lt_of_le_of_ne (not_lt.mp h) nz)
  have edir : dir=1 ∨ dir= -1 := by dsimp [dir]; split <;> simp
  obtain ⟨a,ha,c,hc,k,hk,zone⟩ := fold_guard F x dir (roots u hu) hv pdir hvv (ε := min (u-lo) (hi-u)) (lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2))
  have good := mem_of_mem_nhds zone
  let I := Icc (-k) k
  have inwin (s : ℝ) (hs : s ∈ I) : u+dir*s ∈ Ioo lo hi := by
    have x₁ := hk.2.trans_le (min_le_left ..); have x₂ := hk.2.trans_le (min_le_right ..)
    rcases edir with e|e <;> rw [e] <;> constructor <;> linarith [hs.1,hs.2]
  let w := fun s => v (u+dir*s)-v u
  have eq (s z : ℝ) (hs : s ∈ I) (hz : w s=z) : eval (shift (slide x (dir*s)) z) F=0 := by
    rw [←hz,frame_slide]; dsimp only [w]; rw [add_sub_cancel]; exact roots _ (inwin s hs)
  have inside := between_gates w (by unfold w; fun_prop) isPreconnected_Icc (s := 0) (by exact ⟨by linarith [hk.1],hk.1.le⟩ : (0:ℝ) ∈ I)
    (by simpa [w] using And.intro ha.2 hc.1 : w 0 ∈ Ioo a c) (fun s hs => ⟨fun e => (good.1 s hs).1 (eq s _ hs e),fun e => (good.1 s hs).2 (eq s _ hs e)⟩)
  have mem : k ∈ I := ⟨by linarith [hk.1],le_rfl⟩
  exact (good.2.1 (w k) (Ioo_subset_Icc_self (inside k mem))).ne' (eq k _ mem rfl)

/-- For an actual continuous horizontal graph, every interior vertical
polar is singular or vertically degenerate. A limiting monotone link cannot
pass through an ordinary vertical extremum. -/
theorem graph_polar (F : P4) (b : ℝ×ℝ) (v : ℝ → ℝ) (cv : Continuous v) {lo hi u : ℝ}
    (hu : u ∈ Ioo lo hi) (roots : ∀ s ∈ Ioo lo hi, eval (frame b s (v s)) F=0)
    (hv : eval (frame b u (v u)) (pderiv 3 F)=0) :
    eval (frame b u (v u)) (pderiv 2 F)=0 ∨ eval (frame b u (v u)) (pderiv 3 (pderiv 3 F))=0 := by
  rcases lt_trichotomy (eval (frame b u (v u)) (pderiv 3 (pderiv 3 F))) 0 with h|h|h
  · left; have e := no_fold_pass (-F) b v cv hu (fun s hs => by simp [roots s hs]) (by simpa using hv) (by simp [h])
    simpa using e
  · exact Or.inr h
  · exact Or.inl (no_fold_pass _ _ _ cv hu roots hv h)

def clampU (lo hi u : ℝ) := max lo (min hi u)

theorem clampU_of_mem {lo hi u : ℝ} (h : u ∈ Icc lo hi) : clampU lo hi u=u := by simp [clampU,min_eq_right h.2,max_eq_right h.1]

/-- A compact link between two active labels, written on the whole line by
clamping its horizontal coordinate. Only the zero equation and simple-root
test are geometric premises; the labels need not have distinct projections
from all the other strands. -/
structure Link (F : P4) (b : ℝ×ℝ) (left right : ℝ×ℝ) where
  v : ℝ → ℝ
  continuous : Continuous v
  ordered : left.1≤right.1
  start : v left.1=left.2
  stop : v right.1=right.2
  zero : ∀ u, eval (frame b (clampU left.1 right.1 u) (v u)) F=0
  pos : ∀ u, 0<eval (frame b (clampU left.1 right.1 u) (v u)) (pderiv 3 F)

/-- A limit of links either remains a link of the actual limiting endpoints
or passes through a listed issue at a STRICTLY interior horizontal value.
The limit is tested on the same vertical line for all approaching links. -/
theorem link_limit {A : Type*} (l : Ultrafilter A) (F : P4) (base left right : A → ℝ×ℝ) {b a c : ℝ×ℝ}
    (bl : Tendsto base l (𝓝 b)) (al : Tendsto left l (𝓝 a)) (cl : Tendsto right l (𝓝 c))
    (start : 0<eval (frame b a.1 a.2) (pderiv 3 F)) (stop : 0<eval (frame b c.1 c.2) (pderiv 3 F))
    (finite : ∀ u : ℝ, {v : ℝ | eval (frame b u v) F=0}.Finite)
    (L : ∀ i, Link F (base i) (left i) (right i)) {R : ℝ} (bound : ∀ i u, (L i).v u ∈ Icc (-R) R)
    (lo hi : ℝ) : Nonempty (Link F b a c) ∨ ∃ u ∈ Ioo a.1 c.1, ∃ v, issues F lo hi (frame b u v) ∧
      Tendsto (fun i => (L i).v u) l (𝓝 v) := by
  let B : A → (ℝ×ℝ) × (ℝ×ℝ) := fun i => (base i,(left i).1,(right i).1)
  let x (z : ((ℝ×ℝ) × (ℝ×ℝ)) × (ℝ×ℝ)) := frame z.1.1 (clampU z.1.2.1 z.1.2.2 z.2.1) z.2.2
  have cx : Continuous x := continuous_frame.comp (by dsimp only [clampU]; fun_prop : Continuous (fun z : ((ℝ×ℝ) × (ℝ×ℝ)) × (ℝ×ℝ) => (z.1.1,clampU z.1.2.1 z.1.2.2 z.2.1,z.2.2)))
  have l₁ : Tendsto (fun i => (left i).1) (l : Filter A) (𝓝 a.1) := continuous_fst.continuousAt.tendsto.comp al
  have l₂ : Tendsto (fun i => (left i).2) (l : Filter A) (𝓝 a.2) := continuous_snd.continuousAt.tendsto.comp al
  have r₁ : Tendsto (fun i => (right i).1) (l : Filter A) (𝓝 c.1) := continuous_fst.continuousAt.tendsto.comp cl
  have r₂ : Tendsto (fun i => (right i).2) (l : Filter A) (𝓝 c.2) := continuous_snd.continuousAt.tendsto.comp cl
  have H : Tendsto B (l : Filter A) (𝓝 (b,(a.1,c.1))) := bl.prodMk_nhds (l₁.prodMk_nhds r₁)
  obtain ⟨v,cv,roots,lim⟩ := strand_limit l B H (fun z => eval (x z) F) (F.continuous_eval.comp cx) (fun s => finite (clampU a.1 c.1 s)) (fun i => (L i).v) (fun i => (L i).continuous) bound (fun i => (L i).zero)
  have ord : a.1≤c.1 := le_of_tendsto_of_tendsto' l₁ r₁ (fun i => (L i).ordered)
  have leftEq : v a.1=a.2 := tendsto_nhds_unique_of_eventuallyEq (lim _ (fun i => (left i).1) l₁) l₂ (Eventually.of_forall fun i => (L i).start)
  have rightEq : v c.1=c.2 := tendsto_nhds_unique_of_eventuallyEq (lim _ (fun i => (right i).1) r₁) r₂ (Eventually.of_forall fun i => (L i).stop)
  have fixed (s : ℝ) : Tendsto (fun i => (L i).v s) (l : Filter A) (𝓝 (v s)) := lim s (fun _ => s) tendsto_const_nhds
  have nonneg (s : ℝ) : 0≤eval (frame b (clampU a.1 c.1 s) (v s)) (pderiv 3 F) := by
    have atS := H.prodMk_nhds ((tendsto_const_nhds (x := s)).prodMk_nhds (fixed s))
    have z := (((pderiv 3 F).continuous_eval.comp cx).tendsto ((b,(a.1,c.1)),(s,v s))).comp atS
    exact ge_of_tendsto' z (fun i => (L i).pos s |>.le)
  let w (u : ℝ) := v (clampU a.1 c.1 u)
  have mem (u : ℝ) : clampU a.1 c.1 u ∈ Icc a.1 c.1 := ⟨le_max_left ..,max_le ord (min_le_left ..)⟩
  have rt (s : ℝ) (hs : s ∈ Icc a.1 c.1) : eval (frame b s (v s)) F=0 := by simpa only [x,clampU_of_mem hs] using roots s
  by_cases good : ∀ s ∈ Icc a.1 c.1, 0<eval (frame b s (v s)) (pderiv 3 F)
  · left; refine ⟨⟨w,cv.comp (by unfold clampU; fun_prop),ord,?_,?_,fun u => rt _ (mem u),fun u => good _ (mem u)⟩⟩
    · simpa [w,clampU_of_mem (left_mem_Icc.mpr ord)] using leftEq
    · simpa [w,clampU_of_mem (right_mem_Icc.mpr ord)] using rightEq
  · right; push Not at good; obtain ⟨s,hs,hn⟩ := good
    have h₀ := nonneg s; rw [clampU_of_mem hs] at h₀
    have hz := le_antisymm hn h₀
    have int : s ∈ Ioo a.1 c.1 := ⟨hs.1.lt_of_ne (fun e => by subst s; rw [leftEq] at hn; linarith),hs.2.lt_of_ne (fun e => by subst s; rw [rightEq] at hn; linarith)⟩
    obtain h|h := graph_polar F b v cv int (fun u h => rt u (Ioo_subset_Icc_self h)) hz
    · exact ⟨s,int,v s,⟨rt s hs,hz,Or.inl h⟩,fixed s⟩
    · exact ⟨s,int,v s,⟨rt s hs,hz,Or.inr (Or.inl h)⟩,fixed s⟩

end
end Research104.FiberSweep.Polar
