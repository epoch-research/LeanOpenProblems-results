import Submission.V.Base
noncomputable section
namespace Erdos104.Ve
open Erdos104 D A M W T Z H P L B G I J U Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}
variable {e : ℕ → Edge} {u : Pt}

lemma pt_zero (he : onPage z e) : Tendsto (fun i => pt z i (e i)) z.U (𝓝 (0:Pt)) := by
  have hx : Tendsto (fun i => 3*(z.atI i).ε) z.U (𝓝 0) := by simpa using z.small.const_mul 3
  refine squeeze_zero_norm' ?_ hx
  filter_upwards [he] with i hi
  have h := (z.atI i).page.sub hi
  obtain ⟨h₁,h₂⟩ := ShearAux.small_coords (qpos z i) (qle z i) ((scene z i).arc.base.small _ h)
    ((scene z i).arc.tiny _ h)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (h₁.trans (le_mul_of_one_le_left (scene z i).hε.le (by norm_num))) h₂

lemma root_zero (z : Lens Y C F) : Tendsto (root z) z.U (𝓝 (0:Pt)) := pt_zero (z:=z) z.good

lemma chart_zero (he : onPage z e) : Tendsto (fun i => M.z (q z i) (pt z i (e i))) z.U (𝓝 (0:Pt)) := by
  refine squeeze_zero_norm' (he.mono fun i hi => (scene z i).arc.tiny _ ((z.atI i).page.sub hi)) z.small

lemma real_pos (he : onPage z e) : ∀ᶠ i in z.U,
    (z.atI i).pt (e i) = (z.r i)⁻¹ • (shear a.s (M.z (q z i) (pt z i (e i))) -
      shear a.s (M.z (q z i) (root z i))) := by
  filter_upwards [he,z.good] with i hi ho
  have h := (z.atI i).page.marks.hit (e i) hi 0 1 (by decide)
  rw [View.pt,View.x,h,(z.atI i).page.hit _ hi]
  exact congrArg (fun r => (z.r i)⁻¹ • ((scene z i).p (e i) - r)) ((z.atI i).page.hit _ ho)

lemma raw_limit (he : onPage z e) (hu : closeTo z e u) :
    Tendsto (fun i => ((pt z i (e i)).1 - (root z i).1)/z.r i) z.U (𝓝 (raw a.s u)) := by
  refine (hu.fst_nhds.sub (hu.snd_nhds.const_mul a.s)).congr' ?_
  filter_upwards [real_pos he] with i hi
  rw [hi]; simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,shear,M.z]; ring

lemma y_limit (he : onPage z e) (hu : closeTo z e u) :
    Tendsto (fun i => ((M.z (q z i) (pt z i (e i))).2 - (M.z (q z i) (root z i)).2)/z.r i) z.U (𝓝 u.2) := by
  refine hu.snd_nhds.congr' ?_
  filter_upwards [real_pos he] with i hi
  rw [hi]; simp only [Prod.smul_snd,Prod.snd_sub,smul_eq_mul,shear,div_eq_inv_mul]

lemma touch_at (ht : 0 < τ) (hs : Sane h z) (hl : l.Active) (X : ℝ) : ∃ f : Touch l, f.X = X := by
  obtain ⟨_,hs⟩ := U.sample (z:=z) ht hs.eq.equip X
  obtain ⟨f,hf,_⟩ := hs l hl
  exact ⟨f,hf⟩

lemma raw_pos (f : Touch l) (hp : Correct z p) :
    Tendsto (rawAt p f) z.U (𝓝 (raw a.s (l.point f.X))) :=
  (f.position hp).fst_nhds.sub ((f.position hp).snd_nhds.const_mul _)

lemma normals (f : Touch l) : ∀ᶠ i in z.U, A.sq (normal f i) = 1 := by
  filter_upwards [inc f] with i hi
  simp only [normal,A.sq,Prod.fst_sub,Prod.snd_sub,← neg_sub (atTouch f i).1,
    ← neg_sub (atTouch f i).2,neg_sq]
  exact hi

lemma normal_bd (f : Touch l) : Bd z.time (normal f) := by
  refine ⟨1,?_⟩
  filter_upwards [normals f] with i hi
  apply (len_norm _).1.trans
  unfold len; rw [hi,Real.sqrt_one]

lemma ctr_limit (f : Touch l) : ∃ c : Pt, Tendsto (ctrOf l) z.U (𝓝 c) ∧ A.sq c = 1 := by
  have hn := (normal_bd f).tend
  refine ⟨limU z.time (normal f),?_,?_⟩
  · have h := hn.add (pt_zero (z := z) f.mem)
    rw [add_zero] at h
    exact h.congr fun i => sub_add_cancel _ _
  · exact tendsto_nhds_unique_of_eventuallyEq ((hn.fst_nhds.pow 2).add (hn.snd_nhds.pow 2))
      tendsto_const_nhds (normals f)
end Erdos104.Ve
