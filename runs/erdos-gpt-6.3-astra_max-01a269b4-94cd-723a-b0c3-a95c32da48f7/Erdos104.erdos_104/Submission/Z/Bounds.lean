import Submission.Z.Plane
import Submission.Z.Count
noncomputable section
namespace Erdos104.Z
open Erdos104 D A M W T Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}

lemma View.row_ball {w : View a} {p q : Pair} (h : p ∈ w.P) (h' : q ∈ w.P)
    (hpq : p.1 = q.1) : ‖w.x p - w.x q‖ ≤ (a.K+1)*|w.X p - w.X q| := by
  obtain ⟨l,t⟩ := p
  obtain ⟨l',d⟩ := q
  change l = l' at hpq
  subst l'
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hK := a.hk
  have he : w.ε ≤ 1 := by
    have h1 : 4*w.ε*a.K ≤ 1 := w.page.small
    have h2 : 0 < w.ε := w.page.b.hε
    linarith [le_mul_of_one_le_right h2.le hK]
  refine max_le (le_mul_of_one_le_left (abs_nonneg _) (by linarith)) ?_
  have hc := View.chord h h'
  have hb := abs_sub_abs_le_abs_sub _ _ |>.trans hc
  rw [abs_mul] at hb
  change |w.Y (l,t) - w.Y (l,d)| ≤ _
  linarith only [mul_le_mul_of_nonneg_right (View.bnd (mem_pairs.mp h).1)
    (abs_nonneg (w.X (l,t) - w.X (l,d))),mul_le_mul_of_nonneg_right he
    (abs_nonneg (w.X (l,t) - w.X (l,d))),hb]

lemma View.pt_dist (w : View a) (e f : Edge) :
    dist (w.pt e) (w.pt f) = dist (w.page.n.p e) (w.page.n.p f) / w.r := by
  rw [dist_eq_norm,dist_eq_norm,pt,pt,x,x,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos w.pos, inv_mul_eq_div]

lemma View.tiny {w : View a} {l t : V} (he : w.e ∈ w.E) (h : (l,t) ∈ w.P) :
    |w.Y (l,t) - w.m l*w.X (l,t) - w.b l| ≤ w.ε * (|w.X (l,t)| + 2*a.K * |w.b l|) := by
  have hl := (mem_pairs.mp h).1
  rw [show w.Y (l,t) - w.m l * w.X (l,t) - w.b l =
      w.Y (l,t) - w.Y (w.home l) - w.m l * (w.X (l,t) - w.X (w.home l)) by unfold b; ring]
  exact (chord h (home_mem he hl)).trans <| mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add le_rfl (home_bnd he hl))) w.page.b.hε.le

@[simp] lemma View.mem_patch {w : View a} {p : Pair} {H : ℝ} :
    p ∈ w.patch H ↔ p ∈ w.P ∧ ‖w.x p‖ ≤ H := by simp [patch]

@[simp] lemma View.mem_zone {w : View a} {l : V} {H : ℝ} :
    l ∈ w.zone H ↔ l ∈ w.L ∧ |w.b l| ≤ H := Finset.mem_filter

lemma Lens.charge (z : Lens Y C F) : ∀ᶠ i in z.U, ∀ p ∈ (z.atI i).P, 1 ≤ C (parent i) p := by
  obtain ⟨_,_,h⟩ := z.bank.pos
  exact Y.t.inherit.eventually (h.mono fun _ hi => hi.2)

lemma Lens.small (z : Lens Y C F) : Tendsto (fun i => (z.atI i).ε) z.U (𝓝 0) :=
  Y.tiny.comp Y.t.inherit

lemma Line.b_abs (l : Line z) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in z.U, |(z.atI i).b (l.seq i)| ≤ B := by
  obtain ⟨B,hB⟩ := l.loc
  exact ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),hB.mono fun i hi =>
    (show _ ≤ B by simpa using hi).trans (le_max_left _ _)⟩

lemma Line.home_probe (l : Line z) : Probe l l.home := by
  obtain ⟨B,hp,h⟩ := l.b_abs
  have hh := (z.good.and l.mem).mono (fun i hi => View.home_mem hi.1 hi.2)
  refine ⟨hh.mono fun _ hi => mem_row.mpr ⟨hi,rfl⟩, giant a * (2*a.K*B), ?_⟩
  filter_upwards [hh,z.good,l.mem,h] with i hi he hl hb
  have hk : 1 ≤ 2*a.K := by linarith only [a.hk]
  exact View.x_bnd he hi (hb.trans (le_mul_of_one_le_left hp.le hk))
    ((View.home_bnd he hl).trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hk)))

lemma Line.slope (l : Line z) : Tendsto (fun i => (z.atI i).m (l.seq i)) z.U (𝓝 l.m) :=
  Bd.tend ⟨a.K,l.mem.mono fun _ hi => by rw [Real.norm_eq_abs]; exact View.bnd hi⟩

lemma Line.intercept (l : Line z) : Tendsto (fun i => (z.atI i).b (l.seq i)) z.U (𝓝 l.b) :=
  l.loc.tend

lemma Line.mag (l : Line z) : |l.m| ≤ a.K :=
  le_of_tendsto l.slope.abs (l.mem.mono fun _ hi => View.bnd hi)

variable {l t : Line z} {p : ℕ → Pair}

lemma Line.both (h : l.role ≠ t.role) : ∀ᶠ i in z.U, l.pair t i ∈ (z.atI i).P := by
  filter_upwards [l.mem,t.mem,l.fixed,t.fixed] with i hi hj hx hy
  exact mem_pairs.mpr ⟨hi,hj,by rwa [hx,hy]⟩

lemma Line.sep (h : l.role ≠ t.role) : 1 ≤ a.K * |l.m - t.m| :=
  ge_of_tendsto ((l.slope.sub t.slope).abs.const_mul a.K)
    ((both h).mono fun _ hi => View.sep hi)

lemma Line.ne (h : l.role ≠ t.role) : l.m ≠ t.m := by
  intro he; have hx := sep h; rw [he, sub_self,abs_zero,mul_zero] at hx; norm_num at hx

lemma Line.probe (h : l.role ≠ t.role) : Probe l (l.pair t) := by
  obtain ⟨B,_,hb⟩ := l.b_abs
  obtain ⟨B',_,hb'⟩ := t.b_abs
  refine ⟨(both h).mono fun _ hi => mem_row.mpr ⟨hi,rfl⟩,giant a * max B B',?_⟩
  filter_upwards [z.good,both h,hb,hb'] with i he hi ha hd
  exact View.cross_bnd he hi (ha.trans (le_max_left _ _)) (hd.trans (le_max_right _ _))

lemma Probe.inc (h : Probe l p) {q : Pt} (hq : Tendsto (fun i => (z.atI i).x (p i)) z.U (𝓝 q)) :
    q.2 = l.m * q.1 + l.b := by
  have hx := hq.fst_nhds
  have h1 := ((hq.snd_nhds.sub (l.slope.mul hx)).sub l.intercept).abs
  have h2 := z.small.mul (hx.abs.add (l.intercept.abs.const_mul (2*a.K)))
  have hg := le_of_tendsto_of_tendsto h1 h2 (show ∀ᶠ i in z.U,
      |(z.atI i).Y (p i) - (z.atI i).m (l.seq i) * (z.atI i).X (p i) - (z.atI i).b (l.seq i)| ≤
      (z.atI i).ε * (|(z.atI i).X (p i)| + 2*a.K * |(z.atI i).b (l.seq i)|) by
    filter_upwards [z.good,h.mem] with i he hi
    rw [← (mem_row.mp hi).2]; exact View.tiny he (mem_row.mp hi).1)
  rw [zero_mul,abs_nonpos_iff] at hg; linarith

lemma Line.meet (h : l.role ≠ t.role) :
    Tendsto (fun i => (z.atI i).x (l.pair t i)) z.U (𝓝 (l.point (l.inter t))) := by
  have hh := (probe h).loc.tend
  let q := limU z.time (fun i => (z.atI i).x (l.pair t i))
  have h₁ : q.2 = _ := (probe h).inc hh
  have h₂ : q.2 = _ := (probe h.symm).inc (hh.congr (fun i => View.turn (z.atI i) (l.seq i) (t.seq i)))
  have he : q.1 = l.inter t := (eq_div_iff (sub_ne_zero.mpr (ne h))).mpr (by linarith)
  have H : q = l.point (l.inter t) := Prod.ext he (by rw [h₁,he])
  rw [← H]; exact hh

lemma Line.abscissa (h : l.role ≠ t.role) :
    Tendsto (fun i => (z.atI i).X (l.pair t i)) z.U (𝓝 (l.inter t)) := (meet h).fst_nhds
end Erdos104.Z
