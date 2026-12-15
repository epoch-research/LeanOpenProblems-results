import Submission.U.Exclude
noncomputable section
namespace Erdos104.Ve
open Erdos104 D A M W T Z H P L B G I J U Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

abbrev scene (z : Lens Y C F) (i : ℕ) := (z.atI i).page.b
abbrev q (z : Lens Y C F) (i : ℕ) := (scene z i).q
abbrev pt (z : Lens Y C F) (i : ℕ) := (scene z i).d.p
abbrev root (z : Lens Y C F) (i : ℕ) := pt z i (z.e i)
abbrev ctrOf (l : Line z) (i : ℕ) := ctr (scene z i).d (l.seq i)
abbrev atTouch (f : Touch l) (i : ℕ) := pt z i (f.e i)
abbrev normal (f : Touch l) (i : ℕ) := ctrOf l i - atTouch f i
abbrev area (f : Touch l) (i : ℕ) := M.w (ctrOf l i) (atTouch f i)
abbrev divr (f : Touch l) (i : ℕ) := q z i * (normal f i).2 + a.s * area f i
abbrev gam (f : Touch l) (i : ℕ) := q z i / divr f i
abbrev onPage (z : Lens Y C F) (e : ℕ → Edge) := ∀ᶠ i in z.U, e i ∈ (z.atI i).E
abbrev closeTo (z : Lens Y C F) (e : ℕ → Edge) (u : Pt) :=
  Tendsto (fun i => (z.atI i).pt (e i)) z.U (𝓝 u)

abbrev xAt (p : Dots) (f : Touch l) (i : ℕ) := (p i (f.e i)).1
abbrev yAt (p : Dots) (f : Touch l) (i : ℕ) := (p i (f.e i)).2
abbrev rawAt (p : Dots) (f : Touch l) (i : ℕ) := raw a.s (p i (f.e i))

abbrev Lift (l : Line z) (p : Dots) (ρ : ℕ → ℝ) (g : ℝ → ℝ) :=
  ∃ B M : ℕ → ℝ, ∀ f : Touch l,
    Tendsto (fun i => (yAt p f i - B i - M i*xAt p f i) / ρ i) z.U (𝓝 (g f.X))

abbrev straight (z : Lens Y C F) := ∀ e, onPage z e →
  Tendsto (fun i => (pt z i (e i)).1 / q z i) z.U (𝓝 0)

abbrev flat (z : Lens Y C F) : Dots := fun i e =>
  shear a.s (((pt z i e).1-(root z i).1)/z.r i, ((pt z i e).2-(root z i).2)/(q z i * z.r i))

abbrev roundScale (z : Lens Y C F) (i : ℕ) := z.r i / q z i

def Oriented (z : Lens Y C F) (u : R → ℝ) := (∀ j, (u j)^2 = 1) ∧
  ∀ l : Line z, ∀ f : Touch l, ∀ᶠ i in z.U, 0 < u l.role * divr f i

abbrev form (s q m : ℝ) := (den s m)^2 + (q*m)^2
abbrev signRoot (s q u m : ℝ) := u * Real.sqrt (form s q m)

def roundTune (s q : ℝ) (u : R → ℝ) : Tune :=
  ⟨fun j m => signRoot s q (u j) m * form s q m,fun _ _ => 0,fun _ _ => 0⟩


lemma qpos (z : Lens Y C F) (i : ℕ) : 0 < q z i := (scene z i).arc.base.pos
lemma qle (z : Lens Y C F) (i : ℕ) : q z i ≤ 1 := (scene z i).arc.base.le
lemma small_q (z : Lens Y C F) (ht : a.T = some t) : Tendsto (q z) z.U (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z.small
    (fun i => (qpos z i).le) fun i => ?_
  have arc := (scene z i).arc
  conv at arc => arg 6; rw [ht]
  have hk := arc.kind
  exact hk.1

lemma places (z : Lens Y C F) (ht : a.T = some t) (i : ℕ) : t 0 = .top ∧ t 1 ≠ .steep ∧
    (Mixed t → ∀ e ∈ (scene z i).E, |(pt z i e).1| ≤ (scene z i).ε * q z i) ∧
    ∀ e ∈ (scene z i).E, ∀ j, placeOK a.K (q z i) (scene z i).ε (pt z i e) (u (scene z i).d e j) (t j) := by
  have arc := (scene z i).arc
  conv at arc => arg 6; rw [ht]
  have hk := arc.kind
  exact hk.2

lemma place (ht : a.T = some t) (f : Touch l) :
    ∀ᶠ i in z.U, placeOK a.K (q z i) (scene z i).ε (atTouch f i) (ctrOf l i) (t l.role) := by
  filter_upwards [f.mem,f.along] with i hi ha
  have h := (places z ht i).2.2.2 (f.e i) ((z.atI i).page.sub hi) l.role
  unfold M.u at h; rw [ha] at h; exact h

lemma inc (f : Touch l) : ∀ᶠ i in z.U, Cu.eqOne (ctrOf l i) (atTouch f i) := by
  filter_upwards [f.mem,f.along] with i hi ha
  have h := M.ConeAux.incident (scene z i).good ((z.atI i).page.sub hi) l.role
  unfold M.u at h; rw [ha] at h; exact h

lemma coord (f : Touch l) : ∀ᶠ i in z.U,
    |area f i / divr f i - (z.atI i).m (l.seq i)| ≤ (z.atI i).ε ∧
    max (q z i) |area f i| ≤ a.K * |divr f i| := by
  filter_upwards [f.mem,f.along] with i hi ha
  have h := (scene z i).incl (f.e i) ((z.atI i).page.sub hi) l.role
  unfold M.u at h; rw [ha] at h; exact h

lemma divr_ne (f : Touch l) : ∀ᶠ i in z.U, divr f i ≠ 0 := by
  filter_upwards [coord f] with i hi he
  have h := (qpos z i).trans_le ((le_max_left _ _).trans hi.2)
  rw [he,abs_zero,mul_zero] at h; exact lt_irrefl _ h

lemma rate (f : Touch l) : Tendsto (fun i => area f i / divr f i) z.U (𝓝 l.m) := by
  have ht : Tendsto (fun i => area f i / divr f i - (z.atI i).m (l.seq i)) z.U (𝓝 0) :=
    squeeze_zero_norm' ((coord f).mono fun i hi => by rw [Real.norm_eq_abs]; exact hi.1) z.small
  simpa only [sub_add_cancel,zero_add] using ht.add l.slope

lemma normalY (f : Touch l) : Tendsto (fun i => gam f i * (normal f i).2) z.U (𝓝 (den a.s l.m)) := by
  refine ((rate f).const_mul a.s |>.const_sub 1).congr' ?_
  filter_upwards [divr_ne f] with i hi
  rw [gam];field_simp;ring

lemma straight_none (z : Lens Y C F) (hn : a.T = none) : straight z := by
  intro e he
  refine squeeze_zero_norm' ?_ (show Tendsto (fun i => (z.atI i).ε * a.K) z.U (𝓝 0) by
    simpa only [zero_mul] using z.small.mul_const a.K)
  filter_upwards [he] with i hi
  have arc := (scene z i).arc
  conv at arc => arg 6; rw [hn]
  have hk := arc.kind
  have hx := (scene z i).arc.tiny (e i) ((z.atI i).page.sub hi)
  have hx' : |(pt z i (e i)).1| ≤ (z.atI i).ε := by
    rw [Prod.norm_def,Real.norm_eq_abs] at hx; exact (le_max_left _ _).trans hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (qpos z i),div_le_iff₀ (qpos z i),mul_assoc]
  exact hx'.trans (le_mul_of_one_le_right (scene z i).hε.le hk)

lemma straight_mix (z : Lens Y C F) (ht : a.T = some t) (hm : Mixed t) : straight z := by
  intro e he
  refine squeeze_zero_norm' ?_ z.small
  filter_upwards [he] with i hi
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (qpos z i),div_le_iff₀ (qpos z i)]
  exact (places z ht i).2.2.1 hm _ ((z.atI i).page.sub hi)

end Erdos104.Ve
