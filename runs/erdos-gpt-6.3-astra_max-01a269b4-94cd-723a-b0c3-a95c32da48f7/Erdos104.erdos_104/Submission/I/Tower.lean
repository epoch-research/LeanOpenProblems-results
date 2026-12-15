import Submission.I.Ruled

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι}

/-- The stationary set of lifted pencils used for infinitesimal projections. -/
structure Pencils (m o : ι) (S : Set (TrioV ι)) : Prop where
  nz : S.Nonempty
  sep : ∀ x ∈ S, ∀ i j, i ≠ j → x i m ≠ x j m
  pole : ∀ x ∈ S, ∀ j, x j o = 1
  col : ∀ x ∈ S, Col m x
  ruled : Ruled m S
  span : ∀ u : Vec ι, (∀ x ∈ S, ∀ j, u ⬝ᵥ x j = 0) → u = 0

structure Sane (h : Lab Y ι) (z : Lens Y C F) : Prop where
  top : maximal a τ ι
  full : Full h z
  eq : EquippedLab h C
  known : ∃ g, Known h C g
  fine : Fine Y C (cost h)
  thick : ∀ x ∈ loci h, ∀ j, h.Supp z j (x j)
  ruled : Ruled h.m (loci h)

abbrev SeedV (ι : Type) := Vec ι × ℝ
abbrev Lifted (m : ι) (S : Set (TrioV ι)) (x : R → SeedV ι) :=
  (fun j => (x j).1) ∈ S ∧ ∃ p : Pt, ∀ j, (x j).2 = p.2 - (x j).1 m * p.1

structure Seed (h : Lab Y ι) (z : Lens Y C F) where
  val : ℕ → V → SeedV ι
  lift : ∀ᶠ i in z.U, ∀ e ∈ coreE z i, Lifted h.m (loci h) (tuple (val i) e)
  conv : ∀ l : Line z, central l → Tendsto (fun i => val i (l.seq i)) z.U (𝓝 (h.val l,l.b))

lemma along_any (ht : 0 < τ) (hh : EquippedLab h C) {l : Line z} (hl : l.Active) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ t : Trio z, Along t l ∧ |t.pt.1-x| ≤ r := by
  have hd := (H.flat hh.equip z l hl).1
  obtain ⟨t,ha,_,hb⟩ := choose_trio (l := l) (x := x) (r := r)
    (S := fun i => B.star (z.atI i) (l.seq i) x r) (Eventually.of_forall fun _ => Finset.Subset.refl _)
    (by positivity : 0 < τ * l.θ 0 1 * r / 4) ((reach ht hh.equip hl x hr).mono fun i hi => by linarith only [hi])
  exact ⟨t,ha,hb⟩

theorem marked (hs : Sane h z) (t : Trio z) : (fun j => h.val (t.lines j)) ∈ loci h := by
  have ht : Tendsto (fun i => h.tag (parent i) (t.e i)) z.U (𝓝 fun j => h.val (t.lines j)) := by
    apply tendsto_pi_nhds.mpr; intro j
    apply observe hs.eq
    obtain ⟨H,hH⟩ := t.loc
    refine ⟨?_,H,?_⟩
    · filter_upwards [t.mem,t.matchV] with i hi hj
      exact mem_row.mpr ⟨(z.atI i).page.marks.pair hi (L.diff j), hj j⟩
    · filter_upwards [t.mem,hH] with i hi hj
      change ‖(z.atI i).x (v (t.e i) j,v (t.e i) (j+1))‖ ≤ H
      rwa [Erdos104.H.TwoAux.vertex_pt hi (L.diff j)]
  apply (I.compact h).isClosed.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨H,hH⟩ := t.loc
  have hd := lt_min one_pos (half_pos he)
  obtain ⟨i,hi,hj,hk,hl⟩ := (t.mem.and (hH.and ((paid_marks hs.fine z H (fun _ => _)
    (fun _ => half_pos hd)).and (Metric.tendsto_nhds.mp ht _ (half_pos he))))).exists
  have hb := (le_abs_self _).trans (hk _ (Finset.mem_filter.mpr ⟨hi,hj⟩))
  have hx := hb.trans_lt (half_lt_self hd)
  have hu : Metric.infDist (h.tag (parent i) (t.e i)) (loci h) < ε/2 := by
    exact ((min_lt_iff.mp hx).resolve_left (not_lt.mpr (min_le_left _ _))).trans_le (min_le_right _ _)
  obtain ⟨p,hp,hq⟩ := (Metric.infDist_lt_iff (exists_loc h)).mp hu
  exact ⟨_,hp,by linarith [dist_triangle_left (fun j => h.val (t.lines j)) p (h.tag (parent i) (t.e i))]⟩

theorem on_locus (ht : 0 < τ) (hs : Sane h z) {l : Line z} (hl : l.Active) :
    ∃ x ∈ loci h, x l.role = h.val l := by
  obtain ⟨t,ha,_⟩ := along_any ht hs.eq hl 0 one_pos
  exact ⟨_,marked hs t,ha.data.2.2 h⟩

theorem covers (ht : 0 < τ) (hs : Sane h z) (j : R) (x : Vec ι) (hx : h.Supp z j x) :
    ∃ y ∈ loci h, y j = x := by
  apply ((I.compact h).image (continuous_apply j)).isClosed.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨l,ha,hj,_,hv⟩ := (hx.choose_spec ε he).witness
  obtain ⟨y,hy,hy'⟩ := on_locus ht hs ha
  rw [hj] at hy'
  exact ⟨_,⟨y,hy,hy'⟩,by rwa [dist_comm]⟩

lemma distinct (hh : EquippedLab h C) {x y : Vec ι} {i j : R} (hx : h.Supp z i x)
    (hy : h.Supp z j y) (hne : i ≠ j) : x h.m ≠ y h.m := by
  intro he
  have hs := Lab.gap hh hx hy hne
  rw [he,sub_self,abs_zero,mul_zero] at hs; exact one_pos.not_ge hs

theorem pencils (ht : 0 < τ) (hs : Sane h z) : Pencils h.m h.o (loci h) := by
  refine ⟨exists_loc h,fun _ hx i j => distinct hs.eq (hs.thick _ hx i) (hs.thick _ hx j),
    fun _ hx j => (Lab.pole hs.eq (hs.thick _ hx j)).1,fun _ hx => I.col hx,hs.ruled,?_⟩
  intro u hu
  apply hs.full; intro j x hx
  obtain ⟨y,hy,rfl⟩ := covers ht hs j x hx
  exact hu _ hy j

theorem sane (ht : 0 < τ) (Y : Pulse a τ) : ∃ (ι : Type) (_ : Fintype ι) (Y : Pulse a τ)
    (h : Lab Y ι) (C : Pay) (F : ℕ → System) (z : Lens Y C F), Sane h z := by
  obtain ⟨_,⟨ι,inst,Y,h,C,F,z,rfl,hh,hf⟩,hm⟩ := highest ht Y
  obtain ⟨w⟩ := P.crop z
  let h' := h.pass hh w
  let obs (jk : ι × ι) : Pay := partner w.pulse (h'.h jk.1) (h'.h jk.2)
  obtain ⟨D,hh',hs,hp,_,_,hc,_⟩ := G.save hh w (f := obs) (p := Empty.elim) (q := Empty.elim)
    (r := Empty.elim) (v := fun _ : Unit => cost h') (m := Empty.elim)
    (fun jk => partner_bound _ (h'.ok jk.1).bound (h'.ok jk.2).bound) nofun nofun (fun _ => low h') nofun
  obtain ⟨u⟩ := focus hh'.bank (self_target w.pulse)
  refine ⟨_,_,_,_,_,_,u,hm,hs.full hf u,hh',?_,hc (),fun x hx j => hs u _ _ (slots hh w hx j),
    ruled (tight hh w) fun x hx i j => distinct hh (slots hh w hx i) (slots hh w hx j)⟩
  choose g hg using hp
  exact ⟨fun i j => g (i,j),fun i j => hg (i,j)⟩

lemma col_dot {m : ι} {x : TrioV ι} (hc : Col m x) (u : Vec ι) :
    L.rel (fun i => x i m) (fun i => u ⬝ᵥ x i) = 0 := by
  have he : (x 1 m-x 2 m) • x 0 + (x 2 m-x 0 m) • x 1 + (x 0 m-x 1 m) • x 2 = 0 :=
    funext fun i => hc i
  simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul,dotProduct_zero,L.rel] using
    congrArg (u ⬝ᵥ ·) he

lemma strong (ht : 0 < τ) (hs : Sane h z) : N.Strong h z := by
  intro i u hu
  have hp := pencils ht hs
  apply hp.span
  intro x hx j
  by_cases hi : j = i
  · subst i
    have he := col_dot (hp.col x hx) u
    have ha : ∀ k, k ≠ j → u ⬝ᵥ x k = 0 := fun k hk => hu _ _ hk (hs.thick x hx k)
    have hb : ∀ i k, i ≠ k → x i h.m - x k h.m ≠ 0 := fun _ _ h => sub_ne_zero.mpr (hp.sep x hx _ _ h)
    fin_cases j
    · simpa [L.rel,ha 1 (by decide),ha 2 (by decide),hb 1 2 (by decide)] using he
    · simpa [L.rel,ha 0 (by decide),ha 2 (by decide),hb 2 0 (by decide)] using he
    · simpa [L.rel,ha 0 (by decide),ha 1 (by decide),hb 0 1 (by decide)] using he
  exact hu _ _ hi (hs.thick x hx j)
end Erdos104.I
