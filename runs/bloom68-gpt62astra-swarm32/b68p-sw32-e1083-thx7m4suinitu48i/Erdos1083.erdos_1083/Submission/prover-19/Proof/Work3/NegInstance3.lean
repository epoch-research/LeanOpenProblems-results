import Submission.Proof.Work3.ZoneGates
import Submission.Proof.Work3.FoldedForest

/-! # Recuttable original-mask witness and ordinary endpoint scenes for `.neg`

`Native` is the physical label chart on the *original* graph. Its opposite-endpoint
polynomial tests are exact on all pairs in the full parent product, not only on the
selected mask. A nonpositive-chamber witness needs only supply a compatible joint-chart
point on each selected eligible edge. Every wall of that chart is again a `Witness`;
the actual exception sets go to independently priceable `Safe` endpoint supports. -/

noncomputable section
namespace Erdos1083.NegInstance3
open PolarForest32 PolarClaims5 FoldedForest RealRank RQE ZoneGates ZoneChart MvPolynomial Set

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Fmt {σ : Type*} := @HasFormat σ ℝ _ (RingHom.id ℝ)

variable {a b nx ny j d : ℕ} {F : Family a b}

/-- Actual endpoint coordinates, their native degree-two tests, and the complete-rectangle
price on original selected edges. Independent of ancestor test equations and any witness. -/
structure Native (F : Family a b) (i : F.ι) (nx ny : ℕ) where
  x : F.Left i → Point nx
  y : F.Right i → Point ny
  px : F.Right i → Poly nx
  py : F.Left i → Poly ny
  dx : ∀ v ∈ F.Y i, (px v).totalDegree ≤ 2
  dy : ∀ u ∈ F.X i, (py u).totalDegree ≤ 2
  xexact : ∀ u ∈ F.X i, ∀ v ∈ F.Y i, eval (x u) (px v) = 0 ↔ (u,v) ∈ F.flags i
  yexact : ∀ u ∈ F.X i, ∀ v ∈ F.Y i, eval (y v) (py u) = 0 ↔ (u,v) ∈ F.flags i
  rectangle : ∀ T ⊆ F.flags i, (∀ e ∈ T, ∀ e' ∈ T, (e.1,e'.2) ∈ F.flags i) → T.card ≤ 2*(F.R i)^(a+b-1)

/-- The two permanent scheduling regimes `h,j ≤ H`, or `h≤H+1, j≤H−1`, on
bounded real semialgebraic supports. All flag incidence tests remain those of `M`. -/
def Safe (F : Family a b) (nx ny : ℕ) : Mask F := fun d i E =>
  ∃ (M : Native F i nx ny) (Sx : Set (Point nx)) (Sy : Set (Point ny)),
    Fmt Sx d ∧ Fmt Sy d ∧ dim Sx ≤ a+b ∧ dim Sy ≤ a+b-1 ∧ (dim Sx ≤ a+b-1 ∨ dim Sy ≤ a+b-2) ∧
    ∀ e ∈ E, M.x e.1 ∈ Sx ∧ M.y e.2 ∈ Sy

/-- Independent base endpoint supports are allowed; for Witt graph coordinates both may
be `univ`. The class contains the actual bounded-degree readouts on the chosen plane.
The full scalar flag test need not be inferred from unrelated pairs of witnesses. -/
structure Atlas (F : Family a b) (i : F.ι) (nx ny d : ℕ) where
  native : Native F i nx ny
  κ : ChartKey a
  rx : Readout (Fin nx) a (b-a)
  ry : Readout (Fin ny) a (b-a)
  degX : ∀ j, (rx.slots j).totalDegree ≤ 2
  degY : ∀ j, (ry.slots j).totalDegree ≤ 2
  X : Set (Point nx)
  Y : Set (Point ny)
  fmtX : Fmt X d
  fmtY : Fmt Y d
  normX : rx.NormalOn (B := b) X
  normY : ry.NormalOn (B := b) Y
  dimX : dim X ≤ a+b
  dimY : dim Y ≤ a+b-1

theorem fmt_mono {σ : Type*} {S : Set (σ → ℝ)} {d D : ℕ} (h : Fmt S d) (hle : d ≤ D) : Fmt S D := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T,hT.card_le.trans hle,fun q hq => (hT.degree_le _ hq).trans hle,hT.controls⟩

theorem fmt_inter_eq {σ : Type*} {S : Set (σ → ℝ)} {d D : ℕ} (h : Fmt S d)
    (p : MvPolynomial σ ℝ) (hd : p.totalDegree ≤ D) : Fmt (S ∩ {x | eval x p=0}) (max (d+1) D) := by
  classical
  obtain ⟨T,hT⟩ := h
  refine ⟨insert p T,(Finset.card_insert_le ..).trans (by have := hT.card_le; omega),?_,?_⟩
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hd.trans (le_max_right ..)
    · exact (hT.degree_le _ hr).trans (by omega)
  · intro x y hxy
    have hs := hT.controls x y fun r hr => hxy _ (Finset.mem_insert_of_mem hr)
    have hp := hxy _ (Finset.mem_insert_self p _)
    simp only [eval₂_id] at hp
    refine and_congr hs ?_
    change eval x p = 0 ↔ eval y p = 0
    rw [← (sign_eq_zero_iff (a := eval x p)),hp,sign_eq_zero_iff]

/-- Increasing an atlas format does not change a single input value. -/
def Atlas.weaken {i : F.ι} {d' : ℕ} (M : Atlas F i nx ny d) (h : d ≤ d') : Atlas F i nx ny d' :=
  { M with fmtX := fmt_mono M.fmtX h, fmtY := fmt_mono M.fmtY h }

variable {i : F.ι}

/-- All stored witnesses belong to one fixed chart and to *both* actual current guarded
traces. A wall restriction replaces only W, not either readout, not the labels, and not
any selected witness. -/
structure Witness (ha : 2 ≤ a) (hab : a ≤ b) (i : F.ι) (nx ny d : ℕ) (E : Finset (F.Pair i)) where
  atlas : Atlas F i nx ny d
  W : Set (Point (a+b-1))
  fmtW : Fmt W d
  w : F.Pair i → Point (a+b-1)
  red_mem : ∀ e ∈ E, w e ∈ fiberSet (red ha hab atlas.κ atlas.rx atlas.X W) (atlas.native.x e.1)
  blue_mem : ∀ e ∈ E, w e ∈ fiberSet (blue ha hab atlas.κ atlas.ry atlas.Y W) (atlas.native.y e.2)

variable {ha : 2 ≤ a} {hab : a ≤ b} {E : Finset (F.Pair i)}

abbrev SceneMask (F : Family a b) (ha : 2 ≤ a) (hab : a ≤ b) (nx ny h : ℕ) : Mask F :=
  fun d i E => ∃ s : Witness ha hab i nx ny d E, (active s.W).card ≤ h

def Witness.Sx (s : Witness ha hab i nx ny d E) := red ha hab s.atlas.κ s.atlas.rx s.atlas.X s.W
def Witness.Sy (s : Witness ha hab i nx ny d E) := blue ha hab s.atlas.κ s.atlas.ry s.atlas.Y s.W

theorem Witness.ends (s : Witness ha hab i nx ny d E) {e : F.Pair i} (he : e ∈ E) :
    s.atlas.native.x e.1 ∈ s.atlas.X ∧ s.atlas.native.y e.2 ∈ s.atlas.Y ∧ s.w e ∈ s.W :=
  ⟨(s.red_mem e he).1,(s.blue_mem e he).1,(s.red_mem e he).2.1⟩

/-- Uniform low-relation/high-endpoint data, with one budget per format and dimension tuple.
The two coordinate types may be different. -/
theorem uniform_gates (ha : 2 ≤ a) (hab : a ≤ b) (nx ny d : ℕ) :
    ∃ D : ℕ, ∀ (F : Family a b) (i : F.ι) (E : Finset (F.Pair i)) (s : Witness ha hab i nx ny d E),
      GateData s.Sx (gate (a+b-1) (dim s.W) (b-1)) (a+b-1) D ∧
      GateData s.Sy (gate (a+b-1) (dim s.W) (a-1)) (a+b-2) D := by
  obtain ⟨Dx,X⟩ := uniform_chart (ι := Fin nx) ha hab d d 2
  obtain ⟨Dy,Y⟩ := uniform_chart (ι := Fin ny) ha hab d d 2
  refine ⟨max Dx Dy, fun F i E s => ?_⟩
  have hr := (X s.atlas.κ s.atlas.rx s.atlas.degX s.atlas.X s.atlas.fmtX s.atlas.normX s.W s.fmtW).2
  have hb := (Y s.atlas.κ s.atlas.ry s.atlas.degY s.atlas.Y s.atlas.fmtY s.atlas.normY s.W s.fmtW).1
  exact ⟨⟨hr.high_dim,hr.high_dict.mono_budget (le_max_left ..),fun _ => (hr.trace_dict _).mono_budget
    (le_max_left ..)⟩,⟨hb.high_dim,hb.high_dict.mono_budget (le_max_right ..),fun _ =>
    (hb.trace_dict _).mono_budget (le_max_right ..)⟩⟩

/-- Any subset of the high-red filter is carried by one affordable-shape endpoint scene. -/
theorem Witness.safe_highX (s : Witness ha hab i nx ny d E) {D t : ℕ}
    (h : GateData s.Sx t (a+b-1) D) {T : Finset (F.Pair i)} (hT : T ⊆ E)
    (hr : ∀ e ∈ T, s.atlas.native.x e.1 ∈ rankMask s.Sx t) : Safe F nx ny (max d D) i T :=
  ⟨s.atlas.native,_,s.atlas.Y,fmt_mono h.high_format (le_max_right ..),fmt_mono s.atlas.fmtY (le_max_left ..),
    h.high_dim.trans (Nat.sub_le ..),s.atlas.dimY,Or.inl h.high_dim,fun e he => ⟨hr e he,(s.ends (hT he)).2.1⟩⟩

theorem Witness.safe_highY (s : Witness ha hab i nx ny d E) {D t : ℕ}
    (h : GateData s.Sy t (a+b-2) D) {T : Finset (F.Pair i)} (hT : T ⊆ E)
    (hr : ∀ e ∈ T, s.atlas.native.y e.2 ∈ rankMask s.Sy t) : Safe F nx ny (max d D) i T :=
  ⟨s.atlas.native,s.atlas.X,_,fmt_mono s.atlas.fmtX (le_max_left ..),fmt_mono h.high_format (le_max_right ..),
    s.atlas.dimX,h.high_dim.trans (by omega),Or.inr h.high_dim,fun e he => ⟨(s.ends (hT he)).1,hr e he⟩⟩

/-- A native ambient wall successor on a submask, using the *same* witness assignments. -/
def Witness.wall (s : Witness ha hab i nx ny d E) {D : ℕ} (p : Poly (a+b-1)) (hd : p.totalDegree ≤ D)
    (T : Finset (F.Pair i)) (hT : T ⊆ E) (ht : ∀ e∈T, eval (s.w e) p = 0) :
    Witness ha hab i nx ny (max (d+1) D) T where
  atlas := s.atlas.weaken (by omega)
  W := s.W ∩ {w | eval w p = 0}
  fmtW := fmt_inter_eq s.fmtW p hd
  w := s.w
  red_mem e he :=
    let H := s.red_mem e (hT he)
    ⟨H.1,⟨H.2.1,ht e he⟩,H.2.2⟩
  blue_mem e he :=
    let H := s.blue_mem e (hT he)
    ⟨H.1,⟨H.2.1,ht e he⟩,H.2.2⟩

/-- Any actual assignment gives nonempty rank-zero fiber (also if the witness slots are empty). -/
theorem zero_high {ι σ : Type*} {S : Set (ι ⊕ σ → ℝ)} {u : ι → ℝ} {v : σ → ℝ}
    (hv : v ∈ fiberSet S u) : u ∈ rankMask S 0 := by
  let e : Fin 0 ↪ σ := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  use e
  let T := project e (fiberSet S u)
  have he : T = univ := by
    apply eq_univ_of_forall
    intro z
    exact ⟨v,hv,Subsingleton.elim _ _⟩
  change (interior T).Nonempty
  rw [he,interior_univ]; exact univ_nonempty

/-- At witness dimension below `b` (in particular at rank zero), the whole assigned
mask has blue endpoints in a single low-dimensional bounded-format support. No grid
or false assumption of completeness of a witness rectangle is necessary. -/
theorem uniform_small_blue (ha : 2 ≤ a) (hab : a ≤ b) (nx ny d : ℕ) :
    ∃ d', ∀ (F : Family a b) (i : F.ι) (E : Finset (F.Pair i)) (s : Witness ha hab i nx ny d E),
      dim s.W < b → Safe F nx ny d' i E := by
  let H := a+b-1
  let n := d+d+2*(2+4)+1
  obtain ⟨D,run⟩ := SliceRank.uniform_rankMask (Fin ny) (Fin H) n
  refine ⟨max d D, fun F i E s hs => ?_⟩
  have hfmt : Fmt s.Sy n := guarded_format s.atlas.fmtY s.fmtW _ (blueWallSubst_degree ha hab _ _ s.atlas.degY)
  have hw : SliceRank.witnesses s.Sy ⊆ s.W := fun _ ⟨_,hq⟩ => hq.2.1
  have cap := run s.Sy hfmt s.W hw (a-1) (fun w _ => blue_fiber ha hab _ _ s.atlas.normY s.W w) 0
  have hdim : dim (rankMask s.Sy 0) ≤ a+b-2 := cap.1.trans (by omega)
  have hform : Fmt (rankMask s.Sy 0) D := by
    apply (hasFormat_iff_boundedDict (K := ℝ)).mpr
    have h := cap.2.embedding (Function.Embedding.refl _)
    change BoundedDict ℝ (id '' rankMask s.Sy 0) D D at h
    simpa only [image_id] using h
  exact ⟨s.atlas.native,s.atlas.X,_,fmt_mono s.atlas.fmtX (le_max_left ..), fmt_mono hform (le_max_right ..),
    s.atlas.dimX,hdim.trans (by omega), Or.inr hdim,fun e he => ⟨(s.ends he).1,zero_high (s.blue_mem e he)⟩⟩

end Erdos1083.NegInstance3
