import Submission.E101.Camera.BreadthCoordinates
import Submission.E101.Camera.BreadthExit
import Submission.E101.Camera.BreadthChart

/-! # A field-weld handoff in the concrete `Camera.Law` API

Postcompose the public embedding with the *one old lab camera*. The new
real camera is this restriction on scalar extension, not an independently
refitted projection. Honest `PGL` versions are obtained on an invariant
conull set; the base factor only intertwines shifts a.e. -/
namespace E101.Camera.Breadth
open Process Periods Stationary MeasureTheory Module Submodule Function Matrix
open scoped Classical
noncomputable section
variable {k : Subfield ℝ} {m r : ℕ}

def restrictDisplay (F : Display k m) (e : V k r →ₗ[k] V k m) (q : Flag → V k r) : Display k r :=
  ⟨q,fun j => F.synth (e (Pi.single j 1))⟩

theorem restrict_synth (F : Display k m) (e : V k r →ₗ[k] V k m) (q : Flag → V k r) :
    (restrictDisplay F e q).synth = F.synth.comp e := by
  apply (Pi.basisFun k (Fin r)).ext; intro j
  simp only [restrictDisplay,Display.synth,Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul,LinearMap.comp_apply]

private theorem range_span {q : Flag → V k r} {x : Code} :
    rowSpan q x.live Finset.univ = span k (q '' {i | x.live i.1 = true}) := by
  unfold rowSpan; congr 1; ext v; constructor
  · rintro ⟨p,hp,a,_,rfl⟩; exact ⟨(p,a),hp,rfl⟩
  · rintro ⟨⟨p,a⟩,hp,rfl⟩; exact ⟨p,hp,a,Finset.mem_univ _,rfl⟩

private theorem Geometry.all_span {F : Display k m} {x : Code} (h : Geometry x F) : span k (Set.range F.q) = ⊤ :=
  top_unique (h.spans ▸ span_mono (Set.image_subset_range ..))

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
variable [Countable k] (L : Law k μ gap X m) (C : Cut μ gap X) {N : Model k r C.law gap C.Y}
variable (H : Coordinates (C.model (ofChart L)) N)

private abbrev display (z : C.Base) := restrictDisplay (L.view (C.π z)) (H.into z) (N.q z)

private theorem geom : ∀ᵐ z ∂C.law, Geometry (C.Y z) (display L C H z) := by
  have old : ∀ᵐ z ∂C.law, Geometry (X (C.π z)) (L.view (C.π z)) := C.projection.quasiMeasurePreserving.tendsto_ae L.geometry
  filter_upwards [old,C.sub,H.read,H.faithful,H.full,H.blank,N.drawing.valid] with z h ⟨b,eqn⟩ read ⟨inj,_⟩ full blank v
  have back (i : Flag) (hi : (C.Y z).live i.1 = true) : H.into z (N.q z i) = (L.view (C.π z)).q i := read i hi
  have live {p : Cell} (hp : (C.Y z).live p = true) := Code.mask_live_iff.mp (eqn ▸ hp)
  refine ⟨by rw [display,restrict_synth]; exact h.faithful.comp inj,blank,fun i hi => ?_,fun {i j} he => ?_,
    fun {i j} hi hj c he => ?_,fun p hp a b' d hab had hbd => ?_,?_⟩
  · obtain ⟨t,ht,he⟩ := h.sees i (live hi).2
    rw [Display.camera_public] at he ⊢; refine ⟨t,ht,?_⟩
    change (restrictDisplay _ _ _).synth (N.q z i) = _; rw [restrict_synth,LinearMap.comp_apply,back i hi,he,eqn]; rfl
  · obtain ⟨hi,hj,_,_⟩ := v.same_data he; change N.q z i = N.q z j; apply inj; rw [back i hi,back j hj]
    rw [eqn,Code.mask_same_of_keep (live hi).1 (live hj).1] at he; exact h.named he
  · rw [eqn,Code.mask_same_of_keep (live hi).1 (live hj).1]; apply h.distinct (live hi).2 (live hj).2 c
    rw [← back i hi,← back j hj,show N.q z i = c • N.q z j from he,map_smul]
  · obtain ⟨u,w,e⟩ := h.pencil p (live hp).2 a b' d hab had hbd
    refine ⟨u,w,inj ?_⟩; change H.into z (N.q z _) = H.into z (_ • N.q z _ + _ • N.q z _)
    rw [map_add,map_smul,map_smul,back _ hp,back _ hp,back _ hp,e]
  · change span k ((N.q z) '' {i | (C.Y z).live i.1 = true}) = ⊤; rw [← range_span]; exact full

private def rawLift (g : Cell) (z : C.Base) := glEquiv.symm (N.move g z)

private theorem moves (g : Cell) : ∀ᵐ z ∂C.law, ∃ t > (0:ℝ),
    Match (display L C H z) (display L C H (g +ᵥ z)) g (rawLift C (N := N) g z) t := by
  have old := C.projection.quasiMeasurePreserving.tendsto_ae L.motion
  filter_upwards [old,H.conjugate g,C.equivariant g,N.transport g] with z h he eqn hq
  obtain ⟨t,ht,move⟩ := h g
  have tr (v : V k r) : (rawLift C (N := N) g z) • v = N.move g z v := by rw [← gl_apply,rawLift,glEquiv.apply_symm_apply]
  exact ⟨t,ht,fun u => by
    change (restrictDisplay _ _ _).synth (_ • u) = t • shearAt g ((restrictDisplay _ _ _).synth u)
    rw [restrict_synth,restrict_synth,LinearMap.comp_apply,LinearMap.comp_apply,tr,he,eqn]
    exact move.camera _,fun i => by change RayEq (N.q _ _) (_ • N.q _ _); rw [tr]; exact hq i⟩

/-- The concrete law is constructed over the unchanged extension with its
original named rays in the image subspace of the embedding. -/
theorem law_on_cut : ∃ K : Law k C.law gap C.Y r, (∀ z, (K.view z).q = N.q z) ∧ ∀ z,
    (K.view z).synth = (L.view (C.π z)).synth.comp (H.into z) := by
  let F := display L C H
  have mc (j : Fin r) : Measurable fun z => (F z).col j := by
    have hv : Measurable (fun z => H.into z (Pi.single j 1)) := (measurable_from_top (f := fun e : V k r →ₗ[k] V k m => e (Pi.single j 1))).comp H.meas
    change Measurable fun z => (L.view (C.π z)).synth (H.into z (Pi.single j 1))
    simp only [Display.synth,Fintype.linearCombination_apply]; exact Finset.measurable_sum _ fun i _ =>
      (((measurable_subtype_coe : Measurable ((↑) : k → ℝ)).comp ((measurable_pi_apply i).comp hv)).smul ((L.measurable_col i).comp C.projection.measurable))
  obtain ⟨s,ms,full,inv,ok⟩ := Bundle.exists_invariant_good N.drawing.erg ((geom L C H).and (ae_all_iff.mpr (moves L C H)))
  let U g z := if z ∈ s then rawLift C (N := N) g z else 1
  have path (g : Cell) (z) (hz : z ∈ s) : ∃ t > (0:ℝ), Match (F z) (F (g +ᵥ z)) g (U g z) t := by
    rw [show U g z = _ from if_pos hz]; exact (ok z hz).2 g
  let K : Law k C.law gap C.Y r := {
    view := F, measurable_q := N.read, measurable_col := mc, lift := U
    measurable_lift := fun g => by
      let : MeasurableSpace (GLab k r) := ⊤
      exact ((measurable_from_top (f := (glEquiv (k := k) (m := r)).symm)).comp (N.measurable_move g)).ite ms measurable_const
    zero := fun z => by
      by_cases hz : z ∈ s
      · obtain ⟨t,_,h⟩ := path 0 z hz; rw [zero_vadd] at h
        exact h.unique (Match.id _) (ok z hz).1.faithful (ok z hz).1.faithful (Geometry.all_span (ok z hz).1)
      · simp [U,hz]
    add := fun g h z => by
      by_cases hz : z ∈ s
      · obtain ⟨_,_,both⟩ := path (g+h) z hz
        obtain ⟨_,_,fst⟩ := path h z hz; obtain ⟨_,_,snd⟩ := path g _ ((inv h z).2 hz)
        have comp := snd.comp fst; rw [← add_vadd] at comp
        exact (both.unique comp (ok z hz).1.faithful (ok _ ((inv (g+h) z).2 hz)).1.faithful (Geometry.all_span (ok z hz).1)).trans (map_mul ..)
      · simp [U,hz,mt (inv h z).1 hz]
    drawing := N.drawing, geometry := geom L C H, motion := full.mono fun z hz g => path g z hz }
  exact ⟨K,fun _ => rfl,fun z => restrict_synth ..⟩

/-- Concrete weld API: a new `Camera.Law` of its actual deterministic rank,
with the full moving-strip bound. Or the stationary one-port hyperplane
and unbounded special tables. -/
theorem chart_broad_or_exit [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] (hg : 0 < gap) :
    ∃ (B : Cut μ gap X) (d : ℕ), 2 ≤ d ∧ ((∃ K : Law k B.law gap B.Y d, Broad (ofChart K) (d-1) ∧
      ∃ e : B.Base → V k d →ₗ[k] V k m, @Measurable _ _ _ ⊤ e ∧ (∀ z, (K.view z).synth = (L.view (B.π z)).synth.comp (e z)) ∧
      ∀ᵐ z ∂B.law, Injective (e z) ∧ ∀ i : Flag, (B.Y z).live i.1 = true → e z ((K.view z).q i) = (L.view (B.π z)).q i) ∨
      (Nonempty (Hyper (B.model (ofChart L)) d) ∧ Tables (B.model (ofChart L)) d)) := by
  obtain ⟨B,d,hd,hr,broad | ⟨A,H,tables⟩⟩ := broad_or_exit (ofChart L) hg
  · obtain ⟨N,⟨H⟩⟩ := rechart (B.model (ofChart L)) hr
    obtain ⟨K,q,synth⟩ := law_on_cut L B H
    have h := H.broad broad
    have eqn : (ofChart K).q = N.q := funext q
    refine ⟨B,d,hd,Or.inl ⟨K,?_,H.into,H.meas,synth,(H.faithful.and H.read).mono fun z ⟨inj,read⟩ => ⟨inj.1,fun i hi => by rw [q z]; exact read i hi⟩⟩⟩
    simpa only [Broad,Heavy,Witness,eqn] using h
  · exact ⟨B.comp A,d,hd,Or.inr ⟨H,tables⟩⟩

end
end E101.Camera.Breadth
