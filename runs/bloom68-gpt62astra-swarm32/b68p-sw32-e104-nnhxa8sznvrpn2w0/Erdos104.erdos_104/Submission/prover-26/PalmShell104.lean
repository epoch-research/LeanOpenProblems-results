import Submission.PalmPrecision104
import Submission.OrbitShell104

/-! # From a retained Palm site to the shell on the same physical rank clocks

`ae_facts` gathers the existing trace, rate and all-precision theorems before choosing
any physical permutation or naming of circles. On a chosen sample `Facts.join` constructs
`OrbitShell.Decor`; `Joined.hreg` and `Joined.hrec` have the shell consumer types. The
buffer used at a prescribed regular origin is `T/δ`. Recurrence uses an origin-specific
buffer, never an assumed uniform one. All marks and counts are on the original clock.
-/

namespace Erdos104.PalmShell
open ParallelDrift RawRank OrbitWindow PalmTrace OrbitShell MeasureTheory Filter Topology

/-- Successor names plus co-site distinctness upgrade token injectivity to *site*
injectivity, including across time zero. Distinct orbits may still have the same name. -/
theorem clock_site_injective {d : Raw} {e : Equiv.Perm (Live d)} (hf : NoCycles e)
    {ι : Type*} (name : Live d → ι) (hstep : ∀ t, name (e t) = name t)
    (hroles : ∀ p (hp : p ∈ d.active), Function.Injective (fun j : Fin 3 => name ⟨(p,j),hp⟩))
    (i : Orbit e) : Function.Injective (fun k => (clock e i k).val.1) := by
  have hp : Function.Periodic (fun k : ℤ => name (clock e i k)) 1 := by
    intro k; simpa only [clock_succ] using hstep (clock e i k)
  have hn (k : ℤ) : name (clock e i k) = name i.out := by
    simpa [clock] using hp.int_mul_eq k
  have unique {x y : Live d} (hxy : x.val.1 = y.val.1) (hx : name x = name y) : x = y := by
    rcases x with ⟨⟨p,j⟩,hp⟩; rcases y with ⟨⟨q,l⟩,hq⟩
    change p = q at hxy; subst q
    have he : j = l := hroles p hp hx
    subst l; rfl
  intro k l h
  exact clock_injective e hf i (unique h ((hn k).trans (hn l).symm))

/-- Use the raw positive-cycle exclusion without assuming acyclicity a second time. -/
theorem noCycles_of_raw {d : Raw} {e : Equiv.Perm (Live d)} (he : MatchesRaw d e)
    (hn : ∀ t, t.1 ∈ d.active → ∀ n : ℕ, 0 < n → d.step^[n] t ≠ t) : NoCycles e := by
  have h : Function.Semiconj Subtype.val e d.step := he
  intro t n hn' heq
  exact hn t.val t.property n hn' ((h.iterate_right n t).symm.trans (congrArg Subtype.val heq))

/-- Exact change from the shell coordinate dot to the cut's normalized dot. -/
theorem abs_dot_direction (u v : ℝ × ℝ) :
    |RadiusGeom.dot (direction u) (direction v)| = RankParallel.cosAbs u v := by
  have eq (x y : RadiusGeom.Plane) : RadiusGeom.dot x y = inner ℝ x y := by
    simp [RadiusGeom.dot, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [eq]; exact RankParallel.direction_toPlane u v

/-- A budget for the *same* angle used by the cut; no further cut or scaling. -/
noncomputable def budget {N : ℕ} (hN : 2 ≤ N) : RadiusGeom.Budget (1 - 1/(N:ℝ)) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 0 < (N : ℝ) := zero_lt_one.trans_le hn
  exact RadiusGeom.budget (sub_nonneg.mpr ((div_le_one hp).mpr hn)) (sub_lt_self _ (one_div_pos.mpr hp))

theorem minSpeed_pos {N : ℕ} (hN : 2 ≤ N) : 0 < 1/(N:ℝ)^2 := by
  have : 0 < N := by omega
  positivity

/-- The original (unclipped) positive threshold of a finite-law core is at most one. -/
theorem threshold_le_one {α : Type*} [MeasurableSpace α] {π : Measure α} [IsFiniteMeasure π]
    {E : α ≃ᵐ α} {U : Set α} {r : α → α} (C : MarkClock.Core π E U r) : C.threshold ≤ 1 := by
  have hle : C.marked.indicator (1 : α → ℝ) ≤ᵐ[π] (fun _ => (1:ℝ)) := by
    apply ae_of_all; intro x; by_cases hx : x ∈ C.marked <;> simp [hx]
  have hc := condExp_mono (m := MeasurableSpace.invariants E)
    ((integrable_const (1:ℝ)).indicator C.marked_meas) (integrable_const (1:ℝ)) hle
  rw [condExp_const (MeasurableSpace.invariants_le E)] at hc
  have hm : π C.marked ≠ 0 := fun h => C.marked_pos.ne' (by simp [measureReal_def,h])
  obtain ⟨x,hx,hf,hu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (ae_restrict_of_ae (C.frequency_lower.and hc))
  rw [C.marked_def] at hx
  exact (hf hx.2.1).trans hu

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → Raw} {τ : Cell → Ω → Ω}
    {π : Measure (Ω × Fin 3)} {E : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)} {B : Set Ω}
    {φ : Fin 2 → Ω × Fin 3 → ℝ} {ω : Ω} {N : ℕ}

/-- Actual retained sites on this sample, not just the sites passing the original cut. -/
def sites (C : MarkClock.Core π E (Prod.fst ⁻¹' B) SiteCore.rot) (τ : Cell → Ω → Ω) (ω : Ω) : Set Cell :=
  {p | τ p ω ∈ SiteCore.survivors C}

/-- Deterministic facts on one sample, for one permutation of its original active tokens.
`precision` is the literal kept-orbit conclusion of `ae_kept_regular_all`. -/
structure Facts (D : Ω → Raw) (τ : Cell → Ω → Ω) (ω : Ω) (e : Equiv.Perm (Live (D ω)))
    (φ : Fin 2 → Ω × Fin 3 → ℝ) (C : MarkClock.Core π E (Prod.fst ⁻¹' B) SiteCore.rot) (N : ℕ) : Prop where
  matched : MatchesRaw (D ω) e
  rebase : ∀ p, Rebase (D (τ p ω)) (D ω) p
  cut : ∀ p ∈ sites C τ ω, RankParallel.Cut N (fun j => (D (τ p ω)).rate (0,j))
  trace : Trace e E.toEquiv (rootAt τ ω) φ
  drift_rate : ∀ t : Live (D ω), Drifts ((D ω).future t.val) t.val.1 (slopes π E φ (rootAt τ ω t)) ∧
    (D ω).rate t.val = slopes π E φ (rootAt τ ω t)
  precision : ∀ i : Orbit e, rootAt τ ω i.out ∈ C.kept → ∀ a : ℤ,
    let u := rootAt τ ω (clock e i a)
    let v := (D ω).rate i.out.val
    let fr := MarkClock.slope π E (C.marked.indicator 1) (rootAt τ ω i.out)
    let P := markedTime e (rootAt τ ω) C.marked i
    (∀ l ∈ ({atTop,atBot} : Set (Filter ℤ)), Tendsto (fun n : ℤ => (countFrom P a n : ℝ) / (n:ℝ)) l (𝓝 fr)) ∧
    ∀ δ : ℝ, 0 < δ → (∃ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) δ T) ∧
      ∀ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) δ T →
        ‖direction v‖ = 1 ∧ 1/(N:ℝ)^2 ≤ scaledSpeed N v ∧ scaledSpeed N v ≤ 1 ∧ C.threshold ≤ fr ∧
        RegularAt (fun k => pos N (clock e i k)) P a (direction v) (scaledSpeed N v) fr δ ((T:ℝ)/δ)

/-- The sample is fixed before choosing `e`, the names, the test accuracy or the clock time. -/
theorem ae_facts [IsFiniteMeasure π] (C : MarkClock.Core π E (Prod.fst ⁻¹' B) SiteCore.rot)
    (hN : 2 ≤ N) (hB : ∀ x ∈ B, RankParallel.Cut N (fun j => (D x).rate (0,j)))
    (hE : MeasurePreserving E π π) (hi : ∀ j, Integrable (φ j) π)
    (hπ : ae π = ae (DiscretePalm.palm μ (fun _ : Fin 3 => {x | 0 ∈ (D x).active})))
    (hA : MeasurableSet {x | 0 ∈ (D x).active}) (hτ : ∀ p, MeasurePreserving (τ p) μ μ)
    (hr : ∀ p, ∀ᵐ x ∂μ, Rebase (D (τ p x)) (D x) p)
    (htr : ∀ᵐ x ∂μ, ∀ e : Equiv.Perm (Live (D x)), MatchesRaw (D x) e → Trace e E.toEquiv (rootAt τ x) φ) :
    ∀ᵐ x ∂μ, ∀ e : Equiv.Perm (Live (D x)), MatchesRaw (D x) e → Facts D τ x e φ C N := by
  have hp := ae_kept_regular_all C hN (fun u hu => hB u.1 hu) hE hi hπ hA hτ hr htr
  have hd := ae_drifts_rate_of_trace hE hi hπ hA hτ hr htr
  filter_upwards [hp,hd,ae_all_iff.mpr hr,htr] with x hprec hdr hcov ht e he
  exact ⟨he,hcov,fun p hp => hB (τ p x) hp.1,ht e he,hdr e he,hprec e he⟩

variable {e : Equiv.Perm (Live (D ω))} {C : MarkClock.Core π E (Prod.fst ⁻¹' B) SiteCore.rot}

/-- The root occupancy and the raw-cost envelope required by area control at this sample. -/
theorem Facts.root_active (h : Facts D τ ω e φ C N) (p : Cell) (hp : p ∈ (D ω).active) :
    0 ∈ (D (τ p ω)).active := (h.rebase p).active.mpr hp

theorem Facts.jump_cost (h : Facts D τ ω e φ C N) (t : Live (D ω)) :
    (jump e t : ℝ) = cost D (rooted τ ω t) := jump_eq_cost h.matched t (h.rebase t.val.1)

/-- When using the tile observable instead of `obs D`, the envelope still charges exactly
one plus the outgoing Manhattan jump **at its origin**, without dividing by `N`. -/
theorem Facts.jump_obs (h : Facts D τ ω e φ C N) (t : Live (D ω)) :
    (jump e t : ℝ) = |φ 0 (rooted τ ω t)| + |φ 1 (rooted τ ω t)| := by
  change _ = |φ 0 (rootAt τ ω t)| + |φ 1 (rootAt τ ω t)|
  rw [← h.trace.jump t 0, ← h.trace.jump t 1]
  simp [jump,coord]

/-- Literal shell `hjump` for the tile's integer displacement. The right hand side is
by definition `markWeight Δ` on the rank-law branch. -/
theorem Facts.hjump_delta {Δ : Ω × Fin 3 → Cell}
    (h : Facts D τ ω e (fun j u => coord (Δ u) j) C N) (t : Live (D ω)) :
    1 + (jump e t : ℝ) ≤ 1 + (((Δ (rooted τ ω t)).1.natAbs + (Δ (rooted τ ω t)).2.natAbs : ℕ) : ℝ) := by
  apply le_of_eq; congr 1
  simpa [coord] using h.jump_obs t

/-- The raw rate of the orbit representative equals the shifted origin rate of
*the actual slot* visited at any integer time. -/
theorem Facts.rate_at (h : Facts D τ ω e φ C N) (i : Orbit e) (k : ℤ) :
    let t := clock e i k
    (D ω).rate i.out.val = (D (τ t.val.1 ω)).rate (0,t.val.2) := by
  let t := clock e i k
  calc
    (D ω).rate i.out.val = slopes π E φ (rootAt τ ω i.out) := (h.drift_rate _).2
    _ = slopes π E φ (rootAt τ ω t) := (h.trace.slopes_clock π i k).symm
    _ = (D ω).rate t.val := (h.drift_rate _).2.symm
    _ = (D (τ t.val.1 ω)).rate (0,t.val.2) := by simpa [move] using ((h.rebase t.val.1).rate (0,t.val.2)).symm

/-- A genuine survivor visit puts the representative in `C.kept`, even though
it need not be in the cut. This is not an invariance assumption about the cut. -/
theorem Facts.kept (h : Facts D τ ω e φ C N) (c : live e (sites C τ ω)) : rootAt τ ω c.val.out ∈ C.kept := by
  obtain ⟨k,hk⟩ := c.property
  apply (h.trace.kept_clock C c.val k).1
  exact hk.2 _

/-- Conversely, the limiting count with strictly positive frequency forces an actual
visit. Thus the shell does not silently omit any kept clock on this sample. -/
theorem Facts.live_iff_kept (h : Facts D τ ω e φ C N) (i : Orbit e) :
    i ∈ live e (sites C τ ω) ↔ rootAt τ ω i.out ∈ C.kept := by
  refine ⟨fun hi => h.kept ⟨i,hi⟩,fun hi => ?_⟩
  obtain ⟨hc,hprec⟩ := h.precision i hi 0
  obtain ⟨⟨T,hT⟩,pass⟩ := hprec 1 zero_lt_one
  have hpos := C.threshold_pos.trans_le (pass T hT).2.2.2.1
  have hl : Limits π E (C.marked.indicator 1) (rootAt τ ω (clock e i 0)) := by
    simpa only [Limits,h.trace.countFrom_eq_sum,clock,zpow_zero,Equiv.Perm.one_apply] using hc
  obtain ⟨k,hk⟩ := h.trace.exists_mark_of_frequency C.marked i 0 hl hpos
  exact ⟨k,(markedTime_site τ ω (SiteCore.marked_eq_preimage C) i k).mp hk⟩

/-- Shell consumer data. `buffer` supplies existence at any selected time, and a
conversion at **every prescribed passing buffer**, with common length `T/δ`. -/
structure Joined (D : Ω → Raw) (τ : Cell → Ω → Ω) (ω : Ω) (e : Equiv.Perm (Live (D ω))) (hf : NoCycles e)
    (φ : Fin 2 → Ω × Fin 3 → ℝ) (C : MarkClock.Core π E (Prod.fst ⁻¹' B) SiteCore.rot) (N : ℕ) (hs : 1 ≤ N) where
  decor : Decor e (sites C τ ω) (1 - 1/(N:ℝ))
  unit_eq : ∀ c, decor.unit c = direction ((D ω).rate c.val.out.val)
  buffer : ∀ c : live e (sites C τ ω), ∀ k : ℤ, ∀ δ : ℝ, 0 < δ →
    let u := rooted τ ω (clock e c.val k)
    (∃ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) δ T) ∧
    ∀ T, u ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) δ T →
      (geometry e hf decor N hs).Regular c k (1/(N:ℝ)^2) C.threshold δ ((T:ℝ)/δ)

/-- Build the literal shell on all original times of each surviving physical orbit.
Names are only used for site injectivity; in particular no measurable naming is needed. -/
noncomputable def Facts.join (h : Facts D τ ω e φ C N) {A : Set Ω} (sf : SiteCore.SiteFacts μ A C)
    (hN : 2 ≤ N) (hf : NoCycles e) {ι : Type*} (name : Live (D ω) → ι) (hstep : ∀ t, name (e t) = name t)
    (hroles : ∀ p (hp : p ∈ (D ω).active), Function.Injective (fun j : Fin 3 => name ⟨(p,j),hp⟩)) :
    Joined D τ ω e hf φ C N (by omega) := by
  let M := sites C τ ω
  let dir := fun c : live e M => direction ((D ω).rate c.val.out.val)
  let H : Decor e M (1 - 1/(N:ℝ)) := {
    unit := dir
    is_unit := by
      intro c
      obtain ⟨⟨T,hT⟩,pass⟩ := (h.precision c.val (h.kept c) 0).2 1 zero_lt_one
      exact (pass T hT).1
    injective_site := fun c => clock_site_injective hf name hstep hroles c.val
    angle := by
      rintro ⟨c,k⟩ ⟨c',l⟩ hm heq hne
      change (clock e c.val k).val.1 = (clock e c'.val l).val.1 at heq
      change τ (clock e c.val k).val.1 ω ∈ SiteCore.survivors C at hm
      dsimp only [dir,Prod.fst]; rw [abs_dot_direction, h.rate_at c.val k, h.rate_at c'.val l, ← heq]
      exact (h.cut _ hm).2 _ _ hne }
  refine ⟨H,fun _ => rfl, ?_⟩
  intro c k δ hδ
  obtain ⟨hT,pass⟩ := (h.precision c.val (h.kept c) k).2 δ hδ
  refine ⟨hT, fun T hpass => ?_⟩
  obtain ⟨_,hd,hd',hfr,rr⟩ := pass T hpass
  refine ⟨_,_,hd,hd',hfr,rr.track,?_⟩
  have hm : markedTime e (rootAt τ ω) C.marked c.val =
      (geometry e hf H N (by omega)).mark c := by
    funext n; exact propext (markedTime_site τ ω sf.marked_eq c.val n)
  exact hm ▸ rr.frequency

/-- Direct raw-certificate variant; uses only the name, slot and no-cycle parts. -/
noncomputable def Facts.joinCertified (h : Facts D τ ω e φ C N) {A : Set Ω} (sf : SiteCore.SiteFacts μ A C)
    (hN : 2 ≤ N) {ι : Type*} {name : Token → ι} {co : ℕ} (cert : Certified (D ω) name co) :
    Joined D τ ω e (noCycles_of_raw h.matched cert.no_cycle) φ C N (by omega) :=
  h.join sf hN _ (fun t => name t.val) (fun t => by rw [h.matched t]; exact cert.step_label _ t.property)
    cert.distinct

variable {hf : NoCycles e} {hs : 1 ≤ N}

/-- The radial geometry is the actual shell constructor, not a new clock model. -/
noncomputable abbrev Joined.geom (J : Joined D τ ω e hf φ C N hs) := geometry e hf J.decor N hs

/-- The literal argument of `OrbitShell.buffers_of_areaControl`: precision chosen
before the common Palm buffer. The comparison takes `ε = δ`, `L = T/δ`. -/
theorem Joined.hreg (J : Joined D τ ω e hf φ C N hs) :
    ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ T : ℕ, ∃ L : ℝ,
      ∀ c k, rooted τ ω (clock e c.val k) ∈ MarkClock.regularSet π E (MarkClock.clocks C φ) ε T →
        (geometry e hf J.decor N hs).Regular c k (1/(N:ℝ)^2) C.threshold δ L :=
  fun δ hδ => ⟨δ,hδ,fun T => ⟨(T:ℝ)/δ,fun c k => (J.buffer c k δ hδ).2 T⟩⟩

/-- Definitionally `G.Recurrent (1/N²) C.threshold` in `PersistentDrawing104`.
There is no need to import any fields or drawings to produce its proof. -/
theorem Joined.hrec (J : Joined D τ ω e hf φ C N hs) :
    ∀ δ : ℝ, 0 < δ → ∀ c, ∃ k L,
      (geometry e hf J.decor N hs).Regular c k (1/(N:ℝ)^2) C.threshold δ L := by
  intro δ hδ c
  obtain ⟨⟨T,hT⟩,pass⟩ := J.buffer c 0 δ hδ
  exact ⟨0,(T:ℝ)/δ,pass T hT⟩

/-- Intersect *any* other conull requirements (even nonmeasurable predicates)
with the positive survivor site event. The marked site at zero is active. -/
theorem exists_good_origin {A : Set Ω} (sf : SiteCore.SiteFacts μ A C)
    (h0 : ∀ x, τ 0 x = x) (hBA : ∀ x ∈ B, 0 ∈ (D x).active)
    {P : Ω → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∃ x, P x ∧ x ∈ SiteCore.survivors C ∧ 0 ∈ sites C τ x ∧ 0 ∈ (D x).active := by
  obtain ⟨x,hx,hp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae sf.site_pos.ne' (ae_restrict_of_ae hP)
  exact ⟨x,hp,hx,by simpa only [sites,Set.mem_ofPred_eq,h0] using hx,hBA x hx.1⟩

end Erdos104.PalmShell
