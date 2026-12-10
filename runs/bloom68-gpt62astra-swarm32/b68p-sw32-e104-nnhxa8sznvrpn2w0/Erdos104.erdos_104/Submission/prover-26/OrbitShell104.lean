import Submission.OrbitWindow104
import Submission.RadiusGeom104
import Submission.AreaJoin104
import Submission.SiteCorePalm104

/-!
# Shell geometry for a sampled system of mark-time orbits

There are three original active tokens per site. Complete retained sites are a
subset of the original sites. Orbits survive iff they visit one of these
sites, but all times on a surviving orbit are kept for its position and cost.
-/
namespace Erdos104.OrbitShell
open OrbitWindow ParallelDrift Finset Set Filter MeasureTheory
open scoped MeasureTheory ENNReal Asymptotics Topology
variable {active : Cell → Prop} (e : Equiv.Perm (V active))

/-- Orbits that actually participate in the retained site process. -/
def live (M : Set Cell) : Set (Orbit e) := {i | ∃ k, (clock e i k).val.1 ∈ M}

lemma orbitOf_mem_live {M : Set Cell} (t : V active) (hm : t.val.1 ∈ M) : orbitOf e t ∈ live e M := by
  obtain ⟨k,hk⟩ := (exists_clock_iff e (orbitOf e t) t).2 rfl
  refine ⟨k, ?_⟩
  rw [hk]
  exact hm

/-- The injection of actually surviving orbit-time pairs into all original active slots. -/
noncomputable def tick (M : Set Cell) (z : live e M × ℤ) : V active := clock e z.1.val z.2

lemma tick_injective (hf : NoCycles e) (M : Set Cell) : Function.Injective (tick e M) := by
  rintro ⟨c,k⟩ ⟨d,n⟩ h
  have h' := (clock_bijective e hf).1 (a₁ := (c.val,k)) (a₂ := (d.val,n)) h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (congrArg (fun u : Orbit e × ℤ => u.2) h')

lemma pos_eq_iff_cell (s : ℕ) (hs : 1 ≤ s) {t u : V active} :
    pos s t = pos s u ↔ t.val.1 = u.val.1 := by
  constructor
  · have hsp : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    intro h
    have hh := smul_right_injective (EuclideanSpace ℝ (Fin 2)) (one_div_ne_zero hsp) h
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) hh
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) hh
    apply Prod.ext
    · simpa [RankParallel.toPlane] using h0
    · simpa [RankParallel.toPlane] using h1
  · intro h; simp only [pos,h]

/-- All surviving clocks that occupy a spatial point, including unmarked times. -/
noncomputable def atPos (hf : NoCycles e) (M : Set Cell) (s : ℕ) (x : RadiusGeom.Plane) :
    Finset (live e M × ℤ) := by
  classical
  exact ((window active s ‖x‖).preimage (tick e M) (tick_injective e hf M).injOn).filter
    (fun z => pos s (tick e M z) = x)

@[simp] lemma mem_atPos (hf : NoCycles e) (M : Set Cell) (s : ℕ) (hs : 1 ≤ s)
    {x : RadiusGeom.Plane} {z : live e M × ℤ} :
    z ∈ atPos e hf M s x ↔ pos s (tick e M z) = x := by
  classical
  rw [atPos, mem_filter, Finset.mem_preimage]
  exact ⟨And.right,fun h => ⟨mem_window_of_norm_le s hs (h ▸ le_rfl),h⟩⟩

lemma atPos_card (hf : NoCycles e) (M : Set Cell) (s : ℕ) (hs : 1 ≤ s) (x : RadiusGeom.Plane) :
    (atPos e hf M s x).card ≤ 3 := by
  calc
    _ ≤ (univ : Finset (Fin 3)).card := by
      refine card_le_card_of_injOn (fun z => (tick e M z).val.2) (fun _ _ => mem_univ _) ?_
      intro z hz w hw h
      apply tick_injective e hf M
      apply Subtype.ext
      exact Prod.ext ((pos_eq_iff_cell s hs).1 (((mem_atPos e hf M s hs).1 hz).trans
        ((mem_atPos e hf M s hs).1 hw).symm)) h
    _ = _ := by decide

/-- Geometric inputs on one fixed sample, before applying the radial argument.
The `injective_site` premise concerns true sites along one orbit, not just tokens. -/
structure Decor (M : Set Cell) (a : ℝ) where
  unit : live e M → RadiusGeom.Plane
  is_unit : ∀ i, ‖unit i‖ = 1
  injective_site : ∀ i : live e M, Function.Injective (fun k => (clock e i.val k).val.1)
  angle : ∀ z w : live e M × ℤ, (tick e M z).val.1 ∈ M →
    (tick e M z).val.1 = (tick e M w).val.1 → (tick e M z).val.2 ≠ (tick e M w).val.2 →
    |RadiusGeom.dot (unit z.1) (unit w.1)| ≤ a

/-- A literal `Clocks` instance on surviving rank orbits. The sibling list consists of
exactly the other times at the *same* true site; it is not a list of neighboring positions. -/
noncomputable def geometry (hf : NoCycles e) {M : Set Cell} {a : ℝ}
    (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s) : RadiusGeom.Clocks (live e M) a := by
  classical
  exact {
    X := fun i k => pos s (clock e i.val k)
    unit := H.unit
    is_unit := H.is_unit
    mark := fun i k => (clock e i.val k).val.1 ∈ M
    mark_inj := fun i _ _ _ _ h => H.injective_site i ((pos_eq_iff_cell s hs).mp h)
    sib := fun i k => (atPos e hf M s (pos s (clock e i.val k))).erase (i,k)
    sib_pos := fun _ _ _ _ hw => (mem_atPos e hf M s hs).mp (mem_of_mem_erase hw)
    transverse := by
      intro i k hM w hw
      obtain ⟨hne,hwpos⟩ := mem_erase.mp hw
      have heq := (pos_eq_iff_cell s hs).mp ((mem_atPos e hf M s hs).mp hwpos)
      apply H.angle (i,k) w hM heq.symm
      exact fun hrole => hne (tick_injective e hf M (Subtype.ext (Prod.ext heq hrole.symm)))
    place := atPos e hf M s
    mem_place := fun _ _ _ => (mem_atPos e hf M s hs).mpr rfl
    place_card := atPos_card e hf M s hs
    minIndex := fun i => foot e i.val
    is_min := fun i k => radius_le e s i.val k }

variable {e} {M : Set Cell} {a : ℝ}

@[simp] lemma radius_geometry (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s) (i : live e M) :
    (geometry e hf H s hs).radius i = radius e s i.val := rfl

/-- At a retained site all three supplied role tokens have surviving clocks. -/
lemma exists_tick_of_site (t : V active) (hm : t.val.1 ∈ M) : ∃ z : live e M × ℤ, tick e M z = t := by
  let c : live e M := ⟨orbitOf e t,orbitOf_mem_live e t hm⟩
  obtain ⟨k,hk⟩ := (exists_clock_iff e c.val t).mpr rfl
  exact ⟨(c,k),hk⟩

/-- The sibling list has exact roles among complete retained triples. -/
lemma mem_sib_iff (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s)
    (z w : live e M × ℤ) :
    w ∈ (geometry e hf H s hs).sib z.1 z.2 ↔
    (tick e M z).val.1 = (tick e M w).val.1 ∧ (tick e M z).val.2 ≠ (tick e M w).val.2 := by
  classical
  change w ∈ (atPos e hf M s (pos s (tick e M z))).erase z ↔ _
  rw [mem_erase, mem_atPos e hf M s hs, pos_eq_iff_cell s hs]
  exact ⟨fun ⟨hne,hp⟩ => ⟨hp.symm,fun hj => hne (tick_injective e hf M (Subtype.ext (Prod.ext hp hj.symm)))⟩,
    fun ⟨hp,hne⟩ => ⟨fun h => hne (h ▸ rfl),hp.symm⟩⟩

section Charges

variable (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s)

/-- The full finite set of actual inward predecessors through a surviving orbit. -/
noncomputable def predTimes (b : RadiusGeom.Budget a) (R : ℝ) (c : live e M) : Finset ℤ := by
  classical
  exact ((window active s (4*R)).preimage (clock e c.val) (clock_injective e hf c.val).injOn).filter
    ((geometry e hf H s hs).Precedes b R c)

@[simp] lemma mem_predTimes (b : RadiusGeom.Budget a) (R : ℝ) (c : live e M) (k : ℤ) :
    k ∈ predTimes hf H s hs b R c ↔ (geometry e hf H s hs).Precedes b R c k := by
  classical
  rw [predTimes, mem_filter, Finset.mem_preimage]
  exact ⟨And.right,fun h => ⟨mem_window_of_norm_le s hs h.2.1,h⟩⟩

/-- All deficient orbits in the specified shell, not just a subfamily. -/
noncomputable def defective (b : RadiusGeom.Budget a) (κ R : ℝ) : Finset (live e M) := by
  classical
  exact (inBall e (live e M) s (2*R)).filter fun c => R ≤ radius e s c.val ∧
    ((predTimes hf H s hs b R c).card:ℝ) < κ*R

@[simp] lemma mem_defective (b : RadiusGeom.Budget a) (κ R : ℝ) (c : live e M) :
    c ∈ defective hf H s hs b κ R ↔ radius e s c.val ≤ 2*R ∧ R ≤ radius e s c.val ∧
      ((predTimes hf H s hs b R c).card:ℝ) < κ*R := by
  simp only [defective, mem_filter, mem_inBall _ _ _ hs]

/-- Bad-origin accounting at *all* original tokens, with cost `1+jump`. -/
noncomputable def badWeight (e : Equiv.Perm (V active)) (good : Set (V active)) (t : V active) : ℝ :=
  goodᶜ.indicator (fun u => 1 + (jump e u : ℝ)) t

/-- Required regularity at each precision and mass tolerance. The set of good slots and
buffer are independent of radius, but may depend on both precision and tolerance.
`window` covers the whole centered lattice square, so Euclidean ball-boundary estimates
are not needed. -/
def HasBuffers (w0 η : ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∀ ξ : ℝ, 0 < ξ →
  ∃ (good : Set (V active)) (L : ℝ),
    (∀ c k, clock e c.val k ∈ good → (geometry e hf H s hs).Regular c k w0 η δ L) ∧
    ∀ᶠ R : ℝ in atTop, ∑ t ∈ window active s (4*R), badWeight e good t ≤ ξ * R^2

/-- For *each* precision `δ` and mass tolerance `ξ` the exceptional sets are small
for every sufficiently large real radius, uniformly for *all* shell strands, not
just for those that happen to be radially deficient. -/
theorem all_bad_counts (b : RadiusGeom.Budget a) {w0 η : ℝ}
    (h : HasBuffers hf H s hs w0 η) {δ ξ : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) :
    let G := geometry e hf H s hs
    ∃ L : ℝ, ∀ᶠ R : ℝ in atTop, ∃ (B : Finset (live e M × ℤ)) (Y : Finset (live e M)),
      (B.card:ℝ) ≤ ξ*R^2 ∧ (Y.card:ℝ) ≤ ξ*R ∧
      (∀ c k, ‖G.X c k‖ ≤ 4*R → ¬G.Regular c k w0 η δ L → (c,k) ∈ B) ∧
      (∀ c, (R ≤ G.radius c ∧ G.radius c ≤ 2*R) → c ∉ Y → G.NearRegular c b.γ w0 η δ L) := by
  classical
  let G := geometry e hf H s hs
  let ξ' := min ξ (ξ*b.γ)
  have hξ' : 0 < ξ' := lt_min hξ (mul_pos hξ b.γpos)
  obtain ⟨good,L,hreg,hwin⟩ := h δ hδ ξ' hξ'
  refine ⟨L,?_⟩
  filter_upwards [hwin, eventually_gt_atTop (0:ℝ)] with R hsmall hR
  let W := window active s (4*R)
  let B₀ := W.filter (fun t => t ∉ good)
  let B := B₀.preimage (tick e M) (tick_injective e hf M).injOn
  let Near (c : live e M) := ∃ k, ‖pos s (clock e c.val k)‖ ≤ (1+b.γ)*radius e s c.val ∧ clock e c.val k ∈ good
  let D := (inBall e (live e M) s (2*R)).filter fun c => R ≤ radius e s c.val
  have hD (c : live e M) : c ∈ D ↔ R ≤ G.radius c ∧ G.radius c ≤ 2*R := by
    simp only [D, mem_filter, mem_inBall _ _ _ hs]; exact and_comm
  let Y := D.filter fun c => ¬Near c
  have hB : B.card ≤ B₀.card := by simp only [B, card_preimage]; apply card_filter_le
  have hcard : (B₀.card:ℝ) ≤ ∑ t ∈ W, badWeight e good t := by
    calc
      (B₀.card:ℝ) = ∑ _t ∈ B₀, (1:ℝ) := by simp
      _ = ∑ t ∈ W, if t ∉ good then (1:ℝ) else 0 := Finset.sum_filter _ _
      _ ≤ _ := by
        refine sum_le_sum fun t _ => ?_
        by_cases ht : t ∈ good <;> simp [badWeight, ht]
  have hY := bad_feet e hf s hs (live e M) b.γpos.le (by linarith [b.γle]) Y (· ∈ good)
    (fun c hc => (hD c).mp (mem_filter.mp hc).1) (fun _ hc => (mem_filter.mp hc).2)
  rw [← sum_window] at hY
  have hY' : (Y.card:ℝ) * (b.γ * R) ≤ ∑ t ∈ W, badWeight e good t := by
    refine hY.trans (sum_le_sum fun t _ => ?_)
    by_cases ht : t ∈ good <;> simp [badWeight,ht]
  refine ⟨B,Y,?_,?_,?_,?_⟩
  · refine (Nat.cast_le (α:=ℝ).mpr hB).trans (hcard.trans (hsmall.trans ?_))
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)
  · apply (mul_le_mul_iff_left₀ (mul_pos b.γpos hR)).mp
    calc (Y.card:ℝ) * (b.γ*R) ≤ _ := hY'.trans (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)))
         _ = _ := by ring
  · intro c k hk hbad
    exact Finset.mem_preimage.mpr (mem_filter.mpr ⟨mem_window_of_norm_le s hs hk, fun hg => hbad (hreg c k hg)⟩)
  · intro c hc hn
    have hN : Near c := by by_contra hN; exact hn (mem_filter.mpr ⟨(hD c).mpr hc,hN⟩)
    obtain ⟨k,hx,hg⟩ := hN
    exact ⟨k,hreg c k hg,hx⟩

/-- The spatial bad-weight bound accounts for both types of badness in the shell.
All constants lost in this conversion depend only on the shell parameter `b.γ`. -/
theorem defects_littleO (b : RadiusGeom.Budget a) {w0 η : ℝ}
    (hw0 : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1) (h : HasBuffers hf H s hs w0 η) :
    ∃ κ : ℝ, 0 < κ ∧
      (fun R : ℝ => ((defective hf H s hs b κ R).card:ℝ)) =o[atTop] (fun R : ℝ => R) := by
  classical
  let G := geometry e hf H s hs
  obtain ⟨δ,κ,hδ,hκ,hmain⟩ := G.mark_shell_littleO b hw0 hη hη'
  let D := defective hf H s hs b κ
  have hshell (R : ℝ) (c : live e M) (hc : c ∈ D R) : R ≤ G.radius c ∧ G.radius c ≤ 2*R := by
    obtain ⟨hi,lo,_⟩ := (mem_defective hf H s hs b κ R c).mp hc
    exact ⟨lo,hi⟩
  refine ⟨κ,hκ,hmain D hshell (fun R c hc F hF => ?_) (fun ξ hξ => ?_)⟩
  · have hsub : F ⊆ predTimes hf H s hs b R c := fun k hk => (mem_predTimes hf H s hs b R c k).mpr (hF k hk)
    have hle := Nat.cast_le (α:=ℝ).mpr (Finset.card_le_card hsub)
    exact lt_of_le_of_lt hle ((mem_defective hf H s hs b κ R c).mp hc).2.2
  obtain ⟨L,hL⟩ := all_bad_counts hf H s hs b h hδ hξ
  refine ⟨L,hL.mono (fun R hR => ?_)⟩
  obtain ⟨B,Y,hB,hY,hreg,hnear⟩ := hR
  exact ⟨B,Y,hB,hY,hreg,fun c hc => hnear c (hshell R c hc)⟩

end Charges

section Area
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Set Ω} {τ : Cell → Ω → Ω}

/-- Recenter at the actual site of a token, preserving its local role. -/
def rooted (τ : Cell → Ω → Ω) (ω : Ω) (t : V active) : Ω × Fin 3 := (τ t.val.1 ω,t.val.2)

omit [MeasurableSpace Ω] in
/-- Agreement of any (possibly nonmeasurable, post-sample) slot charges with an upper
envelope from the stationary array. Only charges at active sites need obey it. -/
lemma window_le_area {ω : Ω} (hA : ∀ p, active p → τ p ω ∈ A) (s : ℕ) (R : ℝ)
    (F : V active → ℝ) (f : Ω × Fin 3 → ℝ) (h0 : ∀ u, 0 ≤ f u)
    (hF : ∀ t, F t ≤ f (rooted τ ω t)) :
    ∑ t ∈ window active s R, F t ≤ AreaJoin.window τ (fun _ => A) f ⌈(s:ℝ)*R⌉₊ ω := by
  refine AreaJoin.sum_of_packed (window active s R) Subtype.val Subtype.val_injective.injOn
    (fun t ht => ?_) (fun t _ => hA _ t.property) (fun t _ => hF t) h0
  have h := (mem_window s R t).mp ht
  simpa only [SquareMax.sq, ParallelDrift.box, ParallelDrift.span, Prod.fst_zero, Prod.snd_zero,
    zero_add,zero_sub] using h

omit [MeasurableSpace Ω] in
lemma area_mono {ω : Ω} {f g : Ω × Fin 3 → ℝ} (hle : f ≤ g) (r : ℕ) :
    AreaJoin.window τ (fun _ => A) f r ω ≤ AreaJoin.window τ (fun _ => A) g r ω := by
  apply Finset.sum_le_sum; intro p _; apply Finset.sum_le_sum; intro j _
  by_cases h : τ p ω ∈ A <;> simp [h,hle (τ p ω,j)]

/-- Full weighted area control and arbitrarily small bad-origin area control at every
*real* accuracy, on a single sample. The conclusion holds even if the precision used
by the downstream shell theorem is chosen after seeing the sample. -/
structure AreaControl (τ : Cell → Ω → Ω) (A : Set Ω) (π : Measure (Ω × Fin 3))
    (T : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)) (φ : ι → Ω × Fin 3 → ℝ) (w : Ω × Fin 3 → ℝ)
    (ω : Ω) : Prop where
  total : ∀ D : ℝ, 0 ≤ D → ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R →
    AreaJoin.window τ (fun _ => A) w ⌈D*R⌉₊ ω ≤ K*R^2
  small : ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 ≤ D → ∀ ξ : ℝ, 0 < ξ →
    ∃ B : ℕ, ∀ R : ℝ, 1 ≤ R →
      AreaJoin.window τ (fun _ => A) ((MarkClock.regularSet π T φ ε B)ᶜ.indicator w) ⌈D*R⌉₊ ω ≤ ξ*R^2

/-- From the actual discrete site-slot Palm formula to the two simultaneous area bounds.
The type of `φ` can be `Option (Fin 2)` for `MarkClock.clocks C` (two signed outgoing
increments and the complete retained-star indicator on original times). -/
theorem ae_areaControl [Finite ι] [IsFiniteMeasure μ] {π : Measure (Ω × Fin 3)}
    (hwg : SiteCore.UniformWeights μ A π) (hA : MeasurableSet A)
    (T : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)) (hT : MeasurePreserving T π π)
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ) (ha : ∀ x y ω, τ y (τ x ω) = τ (x+y) ω)
    (φ : ι → Ω × Fin 3 → ℝ) (hm : ∀ i, Measurable (φ i)) (hi : ∀ i, Integrable (φ i) π)
    (w : Ω × Fin 3 → ℝ) (hw : Measurable w) (hn : ∀ u, 0 ≤ w u)
    (hint : ∫⁻ u, ENNReal.ofReal (w u) ∂π ≠ ∞) :
    ∀ᵐ ω ∂μ, AreaControl τ A π T φ w ω := by
  have heq : π = DiscretePalm.palm μ (fun _ : Fin 3 => A) :=
    (SiteCore.uniformWeights_iff_eq_sum.mp hwg).trans (SiteCore.uniformWeights_iff_eq_sum.mp
      (SiteCore.uniformWeights_palm μ A)).symm
  subst π
  let π := DiscretePalm.palm μ (fun _ : Fin 3 => A)
  let _ : IsFiniteMeasure π := hwg.finite
  let acc (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)
  have hk (k : ℕ) : 0 < acc k := by dsimp [acc]; positivity
  have hc (k : ℕ) := AreaJoin.ae_window_small_bad (A:=fun _ : Fin 3 => A)
    hτ ha (fun _ => hA) hw hn hint (B:=fun n => (MarkClock.regularSet π T φ (acc k) n)ᶜ)
    (fun n => (MarkClock.regularSet_measurable π T φ hm _ n).compl)
    (fun _ _ hj => compl_subset_compl.mpr (MarkClock.regularSet_mono _ _ _ _ hj))
    (by simpa using MarkClock.ae_exists_regular π T hT φ hi (hk k))
  have htotal := AreaJoin.ae_window_bound (A:=fun _ : Fin 3 => A) hτ ha (fun _ => hA) hw hn hint
  filter_upwards [htotal,ae_all_iff.mpr hc] with ω htol hsmall
  refine ⟨htol,fun ε hε D hD ξ hξ => ?_⟩
  obtain ⟨k,hk'⟩ := exists_nat_one_div_lt hε
  obtain ⟨B,hB⟩ := hsmall k D hD ξ hξ
  have hsub : MarkClock.regularSet π T φ (acc k) B ⊆ MarkClock.regularSet π T φ ε B := by
    intro u hu i n
    exact (hu i n).trans (add_le_add_left (mul_le_mul_of_nonneg_right hk'.le (abs_nonneg _)) _)
  refine ⟨B,fun R hR => le_trans (area_mono (r:=⌈D*R⌉₊) ?_) (hB B le_rfl R hR)⟩
  intro u
  change (MarkClock.regularSet π T φ ε B)ᶜ.indicator w u ≤ (MarkClock.regularSet π T φ (acc k) B)ᶜ.indicator w u
  by_cases hlarge : u ∈ MarkClock.regularSet π T φ ε B
  · simp [hlarge, Set.indicator_nonneg (s:=(MarkClock.regularSet π T φ (acc k) B)ᶜ) (fun x _ => hn x) u]
  · have hsmall : u ∉ MarkClock.regularSet π T φ (acc k) B := fun h => hlarge (hsub h)
    simp [hlarge,hsmall]

/-- Put together the mark-clock window estimates *after choosing the sample*. The only
regularity conversion requested is the itemwise comparison from a Palm buffer to a
geometric original-clock `Regular`; all exceptional counts and growth are derived. -/
theorem buffers_of_areaControl {ω : Ω} {π : Measure (Ω × Fin 3)}
    {T : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)} {φ : ι → Ω × Fin 3 → ℝ} {w : Ω × Fin 3 → ℝ}
    (ctl : AreaControl τ A π T φ w ω) (hw : ∀ u, 0 ≤ w u) (hA : ∀ p, active p → τ p ω ∈ A)
    (hjump : ∀ t : V active, 1 + (jump e t:ℝ) ≤ w (rooted τ ω t))
    (hf : NoCycles e) (H : Decor e M a) (s : ℕ) (hs : 1 ≤ s)
    {w0 η : ℝ} (hreg : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ L : ℝ,
      ∀ c k, rooted τ ω (clock e c.val k) ∈ MarkClock.regularSet π T φ ε B →
        (geometry e hf H s hs).Regular c k w0 η δ L) :
    (∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ((inBall e (live e M) s R).card:ℝ) ≤ K*R) ∧
    HasBuffers hf H s hs w0 η := by
  classical
  constructor
  · obtain ⟨K,hK,hbox⟩ := ctl.total (2*s) (by positivity)
    refine ⟨K,hK,fun R hR => ?_⟩
    have hg := ball_growth e hf s hs (live e M) (inBall e (live e M) s R) R
      (fun c hc => (mem_inBall e _ s hs _ c).mp hc)
    rw [← sum_window] at hg
    have hsum := window_le_area hA s (2*R) (fun t => (jump e t:ℝ)) w hw
      (fun t => le_trans (le_add_of_nonneg_left zero_le_one) (hjump t))
    rw [show (s:ℝ)*(2*R) = 2*s*R by ring] at hsum
    have HH := (hg.trans hsum).trans (hbox R hR)
    apply (mul_le_mul_iff_left₀ (lt_of_lt_of_le zero_lt_one hR)).mp
    simpa only [sq,mul_assoc] using HH
  · intro δ hδ ξ hξ
    obtain ⟨ε,hε,hfit⟩ := hreg δ hδ
    obtain ⟨B,hB⟩ := ctl.small ε hε (4*s) (by positivity) ξ hξ
    obtain ⟨L,hL⟩ := hfit B
    let S := MarkClock.regularSet π T φ ε B
    let good : Set (V active) := rooted τ ω ⁻¹' S
    refine ⟨good,L,hL,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hb := window_le_area hA s (4*R) (badWeight e good) (Sᶜ.indicator w)
      (fun _ => Set.indicator_nonneg (fun x _ => hw x) _) (fun t => ?_)
    · rw [show (s:ℝ)*(4*R) = 4*s*R by ring] at hb
      exact hb.trans (hB R hR)
    · by_cases hh : rooted τ ω t ∈ S <;> simp [good,badWeight,hh,hjump t]

end Area

end Erdos104.OrbitShell
