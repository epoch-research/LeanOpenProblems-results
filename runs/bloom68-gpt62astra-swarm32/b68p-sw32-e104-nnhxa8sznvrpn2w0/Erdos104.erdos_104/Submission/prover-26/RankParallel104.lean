import Submission.ParallelDrift104

/-! # Transversality for a stationary array of three-component labelled marks -/
namespace Erdos104.RankParallel
open MeasureTheory Filter Topology Finset ParallelDrift

/-- Both allowed integral choices of the horizontal coordinate. -/
def orient {α : Type*} (s : Bool) (p : α × α) : α × α := if s then p.swap else p

@[simp] theorem orient_orient {α : Type*} (s : Bool) (p : α × α) : orient s (orient s p) = p := by
  cases s <;> simp [orient]

@[simp] theorem orient_zero {α : Type*} [Zero α] (s : Bool) : orient s (0 : α × α) = 0 := by
  cases s <;> rfl

theorem orientInj {α : Type*} (s : Bool) : Function.Injective (@orient α s) :=
  fun _ _ h => by simpa using congrArg (orient s) h

theorem orient_add {α : Type*} [Add α] (s : Bool) (u v : α × α) :
    orient s (u+v) = orient s u + orient s v := by cases s <;> rfl

def det (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

private noncomputable def ratio (u : ℝ × ℝ) : ℝ := u.2 / u.1

def Fits (V : ℕ) (u w : ℝ × ℝ) : Prop :=
  (|u.1| ≤ V ∧ |u.2| ≤ V) ∧ (|w.1| ≤ V ∧ |w.2| ≤ V) ∧
    |ratio u| ≤ 1 ∧ u.2 = ratio u * u.1 ∧ w.2 = ratio u * w.1

private theorem exists_fits_nz {u w : ℝ × ℝ} (hu : u ≠ 0) (hd : det u w = 0) :
    ∃ (s : Bool) (V : ℕ), Fits V (orient s u) (orient s w) := by
  have h (a b : ℝ × ℝ) (ha : a ≠ 0) (hab : det a b = 0) (hle : |a.2| ≤ |a.1|) : ∃ V, Fits V a b := by
    have hnx : a.1 ≠ 0 := by
      by_contra! hz
      have : a.2 = 0 := abs_eq_zero.mp (by simpa [hz] using hle)
      exact ha (Prod.ext hz this)
    obtain ⟨V,hV⟩ := exists_nat_gt (|a.1| + |a.2| + |b.1| + |b.2|)
    refine ⟨V,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩ <;> try unfold ratio
    any_goals linarith [abs_nonneg a.1,abs_nonneg a.2,abs_nonneg b.1,abs_nonneg b.2]
    · rw [abs_div]; exact (div_le_one (abs_pos.mpr hnx)).mpr hle
    · field_simp
    · dsimp [det] at hab; field_simp; linarith
  by_cases hle : |u.2| ≤ |u.1|
  · exact ⟨false,h u w hu hd hle⟩
  · have hs : u.swap ≠ 0 := by contrapose! hu; simpa using congrArg Prod.swap hu
    have hds : det u.swap w.swap = 0 := by dsimp [det] at *; linarith
    exact ⟨true,h _ _ hs hds (le_of_not_ge hle)⟩

theorem exists_fits {a b : ℝ × ℝ} (hd : det a b = 0) :
    ∃ (s : Bool) (V : ℕ), Fits V (orient s a) (orient s b) ∨ Fits V (orient s b) (orient s a) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ⟨false,0,Or.inl (by simp [ha,hb,Fits,orient,ratio])⟩
    · obtain ⟨s,V,h⟩ := exists_fits_nz (w := a) hb (by simp [ha,det])
      exact ⟨s,V,Or.inr h⟩
  · obtain ⟨s,V,h⟩ := exists_fits_nz ha hd; exact ⟨s,V,Or.inl h⟩

/-- Mark-indexed data. For almost every sample, `label` names strands, not necessarily
stationarily, and the forward sites on any given strand are distinct. -/
structure Sample (ι : Type*) where
  active : Cell → Prop
  label : Cell → Fin 3 → ι
  future : Cell → Fin 3 → ℕ → Cell
  velocity : ι → ℝ × ℝ

def Sample.vel {ι : Type*} (P : Sample ι) (p : Cell) (i : Fin 3) : ℝ × ℝ := P.velocity (P.label p i)

structure Sample.Valid {ι : Type*} (P : Sample ι) (co : ℕ) : Prop where
  pair_le : ∀ s : Finset Cell, ∀ i j : Fin 3, i ≠ j → ∀ u v,
    (∀ q ∈ s, P.active q ∧ P.label q i = u ∧ P.label q j = v) → s.card ≤ co
  future_inj : ∀ q, P.active q → ∀ i, Function.Injective (P.future q i)
  future_on : ∀ q, P.active q → ∀ i n, ∃ j, P.label (P.future q i n) j = P.label q i

noncomputable def Sample.chart {ι : Type*} (P : Sample ι) (s : Bool) (V : ℕ) (i j : Fin 3) : Chart ι := by
  classical
  exact {
    slots := fun p => Finset.univ.image (P.label (orient s p))
    mask := fun p => P.active (orient s p) ∧ Fits V (orient s (P.vel (orient s p) i)) (orient s (P.vel (orient s p) j))
    l := fun p => P.label (orient s p) i
    r := fun p => P.label (orient s p) j
    x := fun p n => orient s (P.future (orient s p) i n)
    y := fun p n => orient s (P.future (orient s p) j n)
    v := fun p => orient s (P.vel (orient s p) i)
    w := fun p => orient s (P.vel (orient s p) j)
    slope := fun t => ratio (orient s (P.velocity t)) }

theorem Sample.Valid.chart {ι : Type*} {P : Sample ι} {co : ℕ} (hp : P.Valid co) (s : Bool) (V : ℕ)
    {i j : Fin 3} (hij : i ≠ j) : (P.chart s V i j).Valid V 3 co := by
  classical
  have memf p k n (ha : P.active (orient s p)) : P.label (orient s p) k ∈
      (P.chart s V i j).slots (orient s (P.future (orient s p) k n)) := by
    obtain ⟨l,h⟩ := hp.future_on _ ha k n
    simp [Sample.chart]; exact ⟨l,h⟩
  constructor
  · intro _; exact Finset.card_image_le.trans (by simp)
  · intro S u v h
    have him := hp.pair_le (S.image (orient s)) i j hij u v (by
      intro q hq; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨(h p hp).1.1,(h p hp).2⟩)
    simpa [Finset.card_image_of_injective _ (orientInj s)] using him
  · intro q hq; exact (orientInj s).comp (hp.future_inj _ hq.1 _)
  · intro q hq; exact (orientInj s).comp (hp.future_inj _ hq.1 _)
  · intro q hq n; exact memf q i n hq.1
  · intro q hq n; exact memf q j n hq.1
  · intro q hq; exact hq.2.1
  · intro q hq; exact hq.2.2.1
  · intro q hq; exact hq.2.2.2.1
  · intro q hq; exact hq.2.2.2.2.1
  · intro q hq; exact hq.2.2.2.2.2

/-- Only relative traced lattice positions, root activity, and the two actual velocities
have to agree when transporting a sample from its origin to a given site. -/
structure SameFrame {ι : Type*} (P Q : Sample ι) (p : Cell) : Prop where
  active : P.active 0 ↔ Q.active p
  vel : ∀ i, P.vel 0 i = Q.vel p i
  future : ∀ i n, P.future 0 i n + p = Q.future p i n

theorem tracks_shift (p t : Cell) (v : ℝ × ℝ) (n : ℕ) (e : ℝ) :
    Tracks (t+p) p v n e ↔ Tracks t 0 v n e := by simp [Tracks]

private theorem oriented_drifts {x q v} (h : Drifts x q v) (s : Bool) :
    Drifts (fun n => orient s (x n)) (orient s q) (orient s v) := by
  cases s
  · exact h
  · exact ⟨h.2,h.1⟩

theorem SameFrame.goodMask {ι : Type*} {P Q : Sample ι} {p : Cell} (h : SameFrame P Q p)
    (s : Bool) (V : ℕ) (i j : Fin 3) (ε : ℝ) (T : ℕ) :
    (P.chart s V i j).goodMask ε T 0 ↔ (Q.chart s V i j).goodMask ε T (orient s p) := by
  have he k n : orient s (Q.future p k n) = orient s (P.future 0 k n) + orient s p := by
    rw [← h.future,orient_add]
  simp only [Chart.goodMask,Sample.chart,orient_zero,orient_orient,h.active,h.vel,he,tracks_shift]

/-- Observable coordinates of a sample process. Labels may be named by arbitrary
sample-dependent representatives, without having to give their space a standard Borel structure. -/
structure Observable {Ω ι : Type*} [MeasurableSpace Ω] (D : Ω → Sample ι) : Prop where
  active : ∀ p, MeasurableSet {ω | (D ω).active p}
  vel : ∀ p i, Measurable (fun ω => (D ω).vel p i)
  future : ∀ p i n, Measurable (fun ω => (D ω).future p i n)

private theorem measurable_orient {α : Type*} [MeasurableSpace α] (s : Bool) : Measurable (@orient α s) := by
  cases s
  · exact measurable_id
  · exact measurable_swap

private theorem measurable_fits {Ω : Type*} [MeasurableSpace Ω] {u w : Ω → ℝ × ℝ}
    (hu : Measurable u) (hw : Measurable w) (V : ℕ) : MeasurableSet {ω | Fits V (u ω) (w ω)} := by
  unfold Fits ratio
  simp only [Set.ofPred_and]
  repeat' apply MeasurableSet.inter
  all_goals first | apply measurableSet_le | apply measurableSet_eq_fun
  all_goals fun_prop

private theorem measurable_tracks {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Cell} {v : Ω → ℝ × ℝ}
    (hp : Measurable p) (hv : Measurable v) (q : Cell) (n : ℕ) (ε : ℝ) :
    MeasurableSet {ω | Tracks (p ω) q (v ω) n ε} := by
  unfold Tracks; simp only [Set.ofPred_and]; apply MeasurableSet.inter
  all_goals apply measurableSet_le <;> fun_prop

theorem Observable.goodMask {Ω ι : Type*} [MeasurableSpace Ω] {D : Ω → Sample ι} (h : Observable D)
    (s : Bool) (V : ℕ) (i j : Fin 3) (ε : ℝ) (T : ℕ) (p : Cell) :
    MeasurableSet {ω | ((D ω).chart s V i j).goodMask ε T p} := by
  simp only [Chart.goodMask,Sample.chart,Set.ofPred_and,Set.ofPred_forall]
  refine ((h.active _).inter (measurable_fits ((measurable_orient s).comp (h.vel _ i))
    ((measurable_orient s).comp (h.vel _ j)) V)).inter (MeasurableSet.iInter fun n => ?_)
  exact (measurable_tracks ((measurable_orient s).comp (h.future _ i n))
    ((measurable_orient s).comp (h.vel _ i)) _ _ _).inter
      (measurable_tracks ((measurable_orient s).comp (h.future _ j n))
        ((measurable_orient s).comp (h.vel _ j)) _ _ _)

/-- No pair of distinct roles at an occupied cell of a stationary three-slot process
has parallel mark-clock drifts: includes zero drifts. Only first-order drift limits at
the root are used, no second moment or packing hypothesis. -/
theorem det_null {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Sample ι) (hobs : Observable D) (T : Cell → Ω → Ω)
    (hT : ∀ p, MeasurePreserving (T p) μ μ)
    (hshift : ∀ p, ∀ᵐ ω ∂μ, SameFrame (D (T p ω)) (D ω) p)
    {co : ℕ} (hvalid : ∀ᵐ ω ∂μ, (D ω).Valid co)
    (hdrift : ∀ᵐ ω ∂μ, (D ω).active 0 → ∀ i, Drifts ((D ω).future 0 i) 0 ((D ω).vel 0 i))
    {i j : Fin 3} (hij : i ≠ j) :
    μ {ω | (D ω).active 0 ∧ det ((D ω).vel 0 i) ((D ω).vel 0 j) = 0} = 0 := by
  have hnull (s : Bool) (V : ℕ) {u v : Fin 3} (hn : u ≠ v) : μ {ω | ((D ω).chart s V u v).mask 0} = 0 := by
    apply Chart.mask_null μ _ (hv := (hvalid.mono fun _ h => h.chart s V hn))
    · filter_upwards [hdrift] with ω hω
      simp only [Sample.chart,orient_zero]
      intro hq; obtain ⟨ha,-⟩ := hq
      constructor
      · simpa only [orient_zero] using oriented_drifts (hω ha u) s
      · simpa only [orient_zero] using oriented_drifts (hω ha v) s
    · intro k t p; exact hobs.goodMask ..
    · intro k t p
      let e := 1/((k:ℝ)+1)
      let Z (q : Cell) := {ω | ((D ω).chart s V u v).goodMask e t q}
      change μ (Z p) = μ (Z 0)
      rw [← (hT (orient s p)).measure_preimage (hobs.goodMask s V u v e t 0).nullMeasurableSet]
      apply measure_congr
      filter_upwards [hshift (orient s p)] with ω hω
      apply propext
      change ((D ω).chart s V u v).goodMask e t p ↔ ((D (T (orient s p) ω)).chart s V u v).goodMask e t 0
      simpa using (hω.goodMask s V u v e t).symm
  let U (s : Bool) (V : ℕ) := {ω | ((D ω).chart s V i j).mask 0} ∪ {ω | ((D ω).chart s V j i).mask 0}
  have hu s V : μ (U s V) = 0 := measure_union_null (hnull s V hij) (hnull s V hij.symm)
  refine measure_mono_null (t := ⋃ s, ⋃ V, U s V) ?_ (measure_iUnion_null fun s => measure_iUnion_null (hu s))
  intro ω hω
  obtain ⟨ha,hd⟩ := hω; obtain ⟨s,V,hm⟩ := exists_fits hd
  refine Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨V, ?_⟩⟩
  simpa [U,Sample.chart,orient_zero] using hm.imp (fun h => And.intro ha h) (fun h => And.intro ha h)

end Erdos104.RankParallel
