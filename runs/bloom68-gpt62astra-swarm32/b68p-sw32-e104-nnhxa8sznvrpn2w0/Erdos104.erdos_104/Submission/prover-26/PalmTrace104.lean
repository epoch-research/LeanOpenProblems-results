import Submission.RawRank104
import Submission.OrbitWindow104
import Submission.MarkClock104
import Submission.DiscretePalm104

/-! # The Palm trace of the original slotted rank permutation

The physical clock is on the active subtype. Its section into rooted configurations need
not be injective. In particular we obtain the jump from the edge, *not* by comparing two
rooted configurations. All sample-dependent permutations can be chosen **after** the
single conull area sample has been fixed. No measurability of this choice is used.
-/

namespace Erdos104.PalmTrace
open ParallelDrift OrbitWindow RawRank MeasureTheory Filter Topology
open Work5.Pointwise104

/-- Active tokens of the raw array (three separate slots per active site). -/
abbrev Live (d : Raw) := V (· ∈ d.active)

/-- The primitive link between the physical permutation and the total successor array. -/
def MatchesRaw (d : Raw) (e : Equiv.Perm (Live d)) : Prop :=
  ∀ t : Live d, (e t).val = d.step t.val

/-- One unscaled rank coordinate, as a real additive observable. -/
def coord (p : Cell) (j : Fin 2) : ℝ := ![(p.1 : ℝ), (p.2 : ℝ)] j

@[simp] theorem coord_add (p q : Cell) (j : Fin 2) : coord (p+q) j = coord p j + coord q j := by
  fin_cases j <;> simp [coord]

variable {Ω : Type*}

/-- Recenter the area configuration at an actual occurrence and remember the slot there. -/
def rootAt {active : Cell → Prop} (τ : Cell → Ω → Ω) (ω : Ω) (t : V active) : Ω × Fin 3 :=
  (τ t.val.1 ω,t.val.2)

/-- At rank zero the destination of the raw successor is its signed displacement and slot. -/
def rootNext (D : Ω → Raw) (u : Ω × Fin 3) : Token := (D u.1).step (0,u.2)

/-- Measurable original-mark jump coordinates; these are **not divided** by any cutoff. -/
def obs (D : Ω → Raw) (j : Fin 2) (u : Ω × Fin 3) : ℝ := coord (rootNext D u).1 j

/-- A single step read off of the code. The equality is deliberately for the tagged
root, not an inferred displacement of that root. -/
def RootArrow (τ : Cell → Ω → Ω) (D : Ω → Raw) (E : (Ω × Fin 3) → Ω × Fin 3) (ω : Ω) : Prop :=
  0 ∈ (D ω).active → ∀ i, E (ω,i) = (τ (rootNext D (ω,i)).1 ω,(rootNext D (ω,i)).2)

/-- `L` semiconjugates the two clocks and `φ` reads the two unscaled outgoing coordinates.
The construction below derives both facts from recentered edge and covariance assertions. -/
structure Trace {α : Type*} {active : Cell → Prop} (e : Equiv.Perm (V active))
    (E : Equiv.Perm α) (L : V active → α) (φ : Fin 2 → α → ℝ) : Prop where
  arrow : ∀ t, E (L t) = L (e t)
  jump : ∀ t j, coord (e t).val.1 j - coord t.val.1 j = φ j (L t)

section Area
variable [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → Raw} {τ : Cell → Ω → Ω}
    {E : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)}

/-- The forward half of `Palm.Tiles.Transport.arrows` suffices. Matching needs only
produce the tile of each active origin's *actual* raw step. No converse or uniqueness of
the displacement inferred from the configuration is required. -/
theorem ae_rootArrow_of_tiles {I : Type*} {src dst : I → Fin 3} {disp : I → Cell} {event : I → Set Ω}
    (harr : ∀ᵐ ω ∂μ, ∀ a, ω ∈ event a → E (ω,src a) = (τ (disp a) ω,dst a))
    (hmatch : ∀ᵐ ω ∂μ, 0 ∈ (D ω).active → ∀ i, ∃ a,
      ω ∈ event a ∧ src a = i ∧ rootNext D (ω,i) = (disp a,dst a)) :
    ∀ᵐ ω ∂μ, RootArrow τ D E ω := by
  filter_upwards [harr,hmatch] with ω ha hm hω i
  obtain ⟨a,ha',rfl,hm'⟩ := hm hω i
  simpa only [hm'] using ha a ha'

/-- Direct form for the other concrete Palm API, `DiscretePalm.Shift.equiv`. -/
theorem ae_rootArrow_of_shift (S : DiscretePalm.Shift τ (fun _ : Fin 3 => {ω | 0 ∈ (D ω).active}))
    (hm : ∀ᵐ ω ∂μ, 0 ∈ (D ω).active → ∀ i, S.next (ω,i) = rootNext D (ω,i)) :
    ∀ᵐ ω ∂μ, RootArrow τ D S.equiv ω := by
  filter_upwards [hm] with ω h hω i
  simpa only [h hω i] using S.equiv_apply_of_active (i := i) hω

omit [MeasurableSpace Ω] in
/-- Forgetting a slot recentering recovers the literal rank jump, *including its sign*;
forgetting the rank recentering recovers the destination slot. -/
theorem next_at_root {ω : Ω} {e : Equiv.Perm (Live (D ω))} (he : MatchesRaw (D ω) e)
    (t : Live (D ω)) (h : Rebase (D (τ t.val.1 ω)) (D ω) t.val.1) :
    (rootNext D (rootAt τ ω t)).1 + t.val.1 = (e t).val.1 ∧
    (rootNext D (rootAt τ ω t)).2 = (e t).val.2 := by
  have hm : move t.val.1 (rootNext D (rootAt τ ω t)) = (e t).val := by
    simpa only [rootNext, rootAt, move, zero_add, Prod.mk.eta, he t] using h.step (0,t.val.2)
  have hi := congrArg Prod.snd hm
  exact ⟨congrArg Prod.fst hm,hi⟩

/-- One conull area assertion works for every active token, also if `e` is only
constructed using the good sample (or there is no permutation on malformed samples). -/
theorem ae_trace (hτ : ∀ q, MeasurePreserving (τ q) μ μ)
    (hadd : ∀ q v ω, τ (q+v) ω = τ v (τ q ω))
    (hr : ∀ q, ∀ᵐ ω ∂μ, Rebase (D (τ q ω)) (D ω) q)
    (ha : ∀ᵐ ω ∂μ, RootArrow τ D E ω) :
    ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e →
      Trace e E.toEquiv (rootAt τ ω) (obs D) := by
  have hall : ∀ᵐ ω ∂μ, ∀ q, RootArrow τ D E (τ q ω) :=
    ae_all_iff.mpr fun q => (hτ q).quasiMeasurePreserving.ae ha
  filter_upwards [hall,ae_all_iff.mpr hr] with ω harr hcov e he
  constructor
  · intro t
    obtain ⟨hp,hi⟩ := next_at_root he t (hcov t.val.1)
    have ha' := harr t.val.1 ((hcov t.val.1).active.mpr t.property) t.val.2
    change E (rootAt τ ω t) = (τ (rootNext D (rootAt τ ω t)).1 (τ t.val.1 ω),
      (rootNext D (rootAt τ ω t)).2) at ha'
    change E (rootAt τ ω t) = rootAt τ ω (e t)
    rw [ha', ← hadd, add_comm t.val.1, hp, hi, rootAt]
  · intro t j
    have hp := (next_at_root he t (hcov t.val.1)).1
    rw [← hp, coord_add, add_sub_cancel_right]; rfl

/-- Direct adapter for the recentered forward half of
`Palm.Tiles.Transport.arrows_all_roots` when tiles are indexed by `(i,d,j)`.
`hm` only tests the event at the *known raw edge* (it can for instance be a `Next`
bit read in the shifted code). No law for inverse displacements is assumed. -/
theorem ae_trace_of_recentered {B : Fin 3 → Cell → Fin 3 → Set Ω}
    (har : ∀ᵐ ω ∂μ, ∀ q i v j, τ q ω ∈ B i v j → E (τ q ω,i) = (τ (q+v) ω,j))
    (hm : ∀ᵐ ω ∂μ, ∀ t : Live (D ω), let u := (D ω).step t.val
      τ t.val.1 ω ∈ B t.val.2 (u.1-t.val.1) u.2)
    (hr : ∀ q, ∀ᵐ ω ∂μ, Rebase (D (τ q ω)) (D ω) q) :
    ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e →
      Trace e E.toEquiv (rootAt τ ω) (obs D) := by
  filter_upwards [har,hm,ae_all_iff.mpr hr] with ω ha hm' hcov e he
  constructor
  · intro t
    have h := ha _ _ _ _ (hm' t)
    change E (rootAt τ ω t) = rootAt τ ω (e t)
    simpa only [rootAt, he t, add_sub_cancel] using h
  · intro t j
    rw [← (next_at_root he t (hcov t.val.1)).1,coord_add,add_sub_cancel_right]; rfl

/-- `Palm.law_eq_sum` from #17 (restricted area times a Dirac per role) is precisely the
#1 occurrence intensity used below; there is no factor of three missing. -/
theorem law_eq_palm [SFinite μ] {A : Fin 3 → Set Ω} {π : Measure (Ω × Fin 3)}
    (h : π = Measure.sum (fun i => (μ.restrict (A i)).prod (Measure.dirac i))) :
    π = DiscretePalm.palm μ A := by simp only [h, DiscretePalm.palm, Measure.prod_dirac]

/-- Lift a conull test for any Palm law with the same null sets as the occurrence law.
Does not require measurability of the test, nor a common buffer across space. -/
theorem ae_all_live {π : Measure (Ω × Fin 3)}
    (hπ : ae π = ae (DiscretePalm.palm μ (fun _ : Fin 3 => {ω | 0 ∈ (D ω).active})))
    (hA : MeasurableSet {ω | 0 ∈ (D ω).active}) (hτ : ∀ q, MeasurePreserving (τ q) μ μ)
    (hr : ∀ q, ∀ᵐ ω ∂μ, Rebase (D (τ q ω)) (D ω) q)
    {P : Ω × Fin 3 → Prop} (hp : ∀ᵐ u ∂π, P u) :
    ∀ᵐ ω ∂μ, ∀ t : Live (D ω), P (rootAt τ ω t) := by
  rw [hπ] at hp
  filter_upwards [DiscretePalm.ae_all_shifts hτ (fun _ => hA) hp,ae_all_iff.mpr hr] with ω h r t
  exact h _ _ ((r _).active.mpr t.property)

/-- Root-observable measurability uses only the measurable total raw code. -/
theorem measurable_rootNext (h : RawObservable D) : Measurable (rootNext D) :=
  measurable_from_prod_countable_left fun i => h.step (0,i)

theorem measurable_obs (h : RawObservable D) (j : Fin 2) : Measurable (obs D j) :=
  (measurable_of_countable (f := fun p : Cell => coord p j)).comp (measurable_rootNext h).fst

end Area

section Signed
variable {α : Type*} {active : Cell → Prop} {e : Equiv.Perm (V active)} {E : Equiv.Perm α}
    {L : V active → α} {φ : Fin 2 → α → ℝ}

/-- Ordinary powers of the two permutations correspond. -/
theorem Trace.pow_root (h : Trace e E L φ) (n : ℕ) (t : V active) :
    L ((e ^ n) t) = (E ^ n) (L t) := by
  have h' : Function.Semiconj L e E := fun t => (h.arrow t).symm
  simpa only [Equiv.Perm.coe_pow] using h'.iterate_right n t

/-- Bilateral powers correspond, even when distinct physical tokens have the same section. -/
theorem Trace.zpow_root (h : Trace e E L φ) (k : ℤ) (t : V active) :
    L ((e ^ k) t) = (E ^ k) (L t) := by
  cases k with
  | ofNat n => exact h.pow_root n t
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    apply (E ^ (n+1)).injective
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
      (h.pow_root (n+1) ((e^(n+1)).symm t)).symm

/-- Exact displacement from the marked root for *every* integer time, not just an estimate
from a law of large numbers. Uses the signed primitive with first backward term at `-1`. -/
theorem Trace.displacement (h : Trace e E L φ) (t : V active) (j : Fin 2) (k : ℤ) :
    coord ((e ^ k) t).val.1 j - coord t.val.1 j = signedBirkhoffSum E (φ j) k (L t) := by
  have hs (m : ℤ) : coord ((e ^ (m+1)) t).val.1 j - coord ((e ^ m) t).val.1 j =
      φ j ((E ^ m) (L t)) := by
    rw [add_comm m, zpow_add, Equiv.Perm.mul_apply, zpow_one, ← h.zpow_root]
    exact h.jump _ _
  simpa only [zpow_zero, Equiv.Perm.one_apply] using
    sub_eq_signedBirkhoffSum_of_succ_sub E (φ j) (L t) (fun m => coord ((e ^ m) t).val.1 j) hs k

/-- Rebase the rank displacement at an arbitrary (also negative) sample-clock time. -/
theorem Trace.clock_displacement (h : Trace e E L φ) (i : Orbit e) (a k : ℤ) (j : Fin 2) :
    coord (clock e i (a+k)).val.1 j - coord (clock e i a).val.1 j =
      signedBirkhoffSum E (φ j) k (L (clock e i a)) := by
  rw [clock_add]; exact h.displacement ..

end Signed

/-- The *total* raw array and the active permutation have literally the same future. -/
theorem future_eq {d : Raw} {e : Equiv.Perm (Live d)} (he : MatchesRaw d e) (t : Live d) (n : ℕ) :
    d.future t.val n = ((e ^ n) t).val.1 := by
  have h : Function.Semiconj Subtype.val e d.step := he
  exact (congrArg Prod.fst (h.iterate_right n t)).symm

section Limits
variable {α : Type*} [MeasurableSpace α] {π : Measure α} {E : α ≃ᵐ α} {φ : Fin 2 → α → ℝ}

/-- Unscaled slope pair at the rooted occurrence, with the actual MarkClock versions. -/
noncomputable def slopes (π : Measure α) (E : α ≃ᵐ α) (φ : Fin 2 → α → ℝ) (u : α) : ℝ × ℝ :=
  (MarkClock.slope π E (φ 0) u,MarkClock.slope π E (φ 1) u)

/-- Both signed Birkhoff limits for one observable, in MarkClock notation. -/
def Limits (π : Measure α) (E : α ≃ᵐ α) (f : α → ℝ) (u : α) : Prop :=
  ∀ l ∈ ({atTop,atBot} : Set (Filter ℤ)),
    Tendsto (fun k : ℤ => signedBirkhoffSum E.toEquiv f k u / (k : ℝ)) l (𝓝 (MarkClock.slope π E f u))

/-- The source of both limits is the actual pointwise Birkhoff theorem. -/
theorem ae_limits [IsFiniteMeasure π] (hE : MeasurePreserving E π π) {f : α → ℝ} (hf : Integrable f π) :
    ∀ᵐ u ∂π, Limits π E f u := by
  filter_upwards [signedBirkhoffSum_slopes π E hE hf] with u hu l hl
  rcases hl with rfl | hl
  · exact hu.1
  · obtain rfl : l = atBot := hl; exact hu.2

/-- Palm convergence yields convergence of actual future ranks, and thus identifies the
canonical limsup rate rather than positing a choice of velocity. -/
theorem Trace.drifts {d : Raw} {e : Equiv.Perm (Live d)} {L : Live d → α}
    (h : Trace e E.toEquiv L φ) (he : MatchesRaw d e) (t : Live d)
    (hc : ∀ j, Limits π E (φ j) (L t)) :
    Drifts (d.future t.val) t.val.1 (slopes π E φ (L t)) := by
  have hn (j : Fin 2) : Tendsto (fun n : ℕ => (coord (d.future t.val n) j - coord t.val.1 j) / n)
      atTop (𝓝 (MarkClock.slope π E (φ j) (L t))) := by
    have h' := (hc j atTop (by simp)).comp (tendsto_natCast_atTop_atTop (R := ℤ))
    change Tendsto (fun n : ℕ => signedBirkhoffSum E.toEquiv (φ j) (n : ℤ) (L t) / ((n : ℤ) : ℝ)) _ _ at h'
    simpa only [← h.displacement, zpow_natCast, Int.cast_natCast, future_eq he] using h'
  exact ⟨hn 0,hn 1⟩

/-- Consume a proved all-root trace for *any* chosen version of the two Palm observables.
This is the common limit endpoint for the recentered and origin-arrow adapters. -/
theorem ae_drifts_rate_of_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → Raw} {τ : Cell → Ω → Ω}
    {E : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)} {π : Measure (Ω × Fin 3)} [IsFiniteMeasure π] {φ : Fin 2 → Ω × Fin 3 → ℝ}
    (hE : MeasurePreserving E π π) (hi : ∀ j, Integrable (φ j) π)
    (hπ : ae π = ae (DiscretePalm.palm μ (fun _ : Fin 3 => {ω | 0 ∈ (D ω).active})))
    (hA : MeasurableSet {ω | 0 ∈ (D ω).active}) (hτ : ∀ q, MeasurePreserving (τ q) μ μ)
    (hr : ∀ q, ∀ᵐ ω ∂μ, Rebase (D (τ q ω)) (D ω) q)
    (htr : ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e → Trace e E.toEquiv (rootAt τ ω) φ) :
    ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e → ∀ t : Live (D ω),
      Drifts ((D ω).future t.val) t.val.1 (slopes π E φ (rootAt τ ω t)) ∧
      (D ω).rate t.val = slopes π E φ (rootAt τ ω t) := by
  have hc := ae_all_live hπ hA hτ hr (ae_all_iff.mpr fun j => ae_limits hE (hi j))
  filter_upwards [htr,hc] with ω ht hl e he t
  have hd := (ht e he).drifts he t (hl t)
  exact ⟨hd,(D ω).rate_eq hd⟩

/-- A simultaneous conull statement for the full area array, including roots at nonzero
sites and all three slots. `e` is only quantified after obtaining the conull sample. -/
theorem ae_drifts_rate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {D : Ω → Raw} {τ : Cell → Ω → Ω}
    {E : (Ω × Fin 3) ≃ᵐ (Ω × Fin 3)} {π : Measure (Ω × Fin 3)} [IsFiniteMeasure π]
    (hE : MeasurePreserving E π π) (hi : ∀ j, Integrable (obs D j) π)
    (hπ : ae π = ae (DiscretePalm.palm μ (fun _ : Fin 3 => {ω | 0 ∈ (D ω).active})))
    (hA : MeasurableSet {ω | 0 ∈ (D ω).active}) (hτ : ∀ q, MeasurePreserving (τ q) μ μ)
    (hadd : ∀ q v ω, τ (q+v) ω = τ v (τ q ω))
    (hr : ∀ q, ∀ᵐ ω ∂μ, Rebase (D (τ q ω)) (D ω) q)
    (ha : ∀ᵐ ω ∂μ, RootArrow τ D E ω) :
    ∀ᵐ ω ∂μ, ∀ e : Equiv.Perm (Live (D ω)), MatchesRaw (D ω) e → ∀ t : Live (D ω),
      Drifts ((D ω).future t.val) t.val.1 (slopes π E (obs D) (rootAt τ ω t)) ∧
      (D ω).rate t.val = slopes π E (obs D) (rootAt τ ω t) :=
  ae_drifts_rate_of_trace hE hi hπ hA hτ hr (ae_trace hτ hadd hr ha)

end Limits
end Erdos104.PalmTrace
