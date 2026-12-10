import Submission.E101.Camera.Breadth

/-! # A camera-safe variant of the stationary table selection

`Breadth.Tables` by itself does not promise its existential `z` lies in
any prescribed conull event. Nor does an abstract `Breadth.Model` come
with a real camera. Keep the event at the **same witness** in the finite
selection, using the conull-locus parameter of `dense_crops`.
-/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process Stationary MeasureTheory Finset Filter
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m r : ℕ}

/-- Ordinary `Tables`, plus a property at the chosen sample *and mask*. -/
def TablesWith (M : Model k m μ gap X) (r : ℕ) (good : Ω → Keep.Bits → Prop) : Prop :=
  ∃ (σ : Equiv.Perm Role) (α : k), α ≠ 0 ∧ 1-α ≠ 0 ∧ ∃ δ > (0:ℝ), ∃ B > (0:ℝ),
    ∀ᶠ n : ℕ in atTop, ∃ z b P, good z b ∧ Nonempty (Special gap ((X z).mask b) (M.q z) σ α r n P) ∧
      δ*n^2 ≤ (P.card:ℝ) ∧ ((Core.names (Core.table n ((X z).mask b)) P).card:ℝ) ≤ B*n

variable {M : Model k m μ gap X}

omit [Countable k] in
theorem TablesWith.forget {good : Ω → Keep.Bits → Prop} (H : TablesWith M r good) : Tables M r := by
  obtain ⟨σ,α,ha,hb,δ,hd,B,hB,crops⟩ := H
  refine ⟨σ,α,ha,hb,δ,hd,B,hB,?_⟩
  filter_upwards [crops] with n ⟨z,b,P,_,h⟩; exact ⟨z,b,P,h⟩

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

/-- Adapted `Breadth.hyper_tables`. Freeze **before** the finite crop;
intersect the prescribed event with the instance data *before* choosing
`z`. No change to any a.e. assertion at an already chosen point. -/
theorem hyper_tables_with (hg : 0 < gap) (H : Hyper M r) (good : Ω → Keep.Bits → Prop)
    (event : ∀ᵐ z ∂μ, ∀ b, good z b) : TablesWith M r good := by
  obtain ⟨σ,α,ed,ha,hb,mass⟩ := freeze H
  let B := calibratedCut σ α mass
  let N := B.model M
  let b := mark (At M σ α)
  obtain ⟨δ,hδ,K,hK,crops⟩ := dense_crops B.drawing hg
  refine ⟨σ,α,ha,hb,δ,hδ,K,hK,?_⟩
  filter_upwards [crops] with n hn
  have allData := H.covector.and (H.rank.and (H.codim.and (N.pairs.and (N.names.and (N.centers.and (N.drawing.valid.and N.drawing.liftable))))))
  obtain ⟨z,⟨ok,⟨f,hf,port⟩,rank,dim,pair,named,center,v,lift⟩,P,sub,hsize,hwidth⟩ := hn _ (event.and allData)
  have live p (hp : p ∈ P) := (Core.mem_liveRows.mp (sub hp)).2
  have row p (hp : p ∈ P) : At M σ α z p := mark_read.mp (Code.mask_live_iff.mp (live p hp)).1
  refine ⟨z,b z,P,ok _,⟨⟨sub,v,lift,named,M.carrier z,H.space z,f,rank,dim,hf,
    fun p hp j => mem_rowSpan (q := M.q z) (p := p) (row p hp).1 (mem_univ j),?_,fun p hp => (row p hp).2,
    fun p hp => pair p (live p hp),fun p hp t ht => center p t (live p hp) (live t ht)⟩⟩,hsize,hwidth⟩
  intro p hp i; rw [slots,port p (row p hp).1,←ed,σ.injective.eq_iff]

end
end E101.Bridge.Direction
