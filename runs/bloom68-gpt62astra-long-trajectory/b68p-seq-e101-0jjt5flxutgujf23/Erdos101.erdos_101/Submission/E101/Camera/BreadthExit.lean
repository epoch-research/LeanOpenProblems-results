import Submission.E101.Camera.BreadthFreeze

/-! # The finite one-role-hyperplane table

The fourth name gives the **direction** of a difference. `separate_offset`
verifies the extra incidence hypothesis used by the finite direction lemma:
different rows on the same direction occupy different parallel affine lines.
No assertion that the difference length is a wire label, or that the private
labels survive in the cap lift. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Finset Function Filter
open scoped Classical
noncomputable section
variable {k : Subfield ℝ} {m r n : ℕ} {σ : Equiv.Perm Role} {α : k}

structure Special (gap : ℝ) (x : Code) (q : Flag → V k m) (σ : Equiv.Perm Role) (α : k) (r n : ℕ) (P : Finset Cell) where
  source : P ⊆ Core.liveRows n x
  valid : Valid gap x
  lift : PatchLiftable x
  named (i j : Flag) : x.live i.1 = true → x.live j.1 = true → (RayEq (q i) (q j) ↔ x.same i j = true)
  E : Flat k m
  S : Flat k m
  covector : V k m →ₗ[k] k
  rank : finrank k E = r
  codim : finrank k S + 1 = r
  kernel : E ⊓ LinearMap.ker covector = S
  in_E (p) : p ∈ P → ∀ j, q (p,j) ∈ E
  zero (p) : p ∈ P → ∀ i, covector (slots q σ p i) = 0 ↔ i = 3
  frame (p) : p ∈ P → Frame (slots q σ p) α
  pair (p) : p ∈ P → ∀ a b : Role, a ≠ b → LinearIndependent k ![q (p,a),q (p,b)] ∧
    pencil q p = span k (Set.range ![q (p,a),q (p,b)])
  center : Set.InjOn (pencil q) P

namespace Special
variable {gap : ℝ} {x : Code} {q : Flag → V k m} {P : Finset Cell} (T : Special gap x q σ α r n P)

include T in
theorem listed {p : Cell} (hp : p ∈ P) (a : Role) : repOf x (p,a) ∈ Core.names (Core.table n x) P :=
  Core.mem_names.mpr ⟨p,hp,Core.mem_table.mpr ⟨(Core.mem_liveRows.mp (T.source hp)).1,a,rfl⟩⟩

abbrev normal (p : Cell) (i : Role) := aff T.covector (slots q σ p i)
include T

theorem normalized {p : Cell} (hp : p ∈ P) : T.normal p 2 = α • T.normal p 0 + (1-α) • T.normal p 1 ∧
    RayEq (T.normal p 1-T.normal p 0) (slots q σ p 3) :=
  (T.frame p hp).read T.covector (fun h => (by decide : (0:Role) ≠ 3) ((T.zero p hp 0).mp h)) ((T.zero p hp 3).2 rfl)

/-- No two outsider labels coalesce in the normalization. Conversely, it is
one reading per name, independent of which occurrence was used. -/
theorem normal_eq_iff {p t : Cell} (hp : p ∈ P) (ht : t ∈ P) {i j : Role} (hi : i ≠ 3) (hj : j ≠ 3) :
    T.normal p i = T.normal t j ↔ x.same (p,σ i) (t,σ j) = true := by
  rw [← T.named _ _ (Core.mem_liveRows.mp (T.source hp)).2 (Core.mem_liveRows.mp (T.source ht)).2]
  refine ⟨fun h => ?_,fun h => aff_named h⟩
  have a := aff_ray (mt (T.zero p hp i).mp hi); have b := aff_ray (mt (T.zero t ht j).mp hj)
  exact ray_trans (ray_symm a) (h ▸ b : RayEq (T.normal p i) (slots q σ t j))

theorem direction_eq_iff {p t : Cell} (hp : p ∈ P) (ht : t ∈ P) :
    RayEq (T.normal p 1-T.normal p 0) (T.normal t 1-T.normal t 0) ↔ x.same (p,σ 3) (t,σ 3) = true := by
  rw [← T.named _ _ (Core.mem_liveRows.mp (T.source hp)).2 (Core.mem_liveRows.mp (T.source ht)).2]
  have a := (T.normalized hp).2; have b := (T.normalized ht).2
  exact ⟨fun h => ray_trans (ray_symm a) (ray_trans h b),fun h => ray_trans a (ray_trans h (ray_symm b))⟩

/-- Quotient by the *one given direction* separates its actual supporting
lines. Pair uniqueness in an abstract colored graph would not suffice. -/
theorem separate_offset {p t : Cell} (hp : p ∈ P) (ht : t ∈ P) (dir : RayEq (slots q σ p 3) (slots q σ t 3))
    (offset : T.normal p 0 - T.normal t 0 ∈ span k {slots q σ t 3}) : p = t := by
  let L := pencil q t
  have d : slots q σ t 3 ∈ L := subset_span ⟨σ 3,rfl⟩
  have s : span k {slots q σ t 3} ≤ L := (span_singleton_le_iff_mem ..).2 d
  have ht₀ : T.normal t 0 ∈ L := L.smul_mem _ (subset_span ⟨σ 0,rfl⟩)
  have hp₀ : T.normal p 0 ∈ L := by simpa only [sub_add_cancel] using L.add_mem (s offset) ht₀
  have non : (σ 0) ≠ σ 3 := σ.injective.ne (by decide)
  have src := T.pair p hp (σ 0) (σ 3) non
  have dst := T.pair t ht (σ 0) (σ 3) non
  have le := pencil_le src.2 ((ray_mem_iff (aff_ray (mt (T.zero p hp 0).mp (by decide))) L).1 hp₀) ((ray_mem_iff dir L).2 d)
  apply T.center hp ht; apply Submodule.eq_of_le_of_finrank_le le
  change finrank k (pencil q t) ≤ finrank k (pencil q p)
  rw [src.2,dst.2,finrank_span_eq_card src.1,finrank_span_eq_card dst.1]

/-- A *single joint* cap drawing of all these assigned cells, with no
private arithmetic reading or private hyperplane imposed on the lift. -/
theorem lift_table (ε : ℝ) (he : 0 < ε) : Nonempty (ApproxPatchLift x P ε) :=
  T.lift P (fun _ hp => (Core.mem_liveRows.mp (T.source hp)).2) ε he

end Special

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable [Countable k] (M : Model k m μ gap X)

/-- A single public coefficient and role order on unbounded dense crops
using at most `B n` actual names. `b` only deletes rows of `X z`. -/
def Tables (r : ℕ) : Prop := ∃ (σ : Equiv.Perm Role) (α : k), α ≠ 0 ∧ 1-α ≠ 0 ∧
  ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ z b P,
    Nonempty (Special gap ((X z).mask b) (M.q z) σ α r n P) ∧ δ*n^2 ≤ (P.card:ℝ) ∧
    ((Core.names (Core.table n ((X z).mask b)) P).card:ℝ) ≤ B*n

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] {M}

theorem hyper_tables (hg : 0 < gap) (H : Hyper M r) : Tables M r := by
  obtain ⟨σ,α,ed,ha,hb,mass⟩ := freeze H
  let B := calibratedCut σ α mass
  let N := B.model M
  let b := mark (At M σ α)
  obtain ⟨δ,hδ,K,hK,crops⟩ := dense_crops B.drawing hg
  refine ⟨σ,α,ha,hb,δ,hδ,K,hK,?_⟩
  filter_upwards [crops] with n hn
  have allData := H.covector.and (H.rank.and (H.codim.and (N.pairs.and (N.names.and (N.centers.and (N.drawing.valid.and N.drawing.liftable))))))
  obtain ⟨z,⟨⟨f,hf,port⟩,rank,dim,pair,named,center,v,lift⟩,P,sub,hsize,hwidth⟩ := hn _ allData
  have live p (hp : p ∈ P) := (Core.mem_liveRows.mp (sub hp)).2
  have good p (hp : p ∈ P) : At M σ α z p := mark_read.mp (Code.mask_live_iff.mp (live p hp)).1
  refine ⟨z,b z,P,⟨⟨sub,v,lift,named,M.carrier z,H.space z,f,rank,dim,hf,
    fun p hp j => mem_rowSpan (q := M.q z) (p := p) (good p hp).1 (mem_univ j),?_,fun p hp => (good p hp).2,
    fun p hp => pair p (live p hp),fun p hp t ht => center p t (live p hp) (live t ht)⟩⟩,hsize,hwidth⟩
  intro p hp i; rw [slots,port p (good p hp).1,← ed,σ.injective.eq_iff]

/-- Field-weld or special-table handoff. In the second branch the stationary
hyperplane and the finite private tables are both available. -/
theorem broad_or_exit (M : Model k m μ gap X) (hg : 0 < gap) : ∃ (C : Cut μ gap X) (r : ℕ), 2 ≤ r ∧
    (∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) = r) ∧
    (Broad (C.model M) (r-1) ∨ ∃ B : Cut C.law gap C.Y, Nonempty (Hyper (B.model (C.model M)) r) ∧ Tables (B.model (C.model M)) r) := by
  obtain ⟨C,r,hr,rank,h | ⟨B,⟨H⟩⟩⟩ := dichotomy M hg
  · exact ⟨C,r,hr,rank,Or.inl h⟩
  · exact ⟨C,r,hr,rank,Or.inr ⟨B,⟨H⟩,hyper_tables hg H⟩⟩

end
end E101.Camera.Breadth
