import Submission.E66FarCells
import Submission.E66TimeFar

/-! # The quarter split on the actual uncovered finset

The prefix and far batch form a literal far slice. The right menu contains only eras
occurring in `[n/2,n]`; even its deterministic prefix charge does not use the layout
of a nonoccurring neighbor. The central remainder is kept separately, since its rows
need not be disjoint.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps E66Far E66Certificate Finset Filter
open scoped Topology
namespace E66FarGlobal
attribute [local instance low] Classical.propDecidable

/-- The literal remainder for the joint near and priced-medium cuts. -/
def R (P : SitePlan) (few : ℕ → ℕ → Prop) (x : P.Master) (n : ℕ) : Finset ℕ :=
  ((P.host (P.shift x)).pool n) \ (leftnear P n n.log2 nearStart ∪ E66Medium.medium P n n.log2 few)

/-- Deterministic many-promotion sites. The quarter endpoint itself may be included
in both the prefix and this batch without any disjoint-cover assumption. -/
def far (P : SitePlan) (n k : ℕ) (few : ℕ → ℕ → Prop) :=
  (E66Medium.window P n k).filter (fun a ↦ ¬ few (P.era a) (P.era (n-a)))

theorem far_sub (P : SitePlan) (n k : ℕ) (few : ℕ → ℕ → Prop) : far P n k few ⊆ E66Medium.window P n k :=
  filter_subset ..

def rightEras (P : SitePlan) (n : ℕ) := (Icc (n/2) n).image P.era

def slice (P : SitePlan) (n k : ℕ) (few : ℕ → ℕ → Prop) (del : Deletion) (B : ℕ) : Slice :=
  ⟨E66Medium.quarter k,rightEras P n,cellBatch P n (far P n k few) del B⟩

variable {P : SitePlan} {n k M B : ℕ} {few : ℕ → ℕ → Prop} {del ctr : Deletion}

/-- A physical index proof, valid even at small targets, when the cuts cross. -/
theorem uncovered_sub (hn : n ∈ band k) (x : P.Master) : R P few x n ⊆
    (((P.host (P.shift x)).pool n) ∩ central P n) ∪ (slice P n k few del B).raw P n x := by
  intro a ha
  rw [R,E66Medium.band_log2 hn] at ha
  obtain ⟨hp,hx⟩ := mem_sdiff.mp ha
  have ho := (mem_filter.mp hp).2.1
  by_cases hc : a ∈ central P n
  · exact mem_union_left _ (mem_inter.mpr ⟨hp,hc⟩)
  apply mem_union_right
  simp only [Slice.raw,slice,cellBatch_sites]
  by_cases hq : a ≤ E66Medium.quarter k
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,hq⟩)
  have hmid : a < centralStart P n := lt_of_not_ge fun h ↦ hc (mem_Ico.mpr ⟨h,by omega⟩)
  have hnear : a < nearStart k := lt_of_not_ge fun h ↦ hx (mem_union_left _ (mem_Ico.mpr ⟨h,hmid⟩))
  have hw : a ∈ E66Medium.window P n k := mem_Ico.mpr ⟨by omega,lt_min hnear hmid⟩
  exact mem_union_right _ (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨hw,fun hf ↦
    hx (mem_union_right _ (mem_filter.mpr ⟨hw,hf⟩))⟩⟩)

/-- Common deterministic clock identifications, *not* probability or incidence data. -/
structure CalendarOK (P : SitePlan) (C : E66Time.Calendar) (level : ℕ → ℕ) : Prop where
  era : P.era = C.era
  period : ∀ t, (P.layout t).period = C.Q t
  geometry : C.Geometry (E66Time.width level)
  level_le : ∀ r, level r ≤ r
  mono : Monotone level
  grows : Tendsto level atTop atTop
  pieces : E66Time.PolyBound (E66Time.pieces level)
  epochs : E66Time.PolyBound C.N
  waits : E66Time.PolyBound C.L
  space : ∀ᶠ r in atTop, (r+1)^4 ≤ C.L r

/-- A cell supplier need only prove candidate counts for the actual independent *row
arguments*, and unit/saving statements for the actual old erasure. Right bounds concern
only the represented half-window. Old tag counts use the **old** round. Central `ctr`
can be arbitrary (in particular empty); no units or product needed there. -/
structure Cells (P : SitePlan) (C : E66Time.Calendar) (level tags : ℕ → ℕ) (n k : ℕ)
    (few : ℕ → ℕ → Prop) (ctr del : Deletion) (M B : ℕ) : Prop where
  regular : ∀ b ∈ Icc (n/2) n, (P.layout (P.era b)).Regular
  rightTags : ∀ b ∈ Icc (n/2) n, TagOK P M b
  centralCap : Cap P n (central P n) ctr (C_B P n (central P n) B)
  oldTags : ∀ a ∈ far P n k few, TagOK P (tags (E66Time.round C.N (P.era a))) a
  farCap : Cap P n (far P n k few) del (C_B P n (far P n k few) B)
  units : Units P n (far P n k few) del
  tested : ∀ d e, (cell P n (far P n k few) d e).Nonempty →
    (2:ℝ)^(6*E66Time.width level (E66Time.round C.N d.1)) ≤ testedProduct P d.1 (del d e)

variable {C : E66Time.Calendar} {level tags : ℕ → ℕ}

lemma CalendarOK.era_mono (h : CalendarOK P C level) : Monotone P.era := h.era ▸ C.era_mono

lemma CalendarOK.half (h : CalendarOK P C level) (t : ℕ) : (P.layout t).half = C.half t := by
  have he := Nat.pow_right_injective (by decide : 2 ≤ 2) (h.period t)
  change 2*(P.layout t).half = 2*C.half t at he
  omega

/-- The old macro code is the actual calendar age, in the finite *half-open* macro
range of that run. This is invoked only beyond the physical first cut. -/
lemma CalendarOK.mem_macros (h : CalendarOK P C level) {a : ℕ} (ha : C.cut 0 ≤ a) :
    P.idx (P.era a) a ∈ C.macros (P.era a) := by
  change a/(P.layout (P.era a)).period ∈ _
  rw [h.period,h.era]
  exact mem_Ico.mpr (h.geometry.macro_iff.mp (h.geometry.era_bounds ha))

theorem CalendarOK.eventually_right (h : CalendarOK P C level) :
    ∀ᶠ k in atTop, ∀ n ∈ band k, (rightEras P n).card ≤ 2 ∧
      ∀ t ∈ rightEras P n, E66Medium.quarter k ≤ 2^(P.layout t).half := by
  filter_upwards [E66TimeFar.right_menu h.geometry h.level_le h.grows h.pieces h.epochs h.waits h.space]
    with k hk n hn
  have H := hk n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
  let T := E66Medium.rightMenu P k
  have ht : rightEras P n ⊆ T := by
    rintro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    have hh := (H b (mem_Icc.mp hb).1 (mem_Icc.mp hb).2).1
    simpa only [T,E66Medium.rightMenu,mem_insert,mem_singleton,h.era,nearStart,E66Time.nearStart,depth,E66Time.depth] using hh
  refine ⟨(card_le_card ht).trans_eq (by simp [T,E66Medium.rightMenu]),?_⟩
  intro t ht
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  rw [h.half,h.era]; exact (H b (mem_Icc.mp hb).1 (mem_Icc.mp hb).2).2

lemma right_mem {a : ℕ} (ha : a < n-a) : P.era (n-a) ∈ rightEras P n :=
  mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,Nat.sub_le ..⟩)

/-- Explicit deterministic allowance at the central cut, with independent tag moduli. -/
def centralCost (M B : ℕ) := 4*B*M^2

theorem Cells.central_bound (c : Cells P C level tags n k few ctr del M B) (h : CalendarOK P C level)
    (ht : (rightEras P n).card ≤ 2) (x : P.Master) :
    (((P.host (P.shift x)).pool n) ∩ central P n).card ≤ centralCost M B := by
  have ho (a) (ha : a ∈ central P n) := ((mem_central_iff h.era_mono).mp ha).1
  refine (card_central h.era_mono (c.rightTags _ (mem_Icc.mpr ⟨le_rfl,Nat.div_le_self ..⟩))
    (fun a ha ↦ right_mem (ho a ha)) (fun a ha ↦ c.rightTags _ (mem_Icc.mpr ⟨by have := ho a ha; omega,Nat.sub_le ..⟩))
    (fun a ha ↦ period_mono_of_time h.geometry h.period (h.era_mono (ho a ha).le)) c.centralCap x).trans ?_
  calc _ ≤ B*((2*(2*M))*M) := by gcongr
       _ = centralCost M B := by unfold centralCost; ring

/-- One positive raw cap for all the old leaves. The `+1` lets the interface accept
zero caps, with no separate nonempty-case hypotheses. -/
def leafBound (M B : ℕ) := 4*M*B+1

theorem Cells.row_bound (c : Cells P C level tags n k few ctr del M B) (h : CalendarOK P C level)
    (ht : (rightEras P n).card ≤ 2) (d : Address) :
    ((cellBatch P n (far P n k few) del B).rowCap d) ≤ leafBound M B := by
  let S := far P n k few
  have ho (a) (ha : a ∈ S) := E66Medium.ordered (far_sub P n k few ha)
  have hR := card_rowNbr_le (d := d) (fun a ha _ ↦ right_mem (P := P) (ho a ha))
    (fun a ha _ ↦ c.rightTags _ (mem_Icc.mpr ⟨by have := ho a ha; omega,Nat.sub_le ..⟩))
    (fun a ha hd ↦ by rw [← hd]; exact period_mono_of_time h.geometry h.period (h.era_mono (ho a ha).le))
  rw [cellBatch_rowCap]
  apply (Nat.mul_le_mul_right B hR).trans
  exact (Nat.mul_le_mul_right B (Nat.mul_le_mul_right (2*M) ht)).trans (by unfold leafBound; ring_nf; omega)

end E66FarGlobal
