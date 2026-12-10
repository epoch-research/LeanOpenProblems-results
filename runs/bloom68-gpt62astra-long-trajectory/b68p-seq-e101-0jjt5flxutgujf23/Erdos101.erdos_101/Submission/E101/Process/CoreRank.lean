import Submission.E101.Process.CoreFlags
import Submission.E101.Process.CorePeel

/-! # One bound on all rerooted full-parent restrictions

No comparison of parent kernels across a translation is required: apply the
physical Gram theorem afresh to the transported table, with `t₀ = -g₁` and
the actual new offsets. Neither the Gram bound nor its ceiling depends on
radius, root, code, or list of slots.
-/
namespace E101.Process.Core
open Motion MeasureTheory Filter
noncomputable section

def rankCost (gap B θ : ℝ) : ℝ :=
  (2*B*(2*(2*(1 : ℝ))^2) / (gap^2 * θ^3 * (1/Real.sqrt (1+(1 : ℝ)^2))^2 / 512))^2

def rankBound (gap B θ : ℝ) : ℕ := ⌈rankCost gap B θ⌉₊

/-- Exact in the old code at *every* integer root, including on the failure
branch (the only supported test there has empty domain). -/
theorem translated_rank {gap B θ : ℝ} (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ)
    (n : ℕ) (x : Code) (g : Cell) {T : Type*} (slots : T → FlagSlot)
    (kept : ∀ i, g + (slots i).1.1 ∈ crop gap B θ n x) :
    restrictionRank (flagRows (Code.shift g x)) slots ≤ rankBound gap B θ := by
  classical
  by_cases h : Pass gap B θ n x
  · let S := crop gap B θ n x
    have hS : S ⊆ liveRows n x := crop_sub hθ.le ..
    let C := flagCore h.1 hS g
    let s (i : T) : S := ⟨g + (slots i).1.1,kept i⟩
    have hn : 0 < (n : ℝ) := by
      by_contra! e; have z : (n : ℝ) = 0 := le_antisymm e n.cast_nonneg
      have := h.2.1; rw [z,mul_zero] at this; norm_num at this
    have hr := C.visible_witnessRank (h.1.shift g).nameLaw s (fun i => (slots i).1.2) (fun i => (slots i).2)
      (R := n) (B := B) (s₀ := 1) (V := 1) (Δ := gap) (t₀ := -(g.1 : ℝ))
      hn h.2.1 zero_lt_one hg zero_le_one
      (by rw [Fintype.card_coe]; exact crop_name_bound hB.le hθ.le ..)
      (core_time h.1 hS g) (fun i => by rw [core_speed]; exact speed_bound x i)
      (core_port h.1 hS g) (fun i => by rw [marks_card]; exact crop_rich hθ.le n x i i.property)
      (core_separated h.1 hS g)
    have he : (fun i => ((C.cell (s i),(slots i).1.2),(slots i).2)) = slots := by
      funext i; simp [C,flagCore,s]
    rw [he] at hr
    exact Nat.cast_le.mp (hr.trans (Nat.le_ceil (rankCost gap B θ)))
  · let _ : IsEmpty T := ⟨fun i => Finset.notMem_empty _ (crop_of_fail h ▸ kept i)⟩
    have hz : restrictionRank (flagRows (Code.shift g x)) slots = 0 := Module.finrank_eq_zero_of_subsingleton ..
    rw [hz]; exact Nat.zero_le _

/-- Index all finite witness lists in one countable family, including repeated
roles, both scalar components and the empty list. -/
abbrev Test := (m : ℕ) × (Fin m → FlagSlot)

def testCells (q : Test) : List Cell := List.ofFn fun i => (q.2 i).1.1

def Good {Ω : Type*} (X : Ω → Code) (r : ℕ) (q : Test) : Set Ω :=
  {z | restrictionRank (flagRows (X z)) q.2 ≤ r}

theorem measurableSet_good {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code} (hX : Measurable X) (r : ℕ) (q : Test) :
    MeasurableSet (Good X r q) := measurableSet_le ((measurable_flagRestrictionRank q.2).comp hX) measurable_const

/-- One conull event for all scales, roots, and tests, in the action on the
actual base (not a law conditioned on passing the crop). -/
theorem ae_translated_rank {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω}
    {gap B θ : ℝ} {X : Ω → Code} (D : IsDrawing μ gap X) (hg : 0 < gap) (hB : 0 < B) (hθ : 0 < θ) :
    ∀ᵐ z ∂μ, ∀ (n : ℕ) (g : Cell) (q : Test),
      (∀ p ∈ testCells q, g+p ∈ crop gap B θ n (X z)) → g +ᵥ z ∈ Good X (rankBound gap B θ) q := by
  filter_upwards [ae_all_iff.mpr D.equivariant] with z hz n g q h
  change restrictionRank (flagRows (X (g +ᵥ z))) q.2 ≤ _
  rw [hz]
  apply translated_rank hg hB hθ n (X z) g q.2
  exact (List.forall_mem_ofFn_iff (f := fun i => (q.2 i).1.1)
    (P := fun p => g+p ∈ crop gap B θ n (X z))).mp h

end
end E101.Process.Core
