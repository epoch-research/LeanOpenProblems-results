import Submission.E101.Process.WireSum

/-! # Weighted intercept strips

All strips concern intercepts in the current lab. Under a general shift the
test shears; for a vertical shift whole half-open bins just reindex. The
finite and infinite partitions below are exact, including integer endpoints.
-/

namespace E101.Process
open Set
open scoped Classical ENNReal
noncomputable section

/-- Count only representatives with intercept in `s`, retaining their weights. -/
def wireStrip (x : Code) (s : Set ℝ) (w : Flag → ℝ≥0∞) : ℝ≥0∞ :=
  wireSum x fun i ↦ if x.off i ∈ s then w i else 0

def unitStrip (x : Code) (k : ℤ) (w : Flag → ℝ≥0∞) : ℝ≥0∞ :=
  wireStrip x (Ico (k : ℝ) (k + 1)) w

@[fun_prop] theorem measurable_wireStrip {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code}
    (hX : Measurable X) {s : Set ℝ} (hs : MeasurableSet s) {w : Ω → Flag → ℝ≥0∞}
    (hw : ∀ i, Measurable fun z ↦ w z i) : Measurable fun z ↦ wireStrip (X z) s (w z) :=
  measurable_wireSum hX fun i ↦ Measurable.ite (hs.preimage ((Code.measurable_off i).comp hX)) (hw i) measurable_const

@[fun_prop] theorem measurable_unitStrip {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Code}
    (hX : Measurable X) (k : ℤ) {w : Ω → Flag → ℝ≥0∞} (hw : ∀ i, Measurable fun z ↦ w z i) :
    Measurable fun z ↦ unitStrip (X z) k (w z) := measurable_wireStrip hX measurableSet_Ico hw

theorem wireStrip_shift {x : Code} (h : NameLaw x) (g : Cell) (s : Set ℝ) {u w : Flag → ℝ≥0∞}
    (hw : ∀ i : Rep (Code.shift g x), u i = w (h.shiftRepEquiv g i)) :
    wireStrip (Code.shift g x) s u =
      wireSum x (fun j ↦ if x.off j + x.vel j * (g.1 : ℝ) - (g.2 : ℝ) ∈ s then w j else 0) := by
  apply wireSum_shift h g; intro i; rw [h.shiftRepEquiv_off, hw]

theorem wireStrip_shift_vertical {x : Code} (h : NameLaw x) (b : ℤ) (s : Set ℝ) {u w : Flag → ℝ≥0∞}
    (hw : ∀ i : Rep (Code.shift (0,b) x), u i = w (h.shiftRepEquiv (0,b) i)) :
    wireStrip (Code.shift (0,b) x) s u = wireStrip x ((fun t ↦ t - (b : ℝ)) ⁻¹' s) w := by
  rw [wireStrip_shift h (0,b) s hw]; simp [wireStrip]

theorem unitStrip_shift_vertical {x : Code} (h : NameLaw x) (b k : ℤ) {u w : Flag → ℝ≥0∞}
    (hw : ∀ i : Rep (Code.shift (0,b) x), u i = w (h.shiftRepEquiv (0,b) i)) :
    unitStrip (Code.shift (0,b) x) k u = unitStrip x (k + b) w := by
  unfold unitStrip; rw [wireStrip_shift_vertical h b _ hw]; congr 1; ext t
  simp only [Set.mem_preimage, mem_Ico, Int.cast_add]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem unitStrip_eq_floor (x : Code) (k : ℤ) (w : Flag → ℝ≥0∞) :
    unitStrip x k w = wireSum x (fun i ↦ if ⌊x.off i⌋ = k then w i else 0) := by
  simp only [unitStrip, wireStrip, Int.floor_eq_iff, mem_Ico]

/-- Tonelli partition of an arbitrary marking, with no finite mass assumption. -/
theorem wireSum_eq_tsum_unitStrip (x : Code) (w : Flag → ℝ≥0∞) :
    wireSum x w = ∑' k : ℤ, unitStrip x k w := by
  simp only [unitStrip_eq_floor, ← wireSum_tsum]
  apply wireSum_congr; intro i; exact (tsum_ite_eq' ⌊x.off i⌋ (fun _ ↦ w i)).symm

/-- Includes empty/reversed slabs and bins at negative heights. -/
theorem wireStrip_Ico_eq_sum_unitStrip (x : Code) (a b : ℤ) (w : Flag → ℝ≥0∞) :
    wireStrip x (Ico (a : ℝ) (b : ℝ)) w = ∑ k ∈ Finset.Ico a b, unitStrip x k w := by
  simp only [unitStrip_eq_floor, ← wireSum_finsetSum, wireStrip]
  apply wireSum_congr; intro i
  rw [Finset.sum_ite_eq (Finset.Ico a b) ⌊x.off i⌋ (fun _ ↦ w i)]
  simp only [mem_Ico, Finset.mem_Ico, Int.le_floor, Int.floor_lt]

/-- Natural-height version for vertical Birkhoff sums. The base strip at each
translated origin can be marked independently, provided its weights transport. -/
theorem wireStrip_Ico_eq_sum_vertical {x : Code} (h : NameLaw x) (n : ℕ)
    (w : Flag → ℝ≥0∞) (u : ℕ → Flag → ℝ≥0∞)
    (hu : ∀ k < n, ∀ i : Rep (Code.shift (0,(k : ℤ)) x), u k i = w (h.shiftRepEquiv (0,(k : ℤ)) i)) :
    wireStrip x (Ico 0 (n : ℝ)) w = ∑ k ∈ Finset.range n, unitStrip (Code.shift (0,(k : ℤ)) x) 0 (u k) := by
  have e : (Finset.range n).image (Nat.cast : ℕ → ℤ) = Finset.Ico 0 (n : ℤ) := by
    ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun ⟨m, hm, eq⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ⟨k.toNat, by omega, by omega⟩⟩
  calc wireStrip x (Ico 0 (n : ℝ)) w = ∑ k ∈ Finset.Ico 0 (n : ℤ), unitStrip x k w := by
         simpa using wireStrip_Ico_eq_sum_unitStrip x 0 (n : ℤ) w
       _ = ∑ k ∈ Finset.range n, unitStrip x (k : ℤ) w := by
         rw [← e, Finset.sum_image (fun _ _ _ _ hk ↦ Nat.cast_injective hk)]
       _ = _ := Finset.sum_congr rfl fun k hk ↦ by
         simpa only [zero_add] using (unitStrip_shift_vertical h (k : ℤ) 0 (hu k (Finset.mem_range.mp hk))).symm

end
end E101.Process
