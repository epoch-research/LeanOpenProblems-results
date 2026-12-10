import Submission.E101.Geometry.ClosestReadings
import Submission.E101.Geometry.Mobius

/-!
# Normalization at a common positive magnitude

The gauge is affine and pole-free on the entire wire alphabet. Comparable
readings bound three distinct original slots, while the finite minimum
controls *every* normalized pair gap (including the fourth slot).
-/
namespace E101

open Finset
noncomputable section

namespace Gauge

/-- The common map `x ↦ (x-p)/M`, with no exceptional wire. -/
def centerScale (p : ℝ) {M : ℝ} (hM : 0 < M) : Gauge :=
  ⟨1, -p, 0, M, by simpa using hM.ne'⟩

@[simp] theorem centerScale_den (p : ℝ) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (centerScale p hM).den x = M := by simp [centerScale, den]

theorem centerScale_noPole (p : ℝ) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (centerScale p hM).den x ≠ 0 := by rw [centerScale_den]; exact hM.ne'

@[simp] theorem centerScale_act (p : ℝ) {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (centerScale p hM).act x = (x - p) / M := by simp [act, centerScale, den, sub_eq_add_neg]

end Gauge

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Normalize speeds, keeping the same physical wire/row names and slots. -/
def normalizeSpeed (p : ℝ) {M : ℝ} (hM : 0 < M) : FourDiagram W R :=
  D.gauge (Gauge.centerScale p hM) (fun w => Gauge.centerScale_noPole p hM (D.vel w))

@[simp] theorem normalizeSpeed_slot (p : ℝ) {M : ℝ} (hM : 0 < M) :
    (D.normalizeSpeed p hM).slot = D.slot := rfl

@[simp] theorem normalizeSpeed_vel (p : ℝ) {M : ℝ} (hM : 0 < M) (w : W) :
    (D.normalizeSpeed p hM).vel w = (D.vel w - p) / M := Gauge.centerScale_act ..

theorem abs_normalizeSpeed (p : ℝ) {M : ℝ} (hM : 0 < M) (w : W) :
    |(D.normalizeSpeed p hM).vel w| = D.magnitude p w / M := by
  rw [normalizeSpeed_vel, abs_div, abs_of_pos hM, magnitude]

theorem abs_normalizeSpeed_sub (p : ℝ) {M : ℝ} (hM : 0 < M) (u v : W) :
    |(D.normalizeSpeed p hM).vel u - (D.normalizeSpeed p hM).vel v| = |D.vel u - D.vel v| / M := by
  rw [normalizeSpeed_vel, normalizeSpeed_vel, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hM]

-- Count original indices: there is no assertion that the exceptional slot
-- or any of the three bounded slots has a common original index across rows.
private theorem three_of_perm {P : Fin 4 → Prop} [DecidablePred P] (g : Equiv.Perm (Fin 4))
    (h0 : P (g 0)) (h1 : P (g 1)) (h2 : P (g 2)) : 3 ≤ (univ.filter P).card := by
  let s : Finset (Fin 4) := {0, 1, 2}
  have sub : s.map g.toEmbedding ⊆ univ.filter P := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hi
    simp only [s, mem_insert, mem_singleton] at hk
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases hk with rfl | rfl | rfl <;> assumption
  exact (by decide : 3 ≤ s.card).trans (by simpa only [card_map] using card_le_card sub)

/-- Exactly the three-speed and all-pairs hypotheses of the comparable-gap
port construction, in the original slot indices of the normalized diagram.
The only interval consequence needed is `span`; `readingBounds.low_le_gap`
supplies it using the root interval test just on `A`. -/
theorem normalize_comparable (f : R → Equiv.Perm (Fin 4)) (p : ℝ) (A : Finset R)
    {M d : ℝ} (hM : 0 < M) (hd : 1 ≤ d)
    (span : ∀ r ∈ A, D.lowReading f p r ≤ D.minPairGap r)
    (comp : ∀ r ∈ A, D.highReading f p r ≤ d * D.lowReading f p r)
    (scale : ∀ r ∈ A, D.lowReading f p r ≤ M ∧ M ≤ d * D.lowReading f p r) :
    let E := D.normalizeSpeed p hM
    (∀ r ∈ A, 3 ≤ (univ.filter fun i => |E.vel (E.slot r i)| ≤ d).card) ∧
      ∀ r ∈ A, ∀ i j, i ≠ j → 1 / d ≤ |E.vel (E.slot r i) - E.vel (E.slot r j)| := by
  have hdpos := zero_lt_one.trans_le hd
  constructor
  · intro r hr
    have lm := (scale r hr).1
    have low := lm.trans (le_mul_of_one_le_left hM.le hd)
    have high := (comp r hr).trans (mul_le_mul_of_nonneg_left lm hdpos.le)
    have bound (i : Fin 4) (hx : D.slotMag p r i ≤ d * M) : |(D.normalizeSpeed p hM).vel (D.slot r i)| ≤ d := by
      rw [D.abs_normalizeSpeed]; exact (div_le_iff₀ hM).mpr hx
    exact three_of_perm (D.readingPerm f p r) (bound _ ((D.readingPerm_order f p r).1.trans low))
      (bound _ low) (bound _ high)
  · intro r hr i j hij
    have le := (span r hr).trans (D.minPairGap_le r hij)
    have h := (scale r hr).2.trans (mul_le_mul_of_nonneg_left le hdpos.le)
    rw [D.abs_normalizeSpeed_sub, div_le_div_iff₀ hdpos hM]
    simpa only [normalizeSpeed_slot, one_mul, mul_comm d, slotSpeed] using h

end FourDiagram
end
end E101
