import Submission.E101.Geometry.Basic

/-!
# Packing a closed wire strip in a visible crop

Use the sup metric on `(time,height)`. In `(time, signed vertical residual)`
coordinates a bin of side `κ/(V+1)` cannot contain two `κ`-separated rows.
Only the time coordinate ranges over an interval growing with `L`.
-/
namespace E101
noncomputable section
open Finset
open scoped Classical

namespace Shield

/-- Coefficient of `L` in the per-wire bound, for square side `C*L`, speed
bound `V`, spacing `κ`, and vertical strip half-width `η`. -/
def stripCoeff (C V κ η : ℝ) : ℝ :=
  let d := κ / (V + 1)
  (C/d + 1) * (2*η/d + 1)

private theorem same_bin {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (e : ⌊x/d⌋₊ = ⌊y/d⌋₊) : |x-y| < d := by
  have lo (z : ℝ) (hz : 0 ≤ z) := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hz hd.le) : (⌊z/d⌋₊ : ℝ) ≤ z/d)
  have hi (z : ℝ) := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (z/d))
  have lx := lo x hx
  have ux := hi x
  rw [e] at lx ux
  exact abs_lt.mpr ⟨by linarith only [lx, hi y], by linarith only [ux, lo y hy]⟩

/-- Count indices, not just distinct bin addresses. The `+1`'s include the
upper edges of the closed rectangle even when they fall on grid lines. -/
private theorem count_rectangle {X : Type*} (S : Finset X) (u v : X → ℝ) {U T d : ℝ}
    (hU : 0 ≤ U) (hT : 0 ≤ T) (hd : 0 < d)
    (hu : ∀ p ∈ S, u p ∈ Set.Icc 0 U) (hv : ∀ p ∈ S, v p ∈ Set.Icc 0 T)
    (unique : ∀ p ∈ S, ∀ q ∈ S, |u p-u q| < d → |v p-v q| < d → p = q) :
    (S.card : ℝ) ≤ (U/d + 1) * (T/d + 1) := by
  let key (p : X) : ℕ × ℕ := (⌊u p/d⌋₊, ⌊v p/d⌋₊)
  let bins := range (⌊U/d⌋₊ + 1) ×ˢ range (⌊T/d⌋₊ + 1)
  have maps : Set.MapsTo key S bins := by
    intro p hp
    exact mem_product.mpr ⟨mem_range_succ_iff.mpr (Nat.floor_mono (div_le_div_of_nonneg_right (hu p hp).2 hd.le)),
      mem_range_succ_iff.mpr (Nat.floor_mono (div_le_div_of_nonneg_right (hv p hp).2 hd.le))⟩
  have inj : Set.InjOn key S := fun p hp q hq e => unique p hp q hq
    (same_bin hd (hu p hp).1 (hu q hq).1 (congrArg Prod.fst e))
    (same_bin hd (hv p hp).1 (hv q hq).1 (congrArg Prod.snd e))
  have count := card_le_card_of_injOn key maps inj
  simp only [bins, card_product, card_range] at count
  calc
    (S.card : ℝ) ≤ ((⌊U/d⌋₊ : ℝ) + 1) * ((⌊T/d⌋₊ : ℝ) + 1) := by exact_mod_cast count
    _ ≤ _ := by gcongr <;> apply Nat.floor_le <;> positivity

end Shield

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Signed height error in the current chart. -/
def residual (p : R) (i : W) : ℝ := (D.pos p).2 - D.vel i * (D.pos p).1 - D.off i

@[simp] theorem residual_slot (p : R) (j : Fin 4) : D.residual p (D.slot p j) = 0 := by
  unfold residual; linarith only [D.on_wire p j]

/-- All nearby *names*, witnesses included. Equality at the threshold is a conflict. -/
def nearNames (η : ℝ) (p : R) : Finset W := univ.filter fun i => |D.residual p i| ≤ η

@[simp] theorem mem_nearNames {η : ℝ} {p : R} {i : W} : i ∈ D.nearNames η p ↔ |D.residual p i| ≤ η := by
  simp [nearNames]

/-- A single wire is near at most `stripCoeff C V κ η * L` of the input rows,
independently of its offset and the location of the square. -/
theorem strip_count (A : Finset R) (o : ℝ × ℝ) {C V κ η L : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ) (hη : 0 ≤ η) (hL : 1 ≤ L)
    (box : ∀ p ∈ A, D.pos p ∈ Metric.closedBall o (C*L/2))
    (sep : (A : Set R).Pairwise fun p q => κ ≤ dist (D.pos p) (D.pos q))
    (i : W) (speed : |D.vel i| ≤ V) :
    ((A.filter fun p => |D.residual p i| ≤ η).card : ℝ) ≤ Shield.stripCoeff C V κ η * L := by
  have hV := (abs_nonneg _).trans speed
  let d := κ / (V + 1)
  have hd : 0 < d := div_pos hκ (by linarith)
  have bal : d * (V+1) = κ := div_mul_cancel₀ _ (by linarith)
  have small : d ≤ κ := by nlinarith only [bal, mul_nonneg hV hd.le]
  let S := A.filter fun p => |D.residual p i| ≤ η
  let u (p : R) := (D.pos p).1 - (o.1 - C*L/2)
  let v (p : R) := D.residual p i + η
  have hu (p : R) (hp : p ∈ S) : u p ∈ Set.Icc 0 (C*L) := by
    have bd : max |(D.pos p).1-o.1| |(D.pos p).2-o.2| ≤ C*L/2 := box p (mem_filter.mp hp).1
    obtain ⟨lo, hi⟩ := abs_le.mp ((le_max_left ..).trans bd)
    dsimp [u]; constructor <;> linarith
  have hv (p : R) (hp : p ∈ S) : v p ∈ Set.Icc 0 (2*η) := by
    obtain ⟨lo, hi⟩ := abs_le.mp (mem_filter.mp hp).2
    dsimp [v]; constructor <;> linarith
  have unique (p : R) (hp : p ∈ S) (q : R) (hq : q ∈ S)
      (ht : |u p-u q| < d) (hr : |v p-v q| < d) : p = q := by
    by_contra ne
    have time : |(D.pos p).1-(D.pos q).1| < d := by simpa [u] using ht
    have err : |D.residual p i-D.residual q i| < d := by simpa [v] using hr
    have height : |(D.pos p).2-(D.pos q).2| < κ := calc
      _ = |D.residual p i - D.residual q i + D.vel i * ((D.pos p).1-(D.pos q).1)| := by
        congr 1; unfold residual; ring
      _ ≤ _ := abs_add_le ..
      _ < d + V*d := by rw [abs_mul]; exact add_lt_add_of_lt_of_le err (mul_le_mul speed time.le (abs_nonneg _) hV)
      _ = κ := by linarith only [bal]
    exact (not_lt_of_ge (sep (mem_filter.mp hp).1 (mem_filter.mp hq).1 ne)) (max_lt (time.trans_le small) height)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  calc
    (S.card : ℝ) ≤ (C*L/d + 1) * (2*η/d + 1) :=
      Shield.count_rectangle S u v (mul_nonneg hC hL0) (by positivity) hd hu hv unique
    _ ≤ ((C/d + 1)*L) * (2*η/d + 1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc C*L/d + 1 = C/d*L + 1 := by ring
           _ ≤ C/d*L + L := add_le_add_right hL _
           _ = _ := by ring
    _ = _ := by unfold Shield.stripCoeff; dsimp [d]; ring

end FourDiagram
end
end E101
