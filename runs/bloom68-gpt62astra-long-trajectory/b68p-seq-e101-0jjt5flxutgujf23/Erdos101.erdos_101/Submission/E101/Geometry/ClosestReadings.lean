import Submission.E101.Geometry.ClosestPair

/-!
# Two named scalar readings about a common center

Keep the partition into closest and complementary pairs. Independently put
each pair in order of increasing distance to `p`. Slot 1 now reads `L`, the
larger inner distance; slot 2 reads `H`, the smaller outer distance. Only
the comparison `L ≤ minPairGap ≤ H` needs the center in the root interval.
-/
namespace E101
noncomputable section

namespace Closest

theorem max_inner_le_gap {a b p : ℝ} (hp : p ∈ Set.Icc a b) :
    max |a - p| |b - p| ≤ b - a := by
  rw [abs_of_nonpos (sub_nonpos.mpr hp.1), neg_sub, abs_of_nonneg (sub_nonneg.mpr hp.2)]
  exact max_le (sub_le_sub_right hp.2 _) (sub_le_sub_left hp.1 _)

/-- An outer speed `x` meets the gap test against *both* endpoints. If
`x > a`, the first test already gives `b ≤ x`; the second bounds its distance
from the right endpoint. The left-sided case uses the first test directly. -/
theorem gap_le_outer {a b p x : ℝ} (hp : p ∈ Set.Icc a b)
    (ha : b - a ≤ |x - a|) (hb : b - a ≤ |x - b|) : b - a ≤ |x - p| := by
  rcases le_or_gt x a with hx | hx
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at ha
    rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hp.1))]
    linarith only [hp.1, ha]
  · rw [abs_of_nonneg (sub_nonneg.mpr hx.le)] at ha
    have hbx : b ≤ x := by linarith only [ha]
    rw [abs_of_nonneg (sub_nonneg.mpr hbx)] at hb
    rw [abs_of_nonneg (sub_nonneg.mpr (hp.2.trans hbx))]
    exact hb.trans (sub_le_sub_left hp.2 x)

end Closest

namespace FourDiagram
variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- A common scalar on the physical wire alphabet. -/
def magnitude (p : ℝ) (w : W) : ℝ := |D.vel w - p|

abbrev slotMag (p : ℝ) (r : R) (j : Fin 4) : ℝ := D.magnitude p (D.slot r j)

private def sortPairs (m : Fin 4 → ℝ) (u : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) :=
  let i : Equiv.Perm (Fin 4) := if m (u 0) ≤ m (u 1) then Equiv.refl _ else Equiv.swap 0 1
  let o : Equiv.Perm (Fin 4) := if m (u 2) ≤ m (u 3) then Equiv.refl _ else Equiv.swap 2 3
  (i.trans o).trans u

private theorem sortPairs_spec (m : Fin 4 → ℝ) (u : Equiv.Perm (Fin 4)) :
    let g := sortPairs m u
    (g 0, g 1) = (if m (u 0) ≤ m (u 1) then (u 0, u 1) else (u 1, u 0)) ∧
    (g 2, g 3) = (if m (u 2) ≤ m (u 3) then (u 2, u 3) else (u 3, u 2)) := by
  by_cases hi : m (u 0) ≤ m (u 1) <;> by_cases ho : m (u 2) ≤ m (u 3) <;>
    simp [sortPairs, hi, ho, Equiv.swap_apply_def]

private theorem sorted_pair_eval {α : Type*} (m : α → ℝ) {i j a b : α}
    (h : (i,j) = if m a ≤ m b then (a,b) else (b,a)) :
    m i = min (m a) (m b) ∧ m j = max (m a) (m b) := by
  split at h <;> rename_i he
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨(min_eq_left he).symm, (max_eq_right he).symm⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨(min_eq_right (le_of_not_ge he)).symm, (max_eq_left (le_of_not_ge he)).symm⟩

variable (f : R → Equiv.Perm (Fin 4)) (p : ℝ)

/-- The permutation reads original slot indices and uses only two independent
within-pair comparisons. It is defined even away from the retained rows. -/
def readingPerm (r : R) : Equiv.Perm (Fin 4) := sortPairs (D.slotMag p r) (f r)

/-- Both pairs survive as sets; a tie in distance preserves the input order. -/
theorem readingPerm_pairs (r : R) :
    let m := D.slotMag p r
    let u := f r
    let g := D.readingPerm f p r
    (g 0, g 1) = (if m (u 0) ≤ m (u 1) then (u 0, u 1) else (u 1, u 0)) ∧
    (g 2, g 3) = (if m (u 2) ≤ m (u 3) then (u 2, u 3) else (u 3, u 2)) :=
  sortPairs_spec _ _

def lowWire (r : R) : W := D.slot r (D.readingPerm f p r 1)
def highWire (r : R) : W := D.slot r (D.readingPerm f p r 2)

def lowReading (r : R) : ℝ := D.magnitude p (D.lowWire f p r)
def highReading (r : R) : ℝ := D.magnitude p (D.highWire f p r)

theorem readingWire_ne (r : R) : D.lowWire f p r ≠ D.highWire f p r :=
  (D.slot r).injective.ne ((D.readingPerm f p r).injective.ne (by decide : (1 : Fin 4) ≠ 2))

/-- Injectivity is for the pair of actual names, *not* just the pair of scalar values. -/
theorem readingPair_inj : Function.Injective (fun r => (D.lowWire f p r, D.highWire f p r)) :=
  D.perm_pair_inj (D.readingPerm f p) (by decide : (1 : Fin 4) ≠ 2)

theorem low_eq_max (r : R) :
    D.lowReading f p r = max (D.slotMag p r (f r 0)) (D.slotMag p r (f r 1)) :=
  (sorted_pair_eval _ (D.readingPerm_pairs f p r).1).2

theorem high_eq_min (r : R) :
    D.highReading f p r = min (D.slotMag p r (f r 2)) (D.slotMag p r (f r 3)) :=
  (sorted_pair_eval _ (D.readingPerm_pairs f p r).2).1

theorem readingPerm_order (r : R) :
    D.slotMag p r (D.readingPerm f p r 0) ≤ D.lowReading f p r ∧
    D.highReading f p r ≤ D.slotMag p r (D.readingPerm f p r 3) := by
  have hi := sorted_pair_eval _ (D.readingPerm_pairs f p r).1
  have ho := sorted_pair_eval _ (D.readingPerm_pairs f p r).2
  rw [hi.1, D.low_eq_max, D.high_eq_min, ho.2]
  exact ⟨min_le_max, min_le_max⟩

/-- `H` bounds every outer magnitude from below, in original slot indices. -/
theorem high_le_outer (r : R) {j : Fin 4} (h0 : j ≠ f r 0) (h1 : j ≠ f r 1) :
    D.highReading f p r ≤ D.slotMag p r j := by
  obtain ⟨k, rfl⟩ := (f r).surjective j
  rw [D.high_eq_min]
  fin_cases k
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · exact min_le_left ..
  · exact min_le_right ..

theorem readingPerm_gap {r : R} (h : D.ClosestAt r (f r)) :
    |D.slotSpeed r (D.readingPerm f p r 0) - D.slotSpeed r (D.readingPerm f p r 1)| = D.minPairGap r := by
  have he := (D.readingPerm_pairs f p r).1
  split at he
  · obtain ⟨h0, h1⟩ := Prod.mk.inj he
    rw [h0, h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.ordered.le), h.gap_eq]
  · obtain ⟨h0, h1⟩ := Prod.mk.inj he
    rw [h0, h1, abs_of_nonneg (sub_nonneg.mpr h.ordered.le), h.gap_eq]

/-- Even a center hitting one endpoint cannot make the larger distance zero. -/
theorem lowReading_pos (r : R) : 0 < D.lowReading f p r := by
  rw [D.low_eq_max, lt_max_iff]
  by_cases he : D.vel (D.rootLeft f r) = p
  · right
    exact abs_pos.mpr (sub_ne_zero.mpr (he ▸ (D.vel_inj.ne (D.root_ne f r)).symm))
  · exact Or.inl (abs_pos.mpr (sub_ne_zero.mpr he))

/-- Local comparisons needed after the root interval test. -/
structure ReadingBounds (r : R) : Prop where
  low_pos : 0 < D.lowReading f p r
  low_le_gap : D.lowReading f p r ≤ D.minPairGap r
  gap_le_high : D.minPairGap r ≤ D.highReading f p r

theorem ReadingBounds.low_le_high {D : FourDiagram W R} {f : R → Equiv.Perm (Fin 4)}
    {p : ℝ} {r : R} (h : D.ReadingBounds f p r) : D.lowReading f p r ≤ D.highReading f p r :=
  h.low_le_gap.trans h.gap_le_high

theorem readingBounds {r : R} (h : D.ClosestAt r (f r))
    (hp : p ∈ Set.Icc (D.vel (D.rootLeft f r)) (D.vel (D.rootRight f r))) : D.ReadingBounds f p r := by
  refine ⟨D.lowReading_pos f p r, ?_, ?_⟩
  · rw [D.low_eq_max, ← h.gap_eq]
    exact Closest.max_inner_le_gap hp
  · have outer (j : Fin 4) (h0 : j ≠ 0) (h1 : j ≠ 1) :
        D.slotSpeed r (f r 1) - D.slotSpeed r (f r 0) ≤ D.slotMag p r (f r j) :=
      Closest.gap_le_outer hp (h.gap_le ((f r).injective.ne h0)) (h.gap_le ((f r).injective.ne h1))
    rw [D.high_eq_min, ← h.gap_eq]
    exact le_min (outer 2 (by decide) (by decide)) (outer 3 (by decide) (by decide))

end FourDiagram
end
end E101
