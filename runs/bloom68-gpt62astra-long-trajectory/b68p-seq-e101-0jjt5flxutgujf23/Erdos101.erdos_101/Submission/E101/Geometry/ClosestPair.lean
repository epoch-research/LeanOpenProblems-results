import Submission.E101.Geometry.Basic

/-!
# Choosing a closest pair of slots

Minimize over the off-diagonal of the *four slots at one row*, orient the
minimizing pair by velocity, and complete it to a permutation. Ties between
different minimizing pairs do not matter. The resulting root readings are
physical wire names, not ranks in a sorted list of speeds.
-/
namespace E101.FourDiagram

open Finset
noncomputable section

variable {W R : Type*} [Fintype W] (D : FourDiagram W R)

/-- Speed of an original (unpermuted) slot. -/
abbrev slotSpeed (r : R) (j : Fin 4) : ℝ := D.vel (D.slot r j)

private theorem offDiag_nonempty : (univ : Finset (Fin 4)).offDiag.Nonempty :=
  ⟨(0, 1), by decide⟩

/-- The minimum gap over all distinct slots; it is independent of any tie-breaking. -/
def minPairGap (r : R) : ℝ :=
  (univ : Finset (Fin 4)).offDiag.inf' offDiag_nonempty fun ij => |D.slotSpeed r ij.1 - D.slotSpeed r ij.2|

theorem minPairGap_le (r : R) {i j : Fin 4} (hij : i ≠ j) :
    D.minPairGap r ≤ |D.slotSpeed r i - D.slotSpeed r j| :=
  inf'_le (fun ij : Fin 4 × Fin 4 => |D.slotSpeed r ij.1 - D.slotSpeed r ij.2|)
    (show (i,j) ∈ (univ : Finset (Fin 4)).offDiag from mem_offDiag.mpr ⟨mem_univ i, mem_univ j, hij⟩)

/-- In order `f`, slots `0,1` are velocity-increasing and attain the minimum gap. -/
structure ClosestAt (r : R) (f : Equiv.Perm (Fin 4)) : Prop where
  ordered : D.slotSpeed r (f 0) < D.slotSpeed r (f 1)
  gap_eq : D.slotSpeed r (f 1) - D.slotSpeed r (f 0) = D.minPairGap r

theorem ClosestAt.gap_le {D : FourDiagram W R} {r : R} {f : Equiv.Perm (Fin 4)}
    (h : D.ClosestAt r f) {i j : Fin 4} (hij : i ≠ j) :
    D.slotSpeed r (f 1) - D.slotSpeed r (f 0) ≤ |D.slotSpeed r i - D.slotSpeed r j| :=
  h.gap_eq.le.trans (D.minPairGap_le r hij)

/-- Constructor for callers who specify closestness by the six comparisons
rather than by equality to the finite minimum. -/
theorem closestAt_of_least {r : R} {f : Equiv.Perm (Fin 4)}
    (ho : D.slotSpeed r (f 0) < D.slotSpeed r (f 1))
    (hm : ∀ i j, i ≠ j → D.slotSpeed r (f 1) - D.slotSpeed r (f 0) ≤ |D.slotSpeed r i - D.slotSpeed r j|) :
    D.ClosestAt r f := by
  refine ⟨ho, le_antisymm (le_inf' _ _ fun ij hij => hm _ _ (mem_offDiag.mp hij).2.2) ?_⟩
  simpa only [abs_of_nonneg (sub_nonneg.mpr ho.le)] using
    D.minPairGap_le r (f.injective.ne (by decide : (1 : Fin 4) ≠ 0))

-- Put `i` at zero. The second swap then fixes `i` and puts `j` at one.
private theorem complete_pair (i j : Fin 4) (hij : i ≠ j) :
    ∃ f : Equiv.Perm (Fin 4), f 0 = i ∧ f 1 = j := by
  let s := Equiv.swap (0 : Fin 4) i
  have h0 : s 0 = i := Equiv.swap_apply_left ..
  have h1 : i ≠ s 1 := h0 ▸ s.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  exact ⟨s.trans (Equiv.swap (s 1) j), by rw [Equiv.trans_apply, h0, Equiv.swap_apply_of_ne_of_ne h1 hij],
    Equiv.swap_apply_left ..⟩

/-- Existence needs no hypotheses on the other rows and no enumeration of the row type. -/
theorem exists_closestAt (r : R) : ∃ f, D.ClosestAt r f := by
  let v := D.slotSpeed r
  obtain ⟨⟨i,j⟩, hm, hmin⟩ := exists_mem_eq_inf' offDiag_nonempty (fun ij => |v ij.1 - v ij.2|)
  have hij : i ≠ j := (mem_offDiag.mp hm).2.2
  have hgap : D.minPairGap r = |v i - v j| := hmin
  have start {a b : Fin 4} (hab : a ≠ b) (hlt : v a < v b) (eq : v b - v a = D.minPairGap r) :
      ∃ f, D.ClosestAt r f := by
    obtain ⟨f, h0, h1⟩ := complete_pair a b hab
    exact ⟨f, by constructor <;> simpa only [h0, h1]⟩
  rcases lt_or_gt_of_ne (D.vel_inj.ne ((D.slot r).injective.ne hij)) with h | h
  · apply start hij h
    rw [hgap, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.le)]
  · apply start hij.symm h
    rw [hgap, abs_of_nonneg (sub_nonneg.mpr h.le)]

/-- Default row-dependent root order, useful when the caller has not chosen one. -/
def closestPerm (r : R) : Equiv.Perm (Fin 4) := (D.exists_closestAt r).choose

theorem closestPerm_spec (r : R) : D.ClosestAt r (D.closestPerm r) :=
  (D.exists_closestAt r).choose_spec

theorem exists_closestPerm : ∃ f : R → Equiv.Perm (Fin 4), ∀ r, D.ClosestAt r (f r) :=
  ⟨D.closestPerm, D.closestPerm_spec⟩

variable (f : R → Equiv.Perm (Fin 4))

/-- Any two different positions in a row-dependent permutation still identify the row. -/
theorem perm_pair_inj {i j : Fin 4} (hij : i ≠ j) :
    Function.Injective (fun r => (D.slot r (f r i), D.slot r (f r j))) :=
  (D.permute f).pair_inj i j hij

/-- Left and right root labels are taken *before* comparison with a center. -/
def rootLeft (r : R) : W := D.slot r (f r 0)

def rootRight (r : R) : W := D.slot r (f r 1)

theorem root_ne (r : R) : D.rootLeft f r ≠ D.rootRight f r :=
  (D.slot r).injective.ne ((f r).injective.ne (by decide : (0 : Fin 4) ≠ 1))

theorem rootPair_inj : Function.Injective (fun r => (D.rootLeft f r, D.rootRight f r)) :=
  D.perm_pair_inj f (by decide : (0 : Fin 4) ≠ 1)

end
end E101.FourDiagram
