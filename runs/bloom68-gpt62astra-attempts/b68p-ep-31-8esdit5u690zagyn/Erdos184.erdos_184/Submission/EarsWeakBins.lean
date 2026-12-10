import Submission.EarsWeak
import Submission.EarsBudget

/-! # Load estimates for scheduling the weak-edge family

In a diagonal bin `(C,C)` paths containing a fixed high middle inject into
`C` by taking their first endpoint. This argument is *per bin*, whereas the
endpoint bound holds across the entire input to the scheduler.
-/

open Finset SimpleGraph

noncomputable section
namespace EG184.Ears.Weak

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {W : Finset V} (P : SchedulePart W) (H : Finset V)

theorem endpoint_eq_zero {v : V} (hv : v ∈ H) : Schedule.endpointCount (family F P H).piece v = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  rcases (mem_filter.mp hi).2 with h | h
  · exact (ends_low F P H i).1 (h ▸ hv)
  · exact (ends_low F P H i).2 (h ▸ hv)

open Classical in
theorem endpoint_le {d : ℕ} (hd : ∀ v ∉ H, F.degree v ≤ d) (v : V) :
    Schedule.endpointCount (family F P H).piece v ≤ d := by
  by_cases hv : v ∈ H
  · rw [endpoint_eq_zero F P H hv]; exact Nat.zero_le _
  · exact ((endpointCount_le_visits ..).trans ((family F P H).visits_le v)).trans (hd v hv)

variable (hW : F.support ⊆ (W : Set V))

def bins := orderedBins (family F P H).piece P (ends F P H hW)

open Classical in
theorem ear_bin (j : (rows F P H).Label) : (bins F P H hW).bin (.inl j) = (j.1.2, j.1.2) :=
  Prod.ext (Subtype.ext (P.part_eq_of_mem j.1.2.property (ear_tip F P H j 0).1))
    (Subtype.ext (P.part_eq_of_mem j.1.2.property (ear_tip F P H j 1).1))

open Classical in
/-- For inter-cluster `F`, every one-edge path is in an off-diagonal bin. -/
theorem low_bin_offDiagonal (hcross : ∀ ⦃x y⦄, F.Adj x y → P.part x ≠ P.part y)
    (e : LowEdge F H) : ((bins F P H hW).bin (.inr e)).1 ≠ ((bins F P H hW).bin (.inr e)).2 :=
  fun he => hcross (lowPath_adj F H e) (congrArg Subtype.val he)

/-- A visit to a high vertex must be the middle of an ear in a diagonal bin;
in particular its edge to the first endpoint is present. -/
theorem high_hit {i : Label F P H} {v : V} (hv : v ∈ H) (hi : v ∈ ((family F P H).piece i).walk.support) :
    ((bins F P H hW).bin i).1 = ((bins F P H hW).bin i).2 ∧
    s(v, ((family F P H).piece i).src) ∈ ((family F P H).piece i).edgeFinset := by
  have h₀ : v ≠ ((family F P H).piece i).src := fun h => (ends_low F P H i).1 (h ▸ hv)
  have h₁ : v ≠ ((family F P H).piece i).dst := fun h => (ends_low F P H i).2 (h ▸ hv)
  cases i with
  | inl j =>
    change v ∈ ((rows F P H).path j).walk.support at hi
    rw [(rows F P H).support_path j] at hi
    change v ≠ ((rows F P H).path j).src at h₀
    change v ≠ ((rows F P H).path j).dst at h₁
    have hm : v = (rows F P H).mid j.1 := by simpa [h₀, h₁] using hi
    refine ⟨by rw [ear_bin], (rows F P H).mem_path_edges.mpr ⟨0, ?_⟩⟩
    rw [hm]; rfl
  | inr e =>
    change v ∈ [((family F P H).piece (.inr e)).src, ((family F P H).piece (.inr e)).dst] at hi
    simp [h₀, h₁] at hi

open Classical in
/-- At a high vertex the off-diagonal incidence is zero and the diagonal
incidence is bounded by the order of its endpoint cluster. -/
theorem occurrences_high_le (a : Bin P) {v : V} (hv : v ∈ H) :
    (bins F P H hW).occurrences a v ≤ if a.1 = a.2 then a.1.val.card else 0 := by
  let p := (family F P H).piece
  let B := bins F P H hW
  unfold Schedule.Bins.occurrences
  by_cases ha : a.1 = a.2
  · rw [if_pos ha]
    apply card_le_card_of_injOn (fun i => (p i).src)
    · intro i hi
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi
      have eq : B.bin i = a := hi.1
      rw [← eq]
      exact (ordered_ends (P := P) (ends F P H hW) i).1
    · intro i hi j hj he
      by_contra hij
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi hj
      have e₁ := (high_hit F P H hW hv hi.2).2
      have e₂ := (high_hit F P H hW hv hj.2).2
      change ((family F P H).piece i).src = ((family F P H).piece j).src at he
      exact Finset.disjoint_left.mp ((family F P H).disjoint hij) e₁ (he ▸ e₂)
  · rw [if_neg ha]
    apply le_of_eq
    apply Finset.card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    have eq : B.bin i = a := hi.1
    rw [← eq] at ha
    exact ha (high_hit F P H hW hv hi.2).1

open Classical in
theorem occurrences_low_le (a : Bin P) {v : V} {d : ℕ} (hd : F.degree v ≤ d) :
    (bins F P H hW).occurrences a v ≤ d :=
  ((occurrences_le_visits ..).trans ((family F P H).visits_le v)).trans hd

open Classical in
/-- The input bound `hD` of `Schedule.Bins.schedule`. -/
theorem occurrences_le {d : ℕ} (hd : ∀ v ∉ H, F.degree v ≤ d) (a : Bin P) (v : V) :
    (bins F P H hW).occurrences a v ≤ budget P d a := by
  by_cases hv : v ∈ H
  · exact (occurrences_high_le F P H hW a hv).trans (Nat.le_add_left ..)
  · exact (occurrences_low_le F P H hW a (hd v hv)).trans (Nat.le_add_right ..)

open Classical in
theorem schedule {d : ℕ} (hd : ∀ v ∉ H, F.degree v ≤ d) (R : ℕ) (hR : 0 < R) :
    ∃ T : RingPlan F W P, Schedule.Scheduled (bins F P H hW) T R (fun a => 3 * budget P d a + 1) :=
  (bins F P H hW).schedule (budget P d) R hR (family F P H).nontriv (family F P H).short
    (family F P H).disjoint (occurrences_le F P H hW hd)

end EG184.Ears.Weak
