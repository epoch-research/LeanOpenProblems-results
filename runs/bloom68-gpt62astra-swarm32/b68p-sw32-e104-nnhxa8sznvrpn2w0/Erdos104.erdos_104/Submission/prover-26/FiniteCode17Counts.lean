import Submission.FiniteCode17

/-!
# Permutation paths and exact uniform-root counts

`NextPath` uses actual bit edges in the integer plane. Every such path from a placed
slot stays on the same sheet and is the corresponding power of the finite permutation.
Consequently the event of a return in at most `k` steps at *any* origin role has exactly
`shortRoots.card` roots, and at most `shortSlots.card` roots. The latter is at most `k*m`
for a permutation consisting of one cycle per true label from a palette of size `m`.
All root measures here are for the uniform law on the whole square, not its occupied part.
-/

open Finset MeasureTheory Set
open scoped ENNReal

namespace Erdos104.Stationary

/-- A path of exactly `n` actual `Next` edges; zero steps just means equal endpoints. -/
def NextPath (x : Code) : ℕ → Slot → Slot → Prop
  | 0, a, b => a = b
  | n+1, a, b => ∃ c, Next x a c ∧ NextPath x n c b

/-- Positive return times only. -/
def ShortReturn (x : Code) (k : ℕ) (a : Slot) : Prop := ∃ t ∈ Finset.Icc 1 k, NextPath x t a a

namespace FiniteArray

open Torus
variable {m : ℕ} [NeZero m] (A : FiniteArray m)

theorem nextPath_place_iff {r : Torus m} {z : Grid} (hz : reduce m z = -r)
    (n : ℕ) (s : A.FSlot) (b : Slot) :
    NextPath (A.code r) n (A.place z s) b ↔ b = A.place z ((A.perm ^ n) s) := by
  induction n generalizing s with
  | zero => simp [NextPath,eq_comm]
  | succ n ih => simp [NextPath,A.next_place_iff hz,ih,pow_succ,Equiv.Perm.mul_apply]

/-- Same finite return predicate as for the ordinary rank array, including singleton cycles. -/
def ReturnsWithin (k : ℕ) (s : A.FSlot) : Prop := ∃ t ∈ Finset.Icc 1 k, (A.perm ^ t) s = s

theorem shortReturn_place_iff {r : Torus m} {z : Grid} (hz : reduce m z = -r)
    (k : ℕ) (s : A.FSlot) : ShortReturn (A.code r) k (A.place z s) ↔ A.ReturnsWithin k s := by
  simp only [ShortReturn, ReturnsWithin, A.nextPath_place_iff hz, A.place_eq_iff hz hz, true_and]
  exact exists_congr fun t => and_congr_right fun _ => eq_comm

theorem shortReturn_active {r : Torus m} {k : ℕ} {a : Slot} (h : ShortReturn (A.code r) k a) :
    Active (A.code r) a := by
  obtain ⟨t,ht,hpath⟩ := h
  cases t with
  | zero => simp at ht
  | succ t => obtain ⟨_,h',_⟩ := hpath; exact (A.next_endpoints h').1

theorem shortReturn_zero_iff (r : Torus m) (k : ℕ) (i : Role) : ShortReturn (A.code r) k (0,i) ↔
    ∃ h : r ∈ A.occupied, A.ReturnsWithin k (⟨r,h⟩,i) := by
  have H (h : r ∈ A.occupied) := A.shortReturn_place_iff (r := r) (z := -rep r) (by simp) k (⟨r,h⟩,i)
  simp only [place,neg_add_cancel] at H
  constructor
  · intro h
    have hr : r ∈ A.occupied := by simpa only [active_iff,site_zero] using A.shortReturn_active h
    exact ⟨hr,(H hr).1 h⟩
  · rintro ⟨hr,h⟩; exact (H hr).2 h

noncomputable def shortSlots (k : ℕ) : Finset A.FSlot := by classical exact univ.filter (A.ReturnsWithin k)

@[simp] theorem mem_shortSlots (k : ℕ) (s : A.FSlot) : s ∈ A.shortSlots k ↔ A.ReturnsWithin k s := by
  classical simp [shortSlots]

/-- Certified short-cycle bound; stated separately from raw data. In particular this
bound need not be assumed for arbitrary finite permutations with repeated labels. -/
def CycleBound (C : ℕ) : Prop := ∀ k, (A.shortSlots k).card ≤ C * k * m

theorem shortSlots_le_of_cycles (P : Finset (ℝ × ℝ)) (hP : ∀ s, A.label s ∈ P)
    (hc : ∀ p ∈ P, A.perm.IsCycleOn {s | A.label s = p}) (k : ℕ) :
    (A.shortSlots k).card ≤ k * P.card := by
  classical
  apply card_le_mul_card_image_of_maps_to (s := A.shortSlots k) (f := A.label) (fun s _ => hP s)
  intro p hp
  let V := univ.filter (fun s : A.FSlot => A.label s = p)
  have hsub : (A.shortSlots k).filter (fun s => A.label s = p) ⊆ V := fun s hs =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩
  rcases ((A.shortSlots k).filter (fun s => A.label s = p)).eq_empty_or_nonempty with he | ⟨s,hs⟩
  · simp [he]
  obtain ⟨t,ht,he⟩ := (A.mem_shortSlots ..).1 (mem_filter.mp hs).1
  have hV : A.perm.IsCycleOn (↑V : Set A.FSlot) := by simpa [V] using hc p hp
  exact (Finset.card_le_card hsub).trans ((Nat.le_of_dvd (Finset.mem_Icc.mp ht).1 ((hV.pow_apply_eq (hsub hs)).1 he)).trans
    (Finset.mem_Icc.mp ht).2)

theorem cycleBound_of_cycles (P : Finset (ℝ × ℝ)) (hP : ∀ s, A.label s ∈ P)
    (hc : ∀ p ∈ P, A.perm.IsCycleOn {s | A.label s = p}) {C : ℕ} (hcard : P.card ≤ C * m) :
    A.CycleBound C := fun k => (A.shortSlots_le_of_cycles P hP hc k).trans (by nlinarith only [Nat.mul_le_mul_left k hcard])

noncomputable def shortRoots (k : ℕ) : Finset (Torus m) := (A.shortSlots k).image fun s => s.1.val

theorem mem_shortRoots (k : ℕ) (r : Torus m) : r ∈ A.shortRoots k ↔ ∃ i, ShortReturn (A.code r) k (0,i) := by
  classical
  constructor
  · rintro h
    obtain ⟨⟨u,i⟩,hs,rfl⟩ := mem_image.mp h
    exact ⟨i,(A.shortReturn_zero_iff ..).2 ⟨u.property,(A.mem_shortSlots ..).1 hs⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨hr,hs⟩ := (A.shortReturn_zero_iff ..).1 h
    exact mem_image.mpr ⟨(⟨r,hr⟩,i),(A.mem_shortSlots ..).2 hs,rfl⟩

theorem shortRoots_card_le (k : ℕ) : (A.shortRoots k).card ≤ (A.shortSlots k).card := card_image_le

/-- Empirical law over all `m²` roots. -/
noncomputable def law : ProbabilityMeasure Code := empirical A.code

theorem law_invariant (u : Grid) : MeasurePreserving (shift u) (A.law : Measure Code) A.law :=
  periodic_invariant (reduce m) A.bits u

theorem law_apply {S : Set Code} (hS : MeasurableSet S) : (A.law : Measure Code) S =
    (Nat.card {r : Torus m // A.code r ∈ S} : ℝ≥0∞) / (m : ℝ≥0∞)^2 := by
  rw [law, empirical_apply _ hS, Torus.card, Nat.cast_pow]

theorem law_of_rootSet {S : Set Code} (hS : MeasurableSet S) (B : Finset (Torus m))
    (hB : ∀ r, r ∈ B ↔ A.code r ∈ S) : (A.law : Measure Code) S = (B.card : ℝ≥0∞) / (m : ℝ≥0∞)^2 := by
  classical
  have he : {r : Torus m // A.code r ∈ S} ≃ ↥B := Equiv.subtypeEquivRight fun r => (hB r).symm
  rw [A.law_apply hS,Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem measurable_code_bit (u : Grid) (key : Key) : MeasurableSet {x : Code | x u key = true} := by
  have h : Measurable fun x : Code => x u key := (measurable_pi_apply key).comp (measurable_pi_apply u)
  exact h (measurableSet_singleton true)

theorem marked_mass : (A.law : Measure Code) {x | Marked x 0} = (A.occupied.card : ℝ≥0∞) / (m : ℝ≥0∞)^2 :=
  A.law_of_rootSet (S := {x | Marked x 0}) (measurable_code_bit 0 .mark) A.occupied (by intro r; change _ ↔ Marked _ _; simp)

theorem measurable_nextPath (n : ℕ) (a b : Slot) : MeasurableSet {x : Code | NextPath x n a b} := by
  induction n generalizing a with
  | zero => exact MeasurableSet.const _
  | succ n ih =>
    simp only [NextPath,ofPred_exists,ofPred_and]
    exact MeasurableSet.iUnion fun c => (measurable_code_bit a.1 (.next a.2 _ c.2)).inter (ih c)

theorem measurable_shortReturn (k : ℕ) (a : Slot) : MeasurableSet {x : Code | ShortReturn x k a} := by
  simp only [ShortReturn,ofPred_exists,ofPred_and]
  exact MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter (measurable_nextPath t a a)

theorem shortReturn_mass (k : ℕ) : (A.law : Measure Code) {x | ∃ i, ShortReturn x k (0,i)} =
    ((A.shortRoots k).card : ℝ≥0∞) / (m : ℝ≥0∞)^2 :=
  A.law_of_rootSet (by rw [ofPred_exists]; exact MeasurableSet.iUnion (fun i => measurable_shortReturn k (0,i)))
    (A.shortRoots k) (A.mem_shortRoots k)

theorem shortReturn_mass_le {C : ℕ} (h : A.CycleBound C) (k : ℕ) :
    (A.law : Measure Code) {x | ∃ i, ShortReturn x k (0,i)} ≤ ((C*k*m : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞)^2 := by
  rw [A.shortReturn_mass]; gcongr; exact (A.shortRoots_card_le k).trans (h k)

end FiniteArray
end Erdos104.Stationary
