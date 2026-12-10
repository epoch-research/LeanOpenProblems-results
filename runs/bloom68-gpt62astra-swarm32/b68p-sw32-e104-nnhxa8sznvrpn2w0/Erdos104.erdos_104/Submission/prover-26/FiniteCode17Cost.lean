import Submission.FiniteCode17Counts
import Submission.PalmRank17

/-!
# Jump law and exact Manhattan cost

A raw jump signature records source role, signed jump, and target role. For each
signature, the numerator of its root probability is the number of *finite slots*
with that signature (the source role is fixed). Summing any finite family with any
nonnegative weights gives its exact total over finite slots, divided by `m²`.
The complete `Palm.Rank.jumpCost` is the ordinary non-modular Manhattan total over `m²`.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Erdos104.Stationary.FiniteArray

open Torus
variable {m : ℕ} [NeZero m] (A : FiniteArray m)

abbrev Signature := Role × Grid × Role

def signature (s : A.FSlot) : Signature := (s.2, A.jump s, (A.perm s).2)

def jumpEvent (e : Signature) : Set Code := {x | Next x (0,e.1) (e.2.1,e.2.2)}

theorem measurable_jumpEvent (e : Signature) : MeasurableSet (jumpEvent e) :=
  measurable_code_bit 0 (.next e.1 _ e.2.2)

noncomputable def jumpFiber (e : Signature) : Finset A.FSlot := univ.filter (fun s => A.signature s = e)

@[simp] theorem mem_jumpFiber (e : Signature) (s : A.FSlot) : s ∈ A.jumpFiber e ↔ A.signature s = e := by
  simp [jumpFiber]

noncomputable def jumpRoots (e : Signature) : Finset (Torus m) := (A.jumpFiber e).image fun s => s.1.val

theorem mem_jumpRoots (e : Signature) (r : Torus m) : r ∈ A.jumpRoots e ↔ A.code r ∈ jumpEvent e := by
  classical
  rcases e with ⟨i,d,j⟩
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    have he := (A.mem_jumpFiber ..).1 hs
    rcases s with ⟨u,l⟩
    obtain ⟨rfl,rfl,rfl⟩ : l = i ∧ A.jump (u,l) = d ∧ (A.perm (u,l)).2 = j := by simpa only [signature,Prod.mk.injEq] using he
    exact (A.next_signature_iff (u,l) ..).2 rfl
  · intro h
    change Next (A.code r) (0,i) (d,j) at h
    have hr : r ∈ A.occupied := by simpa using (A.next_endpoints h).1
    let s : A.FSlot := (⟨r,hr⟩,i)
    have he := (A.next_signature_iff s d j).1 h
    exact mem_image.mpr ⟨s,(A.mem_jumpFiber ..).2 (congrArg (Prod.mk i) he.symm),rfl⟩

theorem jumpRoots_card (e : Signature) : (A.jumpRoots e).card = (A.jumpFiber e).card := by
  apply Finset.card_image_iff.2
  intro s hs t ht he
  have hs' := congrArg Prod.fst ((A.mem_jumpFiber e s).1 hs)
  have ht' := congrArg Prod.fst ((A.mem_jumpFiber e t).1 ht)
  exact Prod.ext (Subtype.ext he) (hs'.trans ht'.symm)

theorem jump_mass (e : Signature) : (A.law : Measure Code) (jumpEvent e) =
    ((A.jumpFiber e).card : ℝ≥0∞) / (m : ℝ≥0∞)^2 := by
  rw [A.law_of_rootSet (measurable_jumpEvent e) (A.jumpRoots e) (A.mem_jumpRoots e), A.jumpRoots_card]

theorem predecessor_mass (i : Role) (d : Grid) (j : Role) :
    (A.law : Measure Code) {x | Next x (-d,i) (0,j)} = (A.law : Measure Code) (jumpEvent (i,d,j)) := by
  have he : {x : Code | Next x (-d,i) (0,j)} = shift (-d) ⁻¹' jumpEvent (i,d,j) := by
    ext x; change Next x _ _ ↔ Next (shift (-d) x) _ _; simp [move]
  rw [he]; exact (A.law_invariant _).measure_preimage (measurable_jumpEvent _).nullMeasurableSet

/-- Finite counting identity, before dividing by the number of roots. -/
theorem sum_fiber_weights {M : Type*} [AddCommMonoid M] (S : Finset Signature) (w : Signature → M) :
    ∑ e ∈ S, (A.jumpFiber e).card • w e = ∑ s : A.FSlot with A.signature s ∈ S, w (A.signature s) := by
  rw [← Finset.sum_fiberwise_eq_sum_filter univ S A.signature (fun s => w (A.signature s))]
  apply sum_congr rfl
  intro e _
  rw [← Finset.sum_const]
  apply sum_congr rfl
  intro s hs
  rw [(A.mem_jumpFiber ..).1 hs]

theorem sum_jump_mass (S : Finset Signature) (w : Signature → ℝ≥0∞) :
    ∑ e ∈ S, w e * (A.law : Measure Code) (jumpEvent e) =
      (∑ s : A.FSlot with A.signature s ∈ S, w (A.signature s)) / (m : ℝ≥0∞)^2 := by
  simp_rw [A.jump_mass, ← mul_div_assoc]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← A.sum_fiber_weights]
  simp only [nsmul_eq_mul,mul_comm]

/-- Actual finite slot cost. The closing edge of each cycle is included, and absolute
values are taken *after* subtraction of integer representatives. -/
noncomputable def totalCost : ℕ := ∑ s : A.FSlot, Palm.taxiLength (A.jump s)

theorem truncated_cost_le (S : Finset Signature) :
    ∑ e ∈ S, (Palm.taxiLength e.2.1 : ℝ≥0∞) * (A.law : Measure Code) (jumpEvent e) ≤
      (A.totalCost : ℝ≥0∞) / (m : ℝ≥0∞)^2 := by
  rw [A.sum_jump_mass]
  apply ENNReal.div_le_div_right
  simp only [totalCost,Nat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => zero_le)

theorem jumpCost_law : Palm.Rank.jumpCost (A.law : Measure Code) =
    (A.totalCost : ℝ≥0∞) / (m : ℝ≥0∞)^2 := by
  classical
  let w (e : Signature) := (Palm.taxiLength e.2.1 : ℝ≥0∞)
  let F (e : Signature) := w e * (A.law : Measure Code) (jumpEvent e)
  let S := univ.image A.signature
  have hS (s : A.FSlot) : A.signature s ∈ S := mem_image_of_mem _ (mem_univ _)
  have hzero (e : Signature) (he : e ∉ S) : F e = 0 := by
    have hf : A.jumpFiber e = ∅ := eq_empty_iff_forall_notMem.2 fun s hs => he ((A.mem_jumpFiber ..).1 hs ▸ hS s)
    simp [F, A.jump_mass, hf]
  calc
    _ = ∑' e : Signature, F e := by
      rw [Palm.Rank.jumpCost_eq_raw, ENNReal.tsum_prod (f := fun i p => F (i,p))]
      exact tsum_congr fun i => (ENNReal.tsum_prod (f := fun d j => F (i,d,j))).symm
    _ = ∑ e ∈ S, F e := tsum_eq_sum hzero
    _ = (∑ s : A.FSlot with A.signature s ∈ S, w (A.signature s)) / (m : ℝ≥0∞)^2 := A.sum_jump_mass S w
    _ = _ := by rw [filter_true_of_mem (fun s _ => hS s)]; simp [w, signature, totalCost]

end Erdos104.Stationary.FiniteArray
