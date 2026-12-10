import Submission.Proof.FollowLocalPrice

/-!
# A common summable envelope, including light-class failures

All counts use physical labels. Distinct labels must separate on both axes for
the off-diagonal contact budget. `envelope` is `n² R(v)` (no division by `n`).
An integer occupancy cap `A` can be taken to be `⌊α n⌋₊`.
-/

namespace Audit104.FollowLocal
open Audit104.Height Finset
open scoped Classical
noncomputable section
variable {k F I : Type*} [Field k] [Field F] [Algebra k F]

def Axis.flip : Axis → Axis | .direct => .other | .other => .direct

omit [Field F] in
@[simp] theorem Axis.flip_x (a : Axis) (p : Point F) : (a.flip.chart p).x = (a.chart p).y := by cases a <;> rfl

variable (P : Place k F) (S : Finset I) (pin : I → Point F)

def loud (t : ℕ) := S.filter fun j ↦ t < depth P (pin j)

/-- The whole class at *strict* depth `> t`, not just the class of the hub. -/
def cluster (a : Axis) (t : ℕ) (i : I) := S.filter fun j ↦
  P.classKey (t+1) (a.chart (pin j)).x = P.classKey (t+1) (a.chart (pin i)).x

/-- The local tolerance `t` is with respect to the hub `i`; the last test runs
over the complete physical pin list on **both** axes. -/
structure Usable (A t : ℕ) (i : I) : Prop where
  positive : 0 < depth P (pin i)
  few_loud : (loud P S pin t).card ≤ A
  light : ∀ a j, j ∈ S → (cluster P S pin a t j).card ≤ A

def dirtyPartners (t : ℕ) (i : I) := S.filter fun j ↦ ¬ NativeClean P t (pin i) (pin j)

theorem dirty_count {A t : ℕ} {i : I} (hi : i ∈ S) (hu : Usable P S pin A t i) :
    (dirtyPartners P S pin t i).card ≤ 2*A := by
  let a := native P (pin i)
  have hsub : dirtyPartners P S pin t i ⊆ loud P S pin t ∪ cluster P S pin a.flip t i := by
    intro j hj
    obtain ⟨hjS, hjd⟩ := mem_filter.mp hj
    by_cases hl : t < depth P (pin j)
    · exact mem_union_left _ (mem_filter.mpr ⟨hjS, hl⟩)
    have hd : depth P (a.chart (pin j)) ≤ t := by rw [depth_chart]; omega
    have hx : P.pole (a.chart (pin j)).x ≤ t := (le_max_left ..).trans hd
    have hy : P.pole (a.chart (pin j)).y ≤ t := (le_max_right ..).trans hd
    have hb : ¬ P.ord ((a.chart (pin i)).y - (a.chart (pin j)).y) ≤ (t : ℤ) :=
      fun he ↦ hjd ⟨hx, hy, he⟩
    apply mem_union_right
    unfold cluster
    refine mem_filter.mpr ⟨hjS, Eq.symm ?_⟩
    simp only [Axis.flip_x, P.classKey_eq_iff, P.reduction_eq_iff (Nat.succ_pos t)]
    by_cases he : (a.chart (pin i)).y = (a.chart (pin j)).y
    · exact Or.inl he
    · have := P.cast_contact he; exact Or.inr (by omega)
  have h := (card_le_card hsub).trans (card_union_le ..)
  have := hu.light a.flip i hi; have := hu.few_loud; omega

/-- Ordinary separation of labels as functions, not distinct residue values. -/
def Separated : Prop := ∀ a : Axis, Set.InjOn (fun i ↦ (a.chart (pin i)).x) ↑S

/-- Sum of the two projective contacts of a pair at this place. -/
def contacts (p q : Point F) := P.contact p.x q.x + P.contact p.y q.y

def poleBudget := ∑ i ∈ S, depth P (pin i)
def contactBudget := ∑ ij ∈ S.offDiag, contacts P (pin ij.1) (pin ij.2)
def envelope := S.card * poleBudget P S pin + contactBudget P S pin

private theorem loud_budget (t : ℕ) : (loud P S pin t).card * (t+1) ≤ poleBudget P S pin := by
  calc
    _ = ∑ _j ∈ loud P S pin t, (t+1) := by simp
    _ ≤ ∑ j ∈ loud P S pin t, depth P (pin j) := sum_le_sum fun _ hj ↦ (mem_filter.mp hj).2
    _ ≤ _ := sum_le_sum_of_subset (filter_subset ..)

private theorem cluster_budget (sep : Separated S pin) (a : Axis) (t : ℕ) (i : I) :
    (cluster P S pin a t i).offDiag.card * (t+1) ≤ contactBudget P S pin := by
  let C := cluster P S pin a t i
  have hsub : C.offDiag ⊆ S.offDiag := fun ij hij ↦ by
    obtain ⟨hl, hr, hn⟩ := mem_offDiag.mp hij
    exact mem_offDiag.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hr).1, hn⟩
  calc
    _ = ∑ _ij ∈ C.offDiag, (t+1) := by simp [C]
    _ ≤ ∑ ij ∈ C.offDiag, contacts P (pin ij.1) (pin ij.2) := by
      apply sum_le_sum; intro ij hij
      obtain ⟨hl, hr, hn⟩ := mem_offDiag.mp hij
      obtain ⟨hlS, hlkey⟩ := mem_filter.mp hl
      obtain ⟨hrS, hrkey⟩ := mem_filter.mp hr
      have hne := fun he ↦ hn (sep a hlS hrS he)
      have hk := (P.classKey_eq_iff ..).mp (hlkey.trans hrkey.symm)
      have hc := (P.reduction_eq_iff_of_ne (Nat.succ_pos t) hne).mp hk
      cases a <;> unfold contacts <;> dsimp [Axis.chart, Point.swap] at hc <;> omega
    _ ≤ _ := sum_le_sum_of_subset hsub

/-- Every *positive-depth* failure costs the common scalar envelope. A failing
class pays with ordered pairs of different pins, including at common poles. -/
theorem unusable_envelope (sep : Separated S pin) {A t : ℕ} {i : I}
    (hA : A ≤ S.card) (hd : 0 < depth P (pin i)) (hu : ¬ Usable P S pin A t i) :
    A^2 * (t+1) ≤ envelope P S pin := by
  by_cases hl : (loud P S pin t).card ≤ A
  · have hn : ¬ ∀ a j, j ∈ S → (cluster P S pin a t j).card ≤ A := fun hh ↦ hu ⟨hd, hl, hh⟩
    push Not at hn
    obtain ⟨a, j, _, hj⟩ := hn
    have hg : A^2 ≤ (cluster P S pin a t j).offDiag.card := by
      rw [sq, offDiag_card, ← Nat.mul_sub_one]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h := (Nat.mul_le_mul_right (t+1) hg).trans (cluster_budget P S pin sep a t j)
    unfold envelope; omega
  · have ha : A^2 ≤ S.card * (loud P S pin t).card := by rw [sq]; exact Nat.mul_le_mul hA (by omega)
    calc
      _ ≤ (S.card * (loud P S pin t).card) * (t+1) := Nat.mul_le_mul_right _ ha
      _ = S.card * ((loud P S pin t).card * (t+1)) := Nat.mul_assoc ..
      _ ≤ S.card * poleBudget P S pin := Nat.mul_le_mul_left _ (loud_budget ..)
      _ ≤ _ := Nat.le_add_right ..

section Curve
variable (k) [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- Sum of the two scalar heights of all physical pins. -/
def weight := ∑ i ∈ S, (height k (pin i).x + height k (pin i).y)

theorem sum_poleBudget (V : Finset (Place k F)) : ∑ v ∈ V, poleBudget v S pin ≤ weight (k := k) S pin := by
  unfold poleBudget weight; rw [sum_comm]; apply sum_le_sum; intro i _
  calc
    _ ≤ ∑ v ∈ V, mass v (pin i) := sum_le_sum fun v _ ↦ by unfold depth mass; omega
    _ = _ := by unfold mass; rw [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (sum_pole_le_height k V (pin i).x) (sum_pole_le_height k V (pin i).y)

theorem sum_envelope (sep : Separated S pin) (V : Finset (Place k F)) :
    ∑ v ∈ V, envelope v S pin ≤ 3 * S.card * weight (k := k) S pin := by
  let w := fun i ↦ height k (pin i).x + height k (pin i).y
  have hc : ∑ v ∈ V, contactBudget v S pin ≤ 2 * S.card * weight (k := k) S pin := by
    unfold contactBudget; rw [sum_comm]
    calc
      _ ≤ ∑ ij ∈ S.offDiag, (w ij.1 + w ij.2) := by
        apply sum_le_sum; intro ij hij
        obtain ⟨hl, hr, hn⟩ := mem_offDiag.mp hij
        have hx : (pin ij.1).x ≠ (pin ij.2).x := fun he ↦ hn (sep .direct hl hr he)
        have hy : (pin ij.1).y ≠ (pin ij.2).y := fun he ↦ hn (sep .other hl hr he)
        unfold contacts; rw [sum_add_distrib]
        have := sum_contact_le k V hx; have := sum_contact_le k V hy; dsimp [w]; omega
      _ ≤ ∑ ij ∈ S ×ˢ S, (w ij.1 + w ij.2) := sum_le_sum_of_subset fun _ hij ↦
        mem_product.mpr ⟨(mem_offDiag.mp hij).1, (mem_offDiag.mp hij).2.1⟩
      _ = _ := by simp [sum_product, sum_add_distrib, ← mul_sum, weight, w]; ring
  unfold envelope; rw [sum_add_distrib, ← mul_sum]
  have hp := Nat.mul_le_mul_left S.card (sum_poleBudget k S pin V)
  linarith

end Curve
end
end Audit104.FollowLocal
