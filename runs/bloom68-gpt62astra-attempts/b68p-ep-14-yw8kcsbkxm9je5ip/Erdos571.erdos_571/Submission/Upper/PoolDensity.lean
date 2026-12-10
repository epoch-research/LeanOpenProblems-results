import Submission.Upper.MiddleCount

/-! Finite reciprocal-density estimates. After sampling a bounded collection of
slots, pigeonhole the **whole trace** of a neighborhood on these slots. The
result is a positive-density common pool even when the two ambient scales differ. -/

namespace Erdos571.Local.Pool
open Finset

variable {I X Y : Type*}

open Classical in
noncomputable def nbr (S : Finset Y) (R : X → Y → Prop) (x : X) := S.filter (R x)

@[simp] lemma mem_nbr {S : Finset Y} {R : X → Y → Prop} {x : X} {y : Y} :
    y ∈ nbr S R x ↔ y ∈ S ∧ R x y := by classical exact mem_filter

lemma nbr_le (S : Finset Y) (R : X → Y → Prop) (x : X) : (nbr S R x).card ≤ S.card :=
  by classical exact card_le_card (filter_subset ..)

lemma sum_swap (U : Finset X) (V : Finset Y) (R : X → Y → Prop) :
    (∑ x ∈ U, (nbr V R x).card) = ∑ y ∈ V, (nbr U (Function.swap R) y).card := by
  classical exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

/-- Scaled pigeonhole, avoiding any divisibility or rounding conditions. -/
lemma large_fiber (U : Finset I) (V : Finset X) (f : I → X) (hf : ∀ i ∈ U, f i ∈ V)
    {A L : ℕ} (mass : V.card*L < A*U.card) :
    ∃ x ∈ V, L < A*(nbr U (fun x i ↦ f i = x) x).card := by
  classical
  by_contra! h
  have eq : (∑ x ∈ V, (nbr U (fun x i ↦ f i = x) x).card) = U.card := by
    simpa only [nbr] using sum_card_fiberwise_eq_card_filter (s := U) (t := V) (g := f) |>.trans
      (congrArg card (filter_eq_self.mpr hf))
  rw [← eq,mul_sum] at mass
  have bound := sum_le_sum h
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  omega

/-- Many rows have individually positive density at the original column scale. -/
theorem popular (U : Finset X) (V : Finset Y) (R : X → Y → Prop) {L S A : ℕ}
    (hu : U.card ≤ L) (hv : V.card ≤ S)
    (mass : L*S < A*∑ x ∈ U, (nbr V R x).card) :
    ∃ U' ⊆ U, L < (2*A)*U'.card ∧ ∀ x ∈ U', S < (2*A)*(nbr V R x).card := by
  classical
  let f (x : X) := (nbr V R x).card
  let P := U.filter fun x ↦ S < (2*A)*f x
  let B := U \ P
  have sub : P ⊆ U := filter_subset ..
  have hP : (2*A)*(∑ x ∈ P, f x) ≤ (2*A)*P.card*S := by
    rw [Nat.mul_assoc (2*A)]; apply Nat.mul_le_mul_left
    simpa using sum_le_sum (s := P) (fun x _ ↦ (nbr_le V R x).trans hv)
  have hB : (2*A)*(∑ x ∈ B, f x) ≤ L*S := by
    rw [mul_sum]; apply le_trans _ (Nat.mul_le_mul_right S ((card_le_card sdiff_subset).trans hu : B.card ≤ L))
    simpa using sum_le_sum (s := B) (fun x hx ↦ show (2*A)*f x ≤ S by
      obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
      exact le_of_not_gt fun e ↦ hn (mem_filter.mpr ⟨hx',e⟩))
  refine ⟨P,sub,?_,fun _ hx ↦ (mem_filter.mp hx).2⟩
  have hsum := sum_sdiff sub (f := f)
  change (∑ x ∈ B, f x) + ∑ x ∈ P, f x = ∑ x ∈ U, f x at hsum
  change L*S < A * ∑ x ∈ U, f x at mass
  have hm := Nat.mul_lt_mul_of_pos_left mass (by decide : 0 < 2)
  rw [← Nat.mul_assoc 2 A,← hsum,Nat.mul_add] at hm
  exact Nat.lt_of_mul_lt_mul_right (show L*S < (2*A)*P.card*S by omega)

/-- A bounded sample of high-degree rows. The common columns still occupy
at least a fixed fraction of the *ambient* column scale `S`. -/
theorem pattern (U : Finset X) (V : Finset Y) (R : X → Y → Prop) {S C : ℕ}
    (hne : U.Nonempty) (hv : V.card ≤ S) (high : ∀ x ∈ U, S < C*(nbr V R x).card) :
    ∃ T ⊆ U, ∃ P ⊆ V, U.card < (2*C)*T.card ∧ S < ((2*C)*2^U.card)*P.card ∧
      ∀ x ∈ T, ∀ y ∈ P, R x y := by
  classical
  have mass : S*U.card < C*∑ y ∈ V, (nbr U (Function.swap R) y).card := by
    rw [← sum_swap,mul_sum,Nat.mul_comm S]; simpa using sum_lt_sum_of_nonempty hne high
  obtain ⟨Z,hZ,big,good⟩ := popular V U (Function.swap R) hv le_rfl mass
  let tr (y : Y) := nbr U (Function.swap R) y
  let K := U.powerset
  have ok (y : Y) (_ : y ∈ Z) : tr y ∈ K := mem_powerset.mpr (filter_subset ..)
  obtain ⟨T,hT,fee⟩ := large_fiber Z K tr ok (A := (2*C)*2^U.card) (L := S) (by
    have pos : 0 < 2^U.card := by positivity
    simpa only [K,card_powerset,mul_left_comm,mul_comm,mul_assoc] using Nat.mul_lt_mul_of_pos_left big pos)
  let P := nbr Z (fun t y ↦ tr y = t) T
  have hp : P.Nonempty := card_pos.mp (by change 0 < (nbr Z (fun t y ↦ tr y = t) T).card; by_contra! h; simp [Nat.eq_zero_of_le_zero h] at fee)
  obtain ⟨y,hy⟩ := hp
  refine ⟨T,mem_powerset.mp hT,P,(fun _ hy ↦ hZ (mem_nbr.mp hy).1),?_,fee,?_⟩
  · rw [← (mem_nbr.mp hy).2]; exact good y (mem_nbr.mp hy).1
  · intro x hx y hy; rw [← (mem_nbr.mp hy).2] at hx; exact (mem_nbr.mp hx).2

end Erdos571.Local.Pool
