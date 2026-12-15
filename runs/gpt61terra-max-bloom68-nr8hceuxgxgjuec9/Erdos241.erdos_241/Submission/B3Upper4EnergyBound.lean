import Submission.B3Upper4Smoothing

/-!
# A finite smoothed fourth-moment inequality

The exceptional shift pairs are counted by injection into the product of a
shift interval and `A-A`.  The B₃ correlation estimates then give the sharp
leading coefficient needed for the elementary upper constant 4.
-/

open Finset

namespace B3Upper4

set_option maxHeartbeats 1500000

/-- Shift pairs whose difference is a difference of elements of `A`. -/
def badShifts (A : Finset ℕ) (H : ℕ) : Finset (ℕ × ℕ) :=
  (shifts H).filter fun p => shiftDifference p ∈ differences A

/-- Shift pairs with difference zero. -/
def zeroShifts (H : ℕ) : Finset (ℕ × ℕ) :=
  (shifts H).filter fun p => shiftDifference p = 0

lemma badShifts_card_le (A : Finset ℕ) (H : ℕ) :
    (badShifts A H).card ≤ H*A.card^2 := by
  let F : ℕ × ℕ → ℕ × ℤ := fun p => (p.1, shiftDifference p)
  have hc : (badShifts A H).card ≤ (range H ×ˢ differences A).card := by
    apply card_le_card_of_injOn F
    · intro p hp
      change p ∈ badShifts A H at hp
      rcases mem_filter.mp hp with ⟨hp,hd⟩
      change p ∈ range H ×ˢ range H at hp
      change F p ∈ range H ×ˢ differences A
      exact mem_product.mpr ⟨(mem_product.mp hp).1, hd⟩
    · rintro ⟨s,t⟩ hp ⟨s',t'⟩ hp' he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      change s = s' at h1
      change (t:ℤ) - s = (t':ℤ) - s' at h2
      have h3 : t = t' := by omega
      subst s'; subst t'
      rfl
  calc
    _ ≤ (range H ×ˢ differences A).card := hc
    _ = H * (differences A).card := by simp
    _ ≤ H * A.card^2 := Nat.mul_le_mul_left H (differences_card_le A)

lemma zeroShifts_card_le (H : ℕ) : (zeroShifts H).card ≤ H := by
  let diag := (range H).image (fun s => (s,s))
  have hs : zeroShifts H ⊆ diag := by
    rintro ⟨s,t⟩ hp
    change (s,t) ∈ (shifts H).filter (fun p => shiftDifference p = 0) at hp
    rcases mem_filter.mp hp with ⟨hshift,heq⟩
    change (s,t) ∈ range H ×ˢ range H at hshift
    have hs := (mem_product.mp hshift).1
    change (t : ℤ) - s = 0 at heq
    have hst : s = t := by omega
    subst t
    exact mem_image.mpr ⟨s,hs,rfl⟩
  calc
    _ ≤ diag.card := card_le_card hs
    _ ≤ (range H).card := card_image_le
    _ = H := card_range H

/-- The squared `ℓ²` norm of the smoothing function, with all lower-order
terms explicit. -/
theorem smoothEnergy_le (A : Finset ℕ) (H : ℕ) (h : BoseCounting.IsBr A 3) :
    smoothEnergy A H ≤ 2*A.card*H^2 + 2*A.card^3*H + 2*A.card^2*H := by
  let k := A.card
  have hsum := sum_le_sum (s := shifts H) (fun p _ => rho_uniform_le A h (shiftDifference p))
  have hformula :
      (∑ p ∈ shifts H, (2*k +
        (if shiftDifference p ∈ differences A then 2*k else 0) +
        (if shiftDifference p = 0 then 2*k^2 else 0))) =
        H^2*(2*k) + (badShifts A H).card*(2*k) + (zeroShifts H).card*(2*k^2) := by
    simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul,
      badShifts, zeroShifts, shifts, card_product, card_range]
    ring
  have hb := badShifts_card_le A H
  have hz := zeroShifts_card_le H
  change (badShifts A H).card ≤ H*k^2 at hb
  calc
    smoothEnergy A H = ∑ p ∈ shifts H, rho A (shiftDifference p) := smoothEnergy_eq_sum_rho A H
    _ ≤ ∑ p ∈ shifts H, (2*k +
        (if shiftDifference p ∈ differences A then 2*k else 0) +
        (if shiftDifference p = 0 then 2*k^2 else 0)) := hsum
    _ = H^2*(2*k) + (badShifts A H).card*(2*k) + (zeroShifts H).card*(2*k^2) := hformula
    _ ≤ H^2*(2*k) + (H*k^2)*(2*k) + H*(2*k^2) := by gcongr
    _ = 2*A.card*H^2 + 2*A.card^3*H + 2*A.card^2*H := by dsimp [k]; ring

/-- Explicit square-sum bound for the actual representation function. -/
theorem r_sum_sq_le {N : ℕ} {A : Finset ℕ} (hsub : A ⊆ Icc 1 N)
    (h : BoseCounting.IsBr A 3) (H : ℕ) :
    (∑ x ∈ range (2*N+H), (r A H x)^2) ≤
      2*A.card*H^2 + 2*A.card^3*H + 2*A.card^2*H := by
  rw [r_sum_sq hsub]
  exact smoothEnergy_le A H h

/-- Finite, unconditional smoothing inequality for every B₃ subset of
`{1,...,N}`.  It also holds for `H=0`. -/
theorem finite_smoothing {N : ℕ} {A : Finset ℕ} (hsub : A ⊆ Icc 1 N)
    (h : BoseCounting.IsBr A 3) (H : ℕ) :
    A.card^4 * H^2 ≤ (2*N+H) *
      (2*A.card*H^2 + 2*A.card^3*H + 2*A.card^2*H) := by
  have hc := sum_mul_sq_le_sq_mul_sq (R := ℕ) (range (2*N+H))
    (fun _ => 1) (r A H)
  have hc' : (∑ x ∈ range (2*N+H), r A H x)^2 ≤
      (2*N+H) * (∑ x ∈ range (2*N+H), (r A H x)^2) := by
    simpa using hc
  rw [r_sum hsub, r_sum_sq hsub] at hc'
  calc
    A.card^4 * H^2 = (A.card^2 * H)^2 := by ring
    _ ≤ (2*N+H) * smoothEnergy A H := hc'
    _ ≤ (2*N+H) * (2*A.card*H^2 + 2*A.card^3*H + 2*A.card^2*H) :=
      Nat.mul_le_mul_left _ (smoothEnergy_le A H h)

/-- The finite inequality for the exact extremal cardinality of the original
specification. -/
theorem f_finite_smoothing (N H : ℕ) :
    (Erdos241.f N 3)^4 * H^2 ≤ (2*N+H) *
      (2*(Erdos241.f N 3)*H^2 + 2*(Erdos241.f N 3)^3*H +
       2*(Erdos241.f N 3)^2*H) := by
  obtain ⟨A,hsub,hb,hcard⟩ := BoseCounting.f_attained N 3
  simpa only [hcard] using finite_smoothing hsub hb H

#print axioms badShifts_card_le
#print axioms zeroShifts_card_le
#print axioms smoothEnergy_le
#print axioms r_sum_sq_le
#print axioms finite_smoothing
#print axioms f_finite_smoothing

end B3Upper4
