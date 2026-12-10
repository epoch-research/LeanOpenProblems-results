import Submission.Proof66.Work66.Model

/-! Periodic extension of a reflected pair of layout masks, and finite interval counts. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset

namespace E66.Layout

/-- The representative in `[0,m)` of `n-x` modulo `m`. Unlike natural subtraction,
this representative makes sense for `n < x`. -/
def periodicMate (m n x : ℕ) : ℕ := (n%m + m - x%m) % m

theorem periodicMate_spec {m : ℕ} (hm : 0 < m) (n x : ℕ) :
    x + periodicMate m n x ≡ n [MOD m] := by
  calc
    x + periodicMate m n x ≡ x % m + (n % m + m - x % m) [MOD m] :=
      (Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _)
    _ = n % m + m := by have := Nat.mod_lt x hm; omega
    _ ≡ n [MOD m] := by simp [Nat.ModEq]

theorem periodicMate_unique {m n x y : ℕ} (hm : 0 < m) (hy : y < m)
    (h : x + y ≡ n [MOD m]) : y = periodicMate m n x :=
  (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) (h.trans (periodicMate_spec hm n x).symm)).eq_of_lt_of_lt
    hy (Nat.mod_lt _ hm)

theorem periodicMate_sub {m n x : ℕ} (hm : 0 < m) (hx : x ≤ n) :
    periodicMate m n x = (n-x)%m := by
  symm
  apply periodicMate_unique hm (Nat.mod_lt _ hm)
  calc
    x + (n-x)%m ≡ x + (n-x) [MOD m] := (Nat.mod_modEq _ _).add_left x
    _ = n := Nat.add_sub_of_le hx

private theorem pM_succ (L : E66.Layout) (i : ℕ) : L.M (i+1) = L.M i * (L.slot i).size :=
  Finset.prod_range_succ _ _

private theorem pM_dvd {i k : ℕ} (L : E66.Layout) (hik : i ≤ k) : L.M i ∣ L.M k := by
  induction k, hik using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => rw [pM_succ]; exact dvd_mul_of_dvd_left ih _

theorem periodic_dig_mod {s k : ℕ} (L : E66.Layout) (hsk : s < k) (x : ℕ) :
    L.dig s (x % L.M k) = L.dig s x := by
  unfold dig
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x]
  rw [← pM_succ, Nat.mod_mod_of_dvd _ (pM_dvd _ hsk)]

theorem periodic_eligible_mod {i k : ℕ} (L : E66.Layout) (hik : i ≤ k) (hh : L.J i ∣ L.M k) (x : ℕ) :
    L.eligible i (x % L.M k) ↔ L.eligible i x := by
  have hh' : L.tag i (x % L.M k) = L.tag i x := Nat.mod_mod_of_dvd _ hh
  apply forall_congr' fun s ↦ ?_
  apply forall_congr' fun hs ↦ ?_
  have : s < k := ((Finset.mem_Ico.mp hs).2).trans_le hik
  rw [periodic_dig_mod L this, hh']

/-- 0-1 function encoding the two eligibility predicates, now periodic for all `x` including
`x > n`. -/
def periodicWeight (L : E66.Layout) (i j n x : ℕ) : ℕ := by
  classical
  let m := L.M (max i j)
  exact if L.eligible i (x%m) ∧ L.eligible j (periodicMate m n x) then 1 else 0

theorem periodic_period (L : E66.Layout) (i j n : ℕ) :
    Function.Periodic (L.periodicWeight i j n) (L.M (max i j)) := by
  intro x
  unfold periodicWeight periodicMate
  dsimp only
  rw [Nat.add_mod_right]

theorem periodic_agree {i j n x : ℕ} (L : E66.Layout) (hx : x ≤ n)
    (hi : L.J i ∣ L.M (max i j)) (hj : L.J j ∣ L.M (max i j)) :
    L.periodicWeight i j n x = (by classical exact if L.eligible i x ∧ L.eligible j (n-x) then 1 else 0) := by
  classical
  simp [periodicWeight, periodicMate_sub (L.M_pos _) hx, periodic_eligible_mod L (le_max_left _ _) hi,
    periodic_eligible_mod L (le_max_right _ _) hj]

end E66.Layout
