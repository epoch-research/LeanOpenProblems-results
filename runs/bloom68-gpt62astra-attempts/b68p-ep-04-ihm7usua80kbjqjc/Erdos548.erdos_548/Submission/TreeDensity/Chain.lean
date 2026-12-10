import Mathlib

/-! Integer-scaled prefix-gap sums. `mass U f` sums the value of `f` over all
prefixes in all permutations of `U`. The two recurrences remove respectively
the last or first label. No probability or optional stopping axioms are used. -/
namespace Erdos548.AverageStopping
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α]

def mass (U : Finset α) (f : Finset α → ℕ) : ℕ :=
  ∑ S ∈ U.powerset, S.card.factorial * (U \ S).card.factorial * f S

theorem mass_mono {U : Finset α} {f g : Finset α → ℕ} (h : ∀ S ⊆ U, f S ≤ g S) :
    mass U f ≤ mass U g := by
  apply sum_le_sum; intro S hS; exact Nat.mul_le_mul_left _ (h S (mem_powerset.mp hS))

theorem mass_congr {U : Finset α} {f g : Finset α → ℕ} (h : ∀ S ⊆ U, f S = g S) :
    mass U f = mass U g := le_antisymm (mass_mono fun S hS => (h S hS).le)
      (mass_mono fun S hS => (h S hS).ge)

theorem mass_dual (U : Finset α) (f : Finset α → ℕ) : mass U (fun S => f (U \ S)) = mass U f := by
  unfold mass
  apply sum_nbij' (U \ ·) (U \ ·) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
  intro S h; dsimp; rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)]; ring

theorem mass_last (U : Finset α) (f : Finset α → ℕ) :
    mass U f = U.card.factorial * f U + ∑ v ∈ U, mass (U.erase v) f := by
  classical
  have step (v : α) (hv : v ∈ U) : mass (U.erase v) f = ∑ S ∈ U.powerset,
        if v ∉ S then S.card.factorial * ((U \ S).card - 1).factorial * f S else 0 := by
    have e : (U.erase v).powerset = U.powerset.filter (fun S => v ∉ S) := by
      ext S; simp [subset_erase]
    unfold mass; rw [e, ← sum_filter]; apply sum_congr rfl
    intro S h; have hvS := (mem_filter.mp h).2
    rw [erase_sdiff_comm, card_erase_of_mem (mem_sdiff.mpr ⟨hv,hvS⟩)]
  -- sum over all S != U by counting choices of the last vertex
  have aux : ∑ v ∈ U, mass (U.erase v) f = ∑ S ∈ U.powerset.erase U,
        S.card.factorial * (U \ S).card.factorial * f S := by
    rw [sum_congr rfl step, sum_comm]
    have h (S : Finset α) (hs : S ∈ U.powerset) :
        (∑ v ∈ U, if v ∉ S then S.card.factorial * ((U \ S).card-1).factorial * f S else 0) =
          if S ≠ U then S.card.factorial * (U \ S).card.factorial * f S else 0 := by
      rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul]
      by_cases he : S = U
      · subst S; simp
      · rw [if_pos he]
        have lt : S.card < U.card := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.mp hs) he)
        have pos : 0 < (U \ S).card := by rw [card_sdiff_of_subset (mem_powerset.mp hs)]; omega
        generalize (U \ S).card = d at pos ⊢; cases d with
        | zero => omega
        | succ d => simp [Nat.factorial_succ, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    rw [sum_congr rfl h, ← sum_filter]; congr 1; ext; simp [and_comm]
  rw [aux, add_comm, mass, ← sum_erase_add U.powerset (fun S => S.card.factorial*(U \ S).card.factorial*f S)
      (mem_powerset_self U)]; simp

theorem mass_first (U : Finset α) (f : Finset α → ℕ) :
    mass U f = U.card.factorial * f ∅ + ∑ v ∈ U, mass (U.erase v) (fun S => f (insert v S)) := by
  rw [← mass_dual U f, mass_last, sdiff_self]; congr 1
  apply sum_congr rfl; intro v hv
  rw [← mass_dual (U.erase v) (fun S => f (insert v S))]
  apply mass_congr; intro S hs; congr 1; ext a
  simp only [mem_sdiff, mem_insert, mem_erase]; have := (subset_erase.mp hs).2; grind

/-- Zero on success, one on failure. -/
def miss (P : Finset α → Prop) (S : Finset α) : ℕ := by classical exact if P S then 0 else 1

omit [DecidableEq α] in
theorem miss_le {P Q : Finset α → Prop} {S T : Finset α} (h : Q T → P S) : miss P S ≤ miss Q T := by
  classical
  by_cases hQ : Q T <;> by_cases hP : P S <;> simp_all [miss]

def join (P Q : Finset α → Prop) (S : Finset α) : Prop :=
  ∃ a b : Finset α, a ⊆ S ∧ b ⊆ S ∧ Disjoint a b ∧ P a ∧ Q b

theorem mass_join (U : Finset α) (P Q : Finset α → Prop) :
    mass U (miss (join P Q)) ≤ mass U (miss P) + mass U (miss Q) := by
  classical
  induction U using Finset.strongInductionOn generalizing P
  rename_i U ih

  by_cases hP : P ∅
  · apply le_trans ?_ (Nat.le_add_left _ _)
    apply mass_mono; intro S _; apply miss_le
    exact fun hQ => ⟨∅, S, empty_subset _, Subset.rfl, disjoint_empty_left S, hP, hQ⟩
  have sub (v : α) (hv : v ∈ U) : mass (U.erase v) (fun S => miss (join P Q) (insert v S)) ≤
      mass (U.erase v) (fun S => miss P (insert v S)) + mass (U.erase v) (miss Q) := by
    apply le_trans ?_ (ih _ (erase_ssubset hv) (fun S => P (insert v S)))
    apply mass_mono; intro S hS; apply miss_le
    rintro ⟨a,b,ha,hb,hd,h1,h2⟩
    refine ⟨insert v a,b,insert_subset_insert _ ha, hb.trans (subset_insert _ _), ?_,h1,h2⟩
    exact disjoint_insert_left.mpr ⟨fun hm => (subset_erase.mp hS).2 (hb hm), hd⟩
  have base : miss (join P Q) ∅ ≤ miss P ∅ := by simp [miss, hP]; split <;> decide
  have := add_le_add (Nat.mul_le_mul_left U.card.factorial base) (sum_le_sum sub)
  rw [sum_add_distrib, ← add_assoc, ← mass_first U (miss P), ← mass_first U (miss (join P Q))] at this
  exact this.trans (Nat.add_le_add_left (by rw [mass_last U (miss Q)]; omega) _)

end
end Erdos548.AverageStopping
