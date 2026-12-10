import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.CongrExclamation

/-!
# Exact-size finite subset averaging, without probability or division

Choose a subset of the required cardinality maximizing its natural weight.
Exchanging one element proves every chosen weight is at least every unchosen
weight. Double summation then proves the exact average inequality. This covers
zero size and full size as well as every intermediate size, without floors.
-/
namespace Sector713
open Finset
universe u
variable {V : Type u} [DecidableEq V]

/-- The deterministic fixed-size averaging inequality, with all factors paid. -/
theorem exists_subset_average (B : Finset V) (w : V → ℕ) (a : ℕ) (ha : a ≤ B.card) :
    ∃ T ⊆ B, T.card = a ∧ a * (∑ v ∈ B, w v) ≤ B.card * (∑ v ∈ T, w v) := by
  obtain ⟨U, hUB, hUa⟩ := Finset.exists_subset_card_eq ha
  have hp : (B.powersetCard a).Nonempty := ⟨U, Finset.mem_powersetCard.mpr ⟨hUB, hUa⟩⟩
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (B.powersetCard a) (fun S => ∑ v ∈ S, w v) hp
  obtain ⟨hTB, hTa⟩ := Finset.mem_powersetCard.mp hT
  have hcompare : ∀ x ∈ T, ∀ y ∈ B \ T, w y ≤ w x := by
    intro x hx y hy
    obtain ⟨hyB, hyT⟩ := Finset.mem_sdiff.mp hy
    have hyE : y ∉ T.erase x := fun h => hyT (Finset.mem_of_mem_erase h)
    have hsub : insert y (T.erase x) ⊆ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hyB
      · exact hTB (Finset.mem_of_mem_erase hz)
    have hcard : (insert y (T.erase x)).card = a := by
      rw [Finset.card_insert_of_notMem hyE, Finset.card_erase_of_mem hx]
      have hpos := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hswap := hmax (insert y (T.erase x)) (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
    rw [Finset.sum_insert hyE] at hswap
    have hsum := Finset.sum_erase_add T w hx
    omega
  have hsum : T.card * (∑ y ∈ B \ T, w y) ≤ (B \ T).card * (∑ x ∈ T, w x) := by
    calc
      T.card * (∑ y ∈ B \ T, w y) = ∑ x ∈ T, ∑ y ∈ B \ T, w y := by simp
      _ ≤ ∑ x ∈ T, ∑ y ∈ B \ T, w x := by
        exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hcompare x hx y hy
      _ = (B \ T).card * (∑ x ∈ T, w x) := by simp [Finset.mul_sum, Nat.mul_comm]
  have hs := Finset.sum_sdiff (f := w) hTB
  have hc := Finset.card_sdiff_add_card_eq_card hTB
  refine ⟨T, hTB, hTa, ?_⟩
  rw [← hTa, ← hs, ← hc, Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add_right hsum _

end Sector713
