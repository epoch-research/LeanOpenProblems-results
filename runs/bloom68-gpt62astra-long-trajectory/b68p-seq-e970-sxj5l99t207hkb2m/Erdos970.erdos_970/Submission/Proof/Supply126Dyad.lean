import Submission.Proof.Supply126Slots
import Submission.Proof.Supply126Sift

/-! # Absolute dyadic density, uniformly in the slot order and pole bounds -/
namespace Erdos970.Research.Supply126
open Finset
noncomputable section

local instance (S : Finset ℕ) (n : ℕ) : Decidable (Free S n) := inferInstanceAs (Decidable (∀ p ∈ S, ¬ p ∣ n))

def good (T D S : Finset ℕ) (r V : ℕ) : Finset ℕ := (dyad V).filter fun n =>
  Squarefree n ∧ Free T n ∧ Free D n ∧ r ≤ (marks S n).card

theorem mem_good {T D S : Finset ℕ} {r V n : ℕ} : n ∈ good T D S r V ↔
    n ∈ dyad V ∧ Squarefree n ∧ Free T n ∧ Free D n ∧ r ≤ (marks S n).card := mem_filter

structure Admissible (T D S : Finset ℕ) (r V : ℕ) : Prop where
  slotPrime : ∀ p ∈ S, p.Prime
  targetOdd : ∀ p ∈ T, p.Coprime 4
  order : 1 ≤ r
  slotsMass : 32*(r:ℝ) ≤ recip S
  targetMass : recip T ≤ 7/10
  defectMass : recip D ≤ 1/1000
  slotRound : 3*(S.card:ℝ)^2 ≤ V
  sieveRound : 1+2*(Nat.sqrt (2*V):ℝ)+2*T.card ≤ V/200

/-- An absolute density (including after optional defect deletion).
The target budget .70 is strictly larger than log 2. -/
theorem dyad_supply {T D S : Finset ℕ} {r V : ℕ} (a : Admissible T D S r V) :
    (V:ℝ)/128 ≤ (good T D S r V).card := by
  let G := good T D S r V
  let C := clean4 V
  let A := C.filter fun n => ¬ Squarefree n
  let B := C.filter fun n => ¬ Free T n
  let E := (dyad V).filter fun n => ¬ Free D n
  let F := (dyad V).filter fun n => (marks S n).card < r
  have cover : C ⊆ G ∪ A ∪ B ∪ E ∪ F := by
    intro n hn
    have hv : n ∈ dyad V := (mem_filter.mp hn).1
    simp only [G,A,B,E,F,good,mem_union,mem_filter,hn,hv,true_and]
    rcases le_or_gt r (marks S n).card with hh | hh <;> tauto
  have hc : (C.card:ℝ) ≤ G.card+A.card+B.card+E.card+F.card := by
    exact_mod_cast calc C.card ≤ _ := card_le_card cover
                        _ ≤ _ := card_union_le ..
                        _ ≤ _ := Nat.add_le_add_right (card_union_le ..) _
                        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_union_le ..) _) _
                        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le ..) _) _) _
  have hA := odd_square_loss V
  have hB := (target_loss V a.targetOdd).trans (add_le_add
    (mul_le_mul_of_nonneg_left a.targetMass (show 0 ≤ 3/4*(V:ℝ) by positivity)) (le_refl _))
  have hE := (defect_loss V D).trans (mul_le_mul_of_nonneg_left a.defectMass (by positivity))
  have hF := few_slots a.slotPrime a.order a.slotsMass a.slotRound
  change (A.card:ℝ) ≤ _ at hA; change (B.card:ℝ) ≤ _ at hB
  change (E.card:ℝ) ≤ _ at hE; change (F.card:ℝ) ≤ _ at hF
  change _ ≤ (G.card:ℝ)
  have hC : 3/4*(V:ℝ)-1 ≤ C.card := clean4_lower V
  linarith only [hA,hB,hE,hF,hC,hc,a.sieveRound,Nat.cast_nonneg (α := ℝ) V]

/-- Uniform harmonic supply in one dyad. -/
theorem dyad_harmonic {T D S : Finset ℕ} {r V : ℕ} (a : Admissible T D S r V) :
    1/256 ≤ recip (good T D S r V) := by
  have hv : 0 < (V:ℝ) := by
    have := a.sieveRound; linarith only [this, Nat.cast_nonneg (α := ℝ) (Nat.sqrt (2*V)),Nat.cast_nonneg (α := ℝ) T.card]
  calc (1:ℝ)/256 ≤ (good T D S r V).card * (2*(V:ℝ))⁻¹ := by
        rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]; linarith only [dyad_supply a]
       _ = ∑ _n ∈ good T D S r V, (2*(V:ℝ))⁻¹ := by simp
       _ ≤ _ := sum_le_sum fun n hn => by
          obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hn).1
          exact inv_anti₀ (by exact_mod_cast (show 0<n by omega)) (by exact_mod_cast h₂)

end
end Erdos970.Research.Supply126
