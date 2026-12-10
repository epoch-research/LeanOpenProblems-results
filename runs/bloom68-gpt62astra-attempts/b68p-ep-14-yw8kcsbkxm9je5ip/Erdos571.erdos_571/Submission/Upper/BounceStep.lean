import Submission.Upper.BounceFilter
import Submission.Upper.BounceThin
import Submission.Upper.BounceLift

/-! # One quantitative path-length induction step

Four terms have to be paid for: non-proper-light paths, prefix deletions,
endpair deletions and the final supported family. Each gets its own `1/B`
budget, `B = 4(A+1)`. The prefix threshold is `⌊D/B⌋`, not a lower bound
on the minimum degree of the host.
-/

namespace Erdos571.Local.Bounce
open Finset SimpleGraph Batch

variable {W : Type} {H : SimpleGraph W}

/-- Select the earlier cutoffs at the newly requested (possibly much
smaller) tolerance. Take a common degree threshold only over this finite
range. No later cutoff occurs in these choices. -/
private lemma earlier {j : ℕ} (B : ℕ) (prev : ∀ d, 2 ≤ d → d < j → Few H d) :
    ∃ (cut : ℕ → ℕ) (N : ℕ), ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      N ≤ D → (∀ v, G.degree v ≤ D) → H.Free G → ∀ d, 2 ≤ d → d < j →
        B * (rawRichPaths G d (cut d)).card ≤ n * D^d := by
  classical
  have per (d : ℕ) : ∃ s N : ℕ, 2 ≤ d → d < j → ∀ (n D : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      N ≤ D → (∀ v, G.degree v ≤ D) → H.Free G → B * (rawRichPaths G d s).card ≤ n * D^d := by
    by_cases hd : 2 ≤ d ∧ d < j
    · obtain ⟨s,N,good⟩ := prev d hd.1 hd.2 B
      exact ⟨s,N,fun _ _ ↦ good⟩
    · exact ⟨0,0,fun h₂ hj ↦ (hd ⟨h₂,hj⟩).elim⟩
  choose cut start good using per
  refine ⟨cut,(Ico 2 j).sup start,?_⟩
  intro n D G _ hD deg free d h₂ hj
  exact good d h₂ hj n D G ((le_sup (f := start) (mem_Ico.mpr ⟨h₂,hj⟩)).trans hD) deg free

/-- Charge the retained family to the chosen support estimate. In the odd
case, multiply by at most `D` completions per used prefix. -/
private lemma support_charge {n D m k Q S B h t : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (deg : ∀ v, G.degree v ≤ D) {P : Finset (Segment G (m+1))} (core : Core P S) (hm : 0 < m)
    (parity : (h = m+1 ∧ m+1+2*t = k) ∨ (h = m ∧ m+1+2*t+1 = k))
    (room : k*Q+2*k+2 < S) (small : B * (supportPaths G h k Q).card ≤ n*D^h) :
    B*P.card ≤ n*D^(m+1) := by
  classical
  rcases parity with ⟨hh,len⟩ | ⟨hh,len⟩ <;> subst h
  · have sub : P ⊆ supportPaths G (m+1) k Q := fun _ hp ↦ mem_support.mpr (core.rich_even hm len room hp)
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans small
  · have sub : P.image initial ⊆ supportPaths G m k Q := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact mem_support.mpr (core.rich_odd hm len room hp)
    calc
      B*P.card ≤ B*(D*(P.image initial).card) := Nat.mul_le_mul_left _ (card_le_prefixes deg _)
      _ = (B*(P.image initial).card)*D := by ring
      _ ≤ (n*D^m)*D := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ (card_le_card sub)).trans small)
      _ = _ := by rw [pow_succ,mul_assoc]

/-- Transfer a `FewSupport` estimate at the correct parity support to the
raw `Few` estimate for the next length. -/
theorem few_step {m h k t : ℕ} (hm : 0 < m)
    (parity : (h = m+1 ∧ m+1+2*t = k) ∨ (h = m ∧ m+1+2*t+1 = k))
    (prev : ∀ d, 2 ≤ d → d < m+1 → Few H d) (lift : FewSupport H h k) : Few H (m+1) := by
  classical
  intro A
  let B := 4*(A+1)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨cut,N,early⟩ := earlier (B*((m+1)+1)^2) prev
  obtain ⟨L,bound⟩ := counts_exist cut m
  obtain ⟨Q,N',sup⟩ := lift B
  let S := k*Q+2*k+3
  let E := pairMin (m+1) L S
  refine ⟨B*E,max (max N N') (B*S),?_⟩
  intro n D G inst hD deg free
  have hN := (le_max_left N N').trans ((le_max_left ..).trans hD)
  have hN' := (le_max_right N N').trans ((le_max_left ..).trans hD)
  let R := rawRichPaths G (m+1) (B*E)
  let U := R.filter (LightTo cut m)
  let bad := R.filter fun p ↦ ¬LightTo cut m p
  let M := n*D^(m+1)
  have loss₀ : B * bad.card ≤ M := by
    simpa only [Fintype.card_fin,Nat.add_sub_cancel] using proper_loss hB deg R cut (by
      intro d hd hj
      simpa only [Fintype.card_fin] using early n D G hN deg free d hd hj)
  have eq : U.card + bad.card = R.card := card_filter_add_card_filter_not (LightTo cut m)
  let u := D/B
  have su : S ≤ u := (Nat.le_div_iff_mul_le hB).mpr <| (Nat.mul_comm ..).le.trans ((le_max_right ..).trans hD)
  obtain ⟨P,_,core,loss⟩ := thin_core U (fun _ hp ↦ (mem_filter.mp hp).2) bound su
  have loss₁ : B * fee initial u U ≤ M := by
    have cnt := paths_card_le deg (U.image initial)
    rw [Fintype.card_fin] at cnt
    calc
      _ = (U.image initial).card * ((D/B)*B) := by unfold fee u; ring
      _ ≤ (n*D^m)*D := Nat.mul_le_mul cnt (Nat.div_mul_le_self D B)
      _ = M := by dsimp [M]; rw [pow_succ,mul_assoc]
  have loss₂ : B * fee ends E U ≤ M := by
    have cnt := pair_charge (s := B*E) deg (show 2 ≤ m+1 by omega) U (filter_subset ..)
    rw [fee_eq]
    simpa only [M,Fintype.card_fin,mul_comm,mul_assoc,mul_left_comm] using cnt
  have loss₃ : B * P.card ≤ M := support_charge deg core hm parity (by dsimp [S]; omega)
    (sup n D G hN' deg free)
  change A * R.card ≤ M
  have total : B * R.card ≤ 4*M := by
    change U.card ≤ P.card + fee initial u U + fee ends E U at loss
    have ht := Nat.mul_le_mul_left B (show R.card ≤ bad.card + P.card + fee initial u U + fee ends E U by omega)
    simp only [Nat.mul_add] at ht
    omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    4*(A*R.card) = (4*A)*R.card := (Nat.mul_assoc ..).symm
    _ ≤ B*R.card := Nat.mul_le_mul_right _ (by dsimp [B]; omega)
    _ ≤ _ := total

end Erdos571.Local.Bounce
