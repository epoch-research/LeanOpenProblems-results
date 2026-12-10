import Submission.GlobalRotation184
import Submission.GlobalPacking184
import Submission.GlobalPotential184

/-! Induction for the reduction. The real budget is the sum of the degree
potential and a fixed credit on each unretired vertex. -/
namespace EG184.Global
variable {V : Type*}

/-- A nonempty set of vertices can be made isolated, paying a bounded
number of pieces per vertex actually retired. -/
def Retirement (K : ℕ) (E : Finset (Sym2 V)) (U : Finset V) : Prop :=
  ∃ (D : List (Finset (Sym2 V))) (A : Finset V), Packing D E ∧ A.Nonempty ∧ A ⊆ U ∧
    D.length ≤ K * A.card ∧ ∀ x ∈ A, ∀ y, s(x,y) ∈ E → s(x,y) ∈ used D

/-- It suffices to process just the patches supplied by endpoint rotation. -/
def PatchRule (K : ℕ) (V : Type*) : Prop :=
  ∀ (E : Finset (Sym2 V)) (U S W : Finset V), On E U → S.Nonempty → S ⊆ W → W ⊆ U →
    W.card ≤ 3 * S.card → (∑ x ∈ S, weight (nb E U x).card) ≤ 3 →
    (∀ x ∈ S, ∀ y, s(x,y) ∈ E → y ∈ W) → Retirement K E U

open Classical in
private theorem advance (K : ℕ) (rule : PatchRule K V) {U : Finset V} {E : Finset (Sym2 V)}
    (hu : U.Nonempty) (onE : On E U) :
    ∃ (D : List (Finset (Sym2 V))) (W : Finset V), Packing D E ∧ On (E \ used D) W ∧
      (E \ used D).card + W.card < E.card + U.card ∧
      (D.length : ℝ) + pot (E \ used D) W + K * W.card ≤ pot E U + K * (U.card : ℝ) := by
  classical
  let w := fun x => weight (nb E U x).card
  rcases rotation_alternative hu onE w (fun _ => weight_nonneg _) (fun _ => weight_le_one _) with
    ⟨B, A, hB, hc, hA, hwt, htouch⟩ | ⟨S, W, hs, hSW, hWU, hcard, hwt, hall⟩
  · have hn : A.Nonempty := by
      by_contra! h; simp [h] at hwt; linarith
    obtain ⟨x, hx⟩ := hn
    obtain ⟨y, hy⟩ := htouch x hx
    have hlt := Finset.card_lt_card (Finset.sdiff_ssubset hB ⟨s(x,y), hy⟩)
    refine ⟨[B], U, pack_one hB hc, ?_, ?_, ?_⟩
    · intro a b he; exact onE _ _ (Finset.mem_sdiff.mp he).1
    · simpa [used_one] using hlt
    · simp only [List.length_singleton, Nat.cast_one, used_one]
      dsimp [w] at hwt; linarith [pot_delete onE hB hA htouch]
  · obtain ⟨D, A, hD, hn, hA, hlen, hcov⟩ := rule E U S W onE hs hSW hWU hcard hwt hall
    refine ⟨D, U \ A, hD, residual_on onE hcov, ?_, ?_⟩
    · have := Finset.card_lt_card (Finset.sdiff_ssubset hA hn)
      have := Finset.card_le_card (Finset.sdiff_subset (s := E) (t := used D)); omega
    · have hpot := pot_mono (Finset.sdiff_subset (s := E) (t := used D)) (Finset.sdiff_subset (s := U) (t := A))
      have hlin : (D.length : ℝ) ≤ (K : ℝ) * A.card := by exact_mod_cast hlen
      have hcard' : ((U \ A).card : ℝ) + A.card = U.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hA
      linarith only [hpot, hlin, congrArg (fun z : ℝ => K * z) hcard']

/-- Repeated steps terminate because each removes either a vertex or an edge. -/
theorem amortized (K : ℕ) (rule : PatchRule K V) (U : Finset V) (E : Finset (Sym2 V)) (onE : On E U) :
    ∃ D, Packing D E ∧ used D = E ∧ (D.length : ℝ) ≤ pot E U + K * (U.card : ℝ) := by
  classical
  by_cases hu : U.Nonempty
  · obtain ⟨P, W, hP, hon, hlt, hpay⟩ := advance K rule hu onE
    obtain ⟨Q, hQ, hfull, hlen⟩ := amortized K rule W (E \ used P) hon
    obtain ⟨hpq, heq⟩ := finish_append hP hQ hfull
    refine ⟨P ++ Q, hpq, heq, ?_⟩
    simp only [List.length_append, Nat.cast_add]; linarith
  · have hU : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
    subst U; have he := card_on onE; simp at he; subst E
    exact ⟨[], ⟨by simp, by simp, by simp⟩, by simp [used], by simp [pot]⟩
termination_by E.card + U.card

end EG184.Global
