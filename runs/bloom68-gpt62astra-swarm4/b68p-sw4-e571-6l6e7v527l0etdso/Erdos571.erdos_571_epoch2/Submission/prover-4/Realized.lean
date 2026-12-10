import Submission.ExponentRecursion
import Submission.PackedModel
import Submission.BasePattern

/-! Finite rooted templates realizing an excess exponent.  Counts are kept in `ℚ`;
only an extremal estimate itself is stated in `ℝ`. -/

open SimpleGraph Filter Asymptotics
open Fintype (card)
open Erdos571.Lower (Pattern)

namespace Erdos571.Anchor

/-- The upper extremal estimate at excess `x`. -/
abbrev PowerUpper {V : Type*} (G : SimpleGraph V) (x : ℚ) : Prop :=
  (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) ^ (1 + (x : ℝ)))

private lemma extremalNumber_at_zero {V : Type*} (G : SimpleGraph V) : extremalNumber 0 G = 0 := by
  have h : extremalNumber (card (Fin 0)) G ≤ 0 := (extremalNumber_le_iff G 0).mpr (by
    intro H _ _
    simpa using H.card_edgeFinset_le_card_choose_two)
  simpa using h

/-- Exchange a Big-O estimate for the uniform constant used by the upper transform.
There is no exception at `n = 0`, since a graph on no vertices has no edges. -/
theorem powerUpper_iff_uniform {V : Type*} (G : SimpleGraph V) (x : ℚ) :
    PowerUpper G x ↔ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (extremalNumber n G : ℝ) ≤ C * (n : ℝ) ^ (1 + (x : ℝ)) := by
  constructor
  · intro hu
    obtain ⟨C,hC,h⟩ := bound_of_isBigO_nat_atTop hu
    refine ⟨C,hC,fun n => ?_⟩
    by_cases hn : n = 0
    · subst n
      rw [extremalNumber_at_zero, Nat.cast_zero]
      exact mul_nonneg hC.le (Real.rpow_nonneg (by positivity) _)
    · have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have h' := h (x := n) (Real.rpow_pos_of_pos hn' _).ne'
      simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h'
  · rintro ⟨C,_,h⟩
    refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun n => ?_⟩
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h n

/-- Data retained in the induction.  Index types can be *any* finite small types:
the sum and product types made by the graph transform need not be relabelled. -/
structure Realization (x : ℚ) where
  R : Type
  A : Type
  B : Type
  [finR : Fintype R]
  [finA : Fintype A]
  [finB : Fintype B]
  [neA : Nonempty A]
  D : Pattern R A B
  good : Good D
  edges_pos : 0 < card B
  hab : card A ≤ card B
  count_eq : x = 1 - (card A : ℚ) / card B
  upper : ∀ t : ℕ, 0 < t → PowerUpper (D.power t) x

/-- A rational excess realized by one finite good template with the right counts
and an upper bound for every positive power. -/
def Realized (x : ℚ) : Prop := Nonempty (Realization x)

theorem realized_of_data {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [Nonempty A]
    (x : ℚ) (D : Pattern R A B) (γ : Good D) (hb : 0 < card B) (hab : card A ≤ card B)
    (hcount : x = 1 - (card A : ℚ) / card B)
    (upper : ∀ t : ℕ, 0 < t → PowerUpper (D.power t) x) : Realized x :=
  ⟨{ R := R, A := A, B := B, D := D, good := γ, edges_pos := hb, hab := hab,
     count_eq := hcount, upper := upper }⟩

/-- Every positive power of the endpoint-rooted two-edge path is a forbidden
spider with a linear extremal bound. -/
theorem base_power_upper (t : ℕ) (ht : 0 < t) : PowerUpper (base.power t) 0 :=
  (powerUpper_iff_uniform _ _).mpr (by simpa only [Rat.cast_zero] using base_upper_zero t ht)

/-- The two nonroots and two edges of the rooted path give excess `1 - 2/2 = 0`. -/
theorem Realized.base : Realized 0 :=
  realized_of_data 0 Erdos571.Anchor.base base_good (by simp) (by rfl) (by norm_num) base_power_upper

/-- Extract a *single* bipartite witness: the clean-power lower bound in
`finWitness_of_power_upper` selects the required power. -/
theorem witness {x : ℚ} (hx : Realized x) : FinWitness x := by
  obtain ⟨⟨R,A,B,D,γ,_,hab,hcount,upper⟩⟩ := hx
  refine finWitness_of_power_upper D x hab ?_ 1
    (fun t ht => ⟨γ.power_isBipartite t, upper t ht⟩)
  rw [hcount]
  push_cast
  ring

/-- If the graph step constructs a template on the specified vertex and edge
types, then its upper bounds suffice: `anchor_counts` supplies its exact exponent.
Here `h` is the number of interior vertices in each replacement path (`k = h+1`). -/
theorem stepFromCounts {x : ℚ} (hx : Realized x) (h : ℕ)
    (produce : ∀ {R A B : Type} [Fintype R] [Fintype A] [Fintype B] [Nonempty A]
      (D : Pattern R A B) (_ : Good D), (∀ t : ℕ, 0 < t → PowerUpper (D.power t) x) →
      ∃ (D' : Pattern (R ⊕ Bool) (A ⊕ B × Fin h) ((B × Fin (h+1)) ⊕ A)) (_ : Good D'),
        ∀ t : ℕ, 0 < t → PowerUpper (D'.power t) (1 / (((h+1 : ℕ) : ℚ) + 1 - x))) :
    Realized (1 / (((h+1 : ℕ) : ℚ) + 1 - x)) := by
  obtain ⟨⟨R,A,B,D,γ,hb,_,hcount,upper⟩⟩ := hx
  obtain ⟨D',γ',upper'⟩ := produce D γ upper
  have ha : 0 < card A := Fintype.card_pos
  refine realized_of_data _ D' γ' ?_ ?_ ?_ upper'
  · simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
      Nat.add_pos_right (card B * (h+1)) ha
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_succ]
    omega
  · rw [hcount]
    simpa [Nat.mul_comm] using (anchor_counts ha hb (Nat.succ_pos h)).symm

end Erdos571.Anchor
