import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepLatinRepairCoreBasic

/-! Exact counting tools for the cardinality step. -/
noncomputable section
open scoped BigOperators
namespace LatinRepairCore
attribute [local instance] Classical.propDecidable

variable {X : Type*} [Fintype X] [Nonempty X]

lemma mass_mul_card (P : X → Prop) :
    mass P * Fintype.card X = (Fintype.card {x // P x} : ℝ) := by
  rw [mass_eq_card, div_mul_cancel₀ _ card_pos_real.ne']
  congr 1
  exact (Fintype.card_subtype P).symm

lemma mass_le_card_of_injective {Y : Type*} [Fintype Y] {P : X → Prop}
    (f : {x // P x} → Y) (hf : Function.Injective f) :
    mass P * Fintype.card X ≤ (Fintype.card Y : ℝ) := by
  rw [mass_mul_card]
  exact_mod_cast Fintype.card_le_of_injective f hf

section GroupCounting
variable {G Y : Type*} [Group G] [Fintype G] [Fintype Y]

/-- Pairs from an indexed subset whose ratio is `h`. When `φ` is injective,
this fiber has cardinality `|A ∩ hA|`, where `A = range φ`. -/
def MulFiber (φ : Y → G) (h : G) := {p : Y × Y // φ p.1 = h * φ p.2}

instance (φ : Y → G) (h : G) : Fintype (MulFiber φ h) := by
  unfold MulFiber
  infer_instance

/-- Each ordered pair has exactly one group ratio. -/
def mulFiberEquiv (φ : Y → G) : (Σ h, MulFiber φ h) ≃ Y × Y where
  toFun s := s.2.val
  invFun p := ⟨φ p.1 * (φ p.2)⁻¹, ⟨p, by simp [mul_assoc]⟩⟩
  left_inv := by
    rintro ⟨h, ⟨⟨u, v⟩, hp⟩⟩
    dsimp at hp ⊢
    have hh : φ u * (φ v)⁻¹ = h := by rw [hp]; simp [mul_assoc]
    apply Sigma.ext hh
    exact (Subtype.heq_iff_coe_eq (fun p => by
      change φ p.1 = (φ u * (φ v)⁻¹) * φ p.2 ↔ φ p.1 = h * φ p.2
      rw [hh])).2 rfl
  right_inv := fun _ => rfl

/-- The exact overlap double-counting identity. -/
lemma sum_card_mulFiber (φ : Y → G) :
    (∑ h : G, Fintype.card (MulFiber φ h)) = Fintype.card Y ^ 2 := by
  rw [← Fintype.card_sigma, Fintype.card_congr (mulFiberEquiv φ), Fintype.card_prod]
  ring

lemma card_mul_le_of_fibers (φ : Y → G) {c : ℝ}
    (hc : ∀ h : G, c ≤ (Fintype.card (MulFiber φ h) : ℝ)) :
    (Fintype.card G : ℝ) * c ≤ (Fintype.card Y : ℝ) ^ 2 := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun h _ => hc h)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.cast_sum, sum_card_mulFiber, Nat.cast_pow] using hh

end GroupCounting
end LatinRepairCore
