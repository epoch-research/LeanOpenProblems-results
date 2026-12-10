import Submission.Proof66.Work66.SlotConic
import Submission.Proof66.Work66.MkSlot
/-! # Interface for protected finite prime-field slots -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace E66.Slot

/-- The bounded triangular antidiagonal where the left-root colors collide. -/
noncomputable def irregularLabels (l : Slot) (J K sx sy : ℕ) : Finset ℕ := by
  classical
  exact (range J).filter (fun u => u ≤ K ∧ K-u < J ∧ ¬ l.regular u (K-u) sx sy)

@[simp] theorem mem_irregularLabels {l : Slot} {J K sx sy u : ℕ} :
    u ∈ l.irregularLabels J K sx sy ↔ u < J ∧ u ≤ K ∧ K-u < J ∧ ¬ l.regular u (K-u) sx sy := by
  simp only [irregularLabels,mem_filter,mem_range]

/-- The parameters `(T,J,r)` are the common denominator shift, the number of in-use rows,
and the degree loss in the collision hash. This records exactly the uniform facts later
needed of the finite prime-field masks. -/
structure IsProtected (T J r : ℕ) (l : Slot) : Prop where
  prime : l.p.Prime
  oddp : 2 < l.p
  large : 2*(T+J)<l.p
  irregular : ∀ K sx sy, (l.irregularLabels J K sx sy).card ≤ 2*(2*r-1)
  root_count : letI : Fact l.p.Prime := ⟨prime⟩
    ∀ u < J, ∀ v < J, ∀ sx < l.p, ∀ sy < l.p, ((l.roots u v sx sy).card : ℤ) =
      1 + quadraticChar (ZMod l.p) (↑(T+u) * ↑(T+v)) *
          quadraticChar (ZMod l.p) ((↑(T+u) + ↑(T+v)) * sy - (sx : ZMod l.p)^2)

private theorem denom_ne_zero {p a : ℕ} [Fact p.Prime] (ha : 0 < a) (hp : a < p) : (a:ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff a p).not.mpr (Nat.not_dvd_of_pos_of_lt ha hp)

/-- The exact character-count part of the final slot packaging only needs a lower prime bound
and positivity of the shift. -/
theorem isProtected_mk_of_irregular {p S T J r : ℕ} [Fact p.Prime] (hS : 1<S) (hT : 0<T)
    (hp : 2<p) (hlarge : 2*(T+J)<p) {Γ : Type*} [Fintype Γ] [Nonempty Γ] (H : ZMod p → Γ)
    (irreg : ∀ K sx sy, ((E66.mkParabolicSlot p S T hS H).irregularLabels J K sx sy).card ≤ 2*(2*r-1)) :
    IsProtected T J r (E66.mkParabolicSlot p S T hS H) := by
  refine ⟨(Fact.out : p.Prime),hp,hlarge,irreg,?_⟩
  intro u hu v hv sx hsx sy hsy
  refine card_roots_conic _ (P := p) rfl (by omega) hsx hsy ((T+u : ℕ) : ZMod p) ((T+v : ℕ) : ZMod p) ?_ ?_ ?_ ?_ ?_
  · exact denom_ne_zero (by omega) (by omega)
  · exact denom_ne_zero (by omega) (by omega)
  · rw [← Nat.cast_add]
    exact denom_ne_zero (by omega) (by omega)
  · intro x _; exact E66.mkParabolicSlot_cast_val _ _
  · intro x _; exact E66.mkParabolicSlot_cast_val _ _

end E66.Slot
