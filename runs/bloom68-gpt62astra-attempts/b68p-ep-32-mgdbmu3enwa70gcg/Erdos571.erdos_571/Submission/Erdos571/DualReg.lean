import Submission.Erdos571.DualRegCount
import Submission.Erdos571.DualRegInduce

/-! # From almost-regular marked hosts to all marked hosts (§4)
The extraction costs a factor of four in the density multiplier. The
regularity ratio depends only on the exponent, not on either mark bound.
The vertices of the extracted host are a subtype of the input vertices. -/
namespace E571Work.Dual
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {U E V M : Type}

/-- A dense host has a nonempty induced regular host, at the same exponent
and with the specified lower multiplier for its *own* order. -/
theorem regular_induce [Fintype V] (H : Host V M) {β C : ℝ}
    (hβ : 0 < β) (h₁ : β ≤ 1) (hC : 0 < C)
    (he : (4*C) * (Fintype.card V : ℝ)^(1+β) < Nat.card H.G.edgeSet) :
    ∃ (T : Finset V) (d : ℝ), T.Nonempty ∧ C ≤ d ∧ C*(Fintype.card T : ℝ)^β ≤ d ∧
      Regular (H.induce T) d (8*Reg.scale β) := by
  have hmass : 8*C*((univ : Finset V).card : ℝ)^(1+β) < Densify.mass H.G univ univ := by
    rw [card_univ, Densify.mass_univ]
    rw [Nat.card_eq_fintype_card, card_edgeSet] at he
    linarith only [he]
  obtain ⟨T,_,d,hT,hd,hdeg⟩ := Reg.regular_set H.G univ hβ h₁ hC hmass
  have hsize : 1 ≤ (T.card : ℝ) := by exact_mod_cast one_le_card.mpr hT
  refine ⟨T,d,hT,(le_mul_of_one_le_right hC.le (Real.one_le_rpow hsize hβ.le)).trans hd,
    by simpa only [Fintype.card_coe] using hd,?_⟩
  intro v
  rw [H.degree_induce]
  exact hdeg v.val v.property

/-- It even suffices to prove the regular-host result for positive list
and star bounds, with the additional order-independent floor `C ≤ d`. -/
theorem robust_of_regular_with_floor (F : Frame U E) {β : ℝ} (hβ : 0 < β) (h₁ : β < 1)
    (hreg : ∀ (b B : ℕ) (K : ℝ), 1 ≤ b → 1 ≤ B → 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧ ∀ {V M : Type} [Fintype V] [Nonempty V] [Fintype M] (H : Host V M) {d : ℝ},
        Bounded H b B → Regular H d K → C*(Fintype.card V : ℝ)^β ≤ d → C ≤ d → Fit F H) :
    Robust F β := by
  intro b B
  have hK : 1 ≤ 8*Reg.scale β := one_le_mul_of_one_le_of_one_le (by norm_num) (Reg.one_le_scale hβ)
  obtain ⟨C,hC,force⟩ := hreg (max b 1) (max B 1) _ (le_max_right ..) (le_max_right ..) hK
  refine ⟨4*C,by positivity,?_⟩
  intro V M _ _ H hb he
  obtain ⟨T,d,hT,hd,hdn,hr⟩ := regular_induce H hβ h₁.le hC he
  have : Nonempty T := nonempty_coe_sort.mpr hT
  have hb' : Bounded H (max b 1) (max B 1) :=
    ⟨fun x y he ↦ (hb.1 x y he).trans (le_max_left ..), fun x c ↦ (hb.2 x c).trans (le_max_left ..)⟩
  exact Fit.of_induce (force (H.induce T) (hb'.induce T) hr hdn hd)

/-- A side-aligned forcing result on almost-regular hosts implies `Robust`
on all hosts, without changing the exponent. -/
theorem robust_of_regular (F : Frame U E) {β : ℝ} (hβ : 0 < β) (h₁ : β < 1)
    (hreg : ∀ (b B : ℕ) (K : ℝ), 1 ≤ K →
      ∃ C : ℝ, 0 < C ∧ ∀ {V M : Type} [Fintype V] [Nonempty V] [Fintype M] (H : Host V M) {d : ℝ},
        Bounded H b B → Regular H d K → C*(Fintype.card V : ℝ)^β ≤ d → Fit F H) :
    Robust F β := by
  apply robust_of_regular_with_floor F hβ h₁
  intro b B K _ _ hK
  obtain ⟨C,hC,force⟩ := hreg b B K hK
  refine ⟨C,hC,?_⟩
  intro V M _ _ _ H d hb hr hdn _
  exact force H hb hr hdn

end
end E571Work.Dual
