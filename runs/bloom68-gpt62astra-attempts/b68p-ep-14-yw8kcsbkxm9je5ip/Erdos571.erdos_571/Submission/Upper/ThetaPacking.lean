import Submission.Upper.ThetaWalk
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Packing paths at a low-collision endpoint pair

An integral form of independent uniform sampling with replacement. For two
specified distinct slots the other slots are free. A union bound gives a
whole tuple in which no two distinct slots conflict.
-/

namespace Erdos571.Theta
open Finset

open Classical in
theorem exists_nonconflicting {A : Type*} [Fintype A] (bad : A → A → Prop) (s : ℕ)
    (h : (s+2)^2 * ((univ : Finset (A × A)).filter (fun p ↦ bad p.1 p.2)).card < (Fintype.card A)^2) :
    ∃ f : Fin (s+2) → A, ∀ i j, i ≠ j → ¬bad (f i) (f j) := by
  classical
  let I := Fin (s+2)
  let B := (univ : Finset (A × A)).filter fun p ↦ bad p.1 p.2
  let F (p : I × I) := (univ : Finset (I → A)).filter fun f ↦ p.1 ≠ p.2 ∧ bad (f p.1) (f p.2)
  have hpos : 0 < Fintype.card A := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at h
  have per (p : I × I) : (F p).card ≤ B.card * Fintype.card A ^ s := by
    by_cases he : p.1 = p.2
    · simp [F,he]
    let D : Finset I := ({p.1,p.2} : Finset I)ᶜ
    have hc : D.card = s := by dsimp only [D]; rw [card_compl,card_pair he]; simp [I]
    let g (f : F p) : ↥B × (↥D → A) :=
      (⟨(f.val p.1,f.val p.2),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp f.property).2.2⟩⟩,
        fun z ↦ f.val z)
    have inj : Function.Injective g := by
      intro f₁ f₂ e; apply Subtype.ext; funext i
      by_cases ha : i = p.1
      · subst i; exact congrArg (fun u ↦ u.1.val.1) e
      by_cases hb : i = p.2
      · subst i; exact congrArg (fun u ↦ u.1.val.2) e
      · exact congrArg (fun u ↦ u.2 ⟨i,by simp [D,ha,hb]⟩) e
    simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,hc] using Fintype.card_le_of_injective g inj
  by_contra! hf
  have cov : (univ : Finset (I → A)).card ≤ ∑ p, (F p).card := by
    apply card_le_sum_cover
    intro f _
    obtain ⟨i,j,hij,hbad⟩ := hf f
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij,hbad⟩⟩
  have hb := cov.trans (sum_le_sum fun p _ ↦ per p)
  have hb' : Fintype.card A ^ 2 * Fintype.card A ^ s ≤ ((s+2)^2 * B.card) * Fintype.card A ^ s := by
    simpa only [I,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,sum_const,nsmul_eq_mul,Nat.cast_id,
      pow_add, pow_two,mul_assoc,mul_left_comm,mul_comm] using hb
  exact h.not_ge (Nat.le_of_mul_le_mul_right hb' (pow_pos hpos _))

end Erdos571.Theta
