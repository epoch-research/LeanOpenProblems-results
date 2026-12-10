import Submission.Upper.GlobalAlmostRegular
import Submission.Upper.Regularization

/-! The full conditional upper transfer, with proved regularization. The only
modular mathematical hypothesis beyond the old bound and the copy property
is the shared genuine-heavy-path negligibility property of the new target. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Finset Function SimpleGraph
open scoped Classical

/-- Relabel an arbitrary finite host onto `Fin (card V)`. This bridges the
induced regularized graph to the shared Fin-host quantitative interface. -/
theorem finite_almost_regular_bound {W V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph W} {r A : ℝ} {K : ℕ}
    (hbound : ∀ (n : ℕ) (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] (d : ℕ),
      (∀ v, d ≤ J.degree v ∧ J.degree v ≤ K*d) → F.Free J →
      (J.edgeFinset.card : ℝ) ≤ A*(n : ℝ)^r)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : ∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) (hfree : F.Free G) :
    (G.edgeFinset.card : ℝ) ≤ A*(Fintype.card V : ℝ)^r := by
  let e := Fintype.equivFin V
  let J := G.map e
  let iso : G ≃g J := SimpleGraph.Iso.map e G
  have hJfree : F.Free J := by
    intro hh
    exact hfree (hh.trans ⟨iso.symm.toCopy⟩)
  have hdJ : ∀ v, d ≤ J.degree v ∧ J.degree v ≤ K*d := by
    intro w
    obtain ⟨v, rfl⟩ := iso.surjective w
    rw [iso.degree_eq]
    exact hd v
  have hh := hbound (Fintype.card V) J d hdJ hJfree
  rwa [← iso.card_edgeFinset_eq] at hh

/-- Proven regularization upgrades estimates in every fixed almost-regular
class to a global extremal-number estimate without logarithmic loss. -/
theorem hasUpper_of_almost_regular {W : Type*} {F : SimpleGraph W}
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hbound : ∀ K : ℕ, 1 ≤ K → ∃ A : ℝ, 0 < A ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → F.Free G →
        (G.edgeFinset.card : ℝ) ≤ A*(n : ℝ)^(1+α)) :
    HasUpper F (1+α) := by
  obtain ⟨K, hK, hreg⟩ := almost_regularization α hα hα1
  obtain ⟨A, hA, hAupper⟩ := hbound K hK
  refine ⟨8*A, by positivity, ?_⟩
  intro n
  have hnonneg : 0 ≤ (8*A)*(n : ℝ)^(1+α) := by positivity
  suffices hhost : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], F.Free G →
      (G.edgeFinset.card : ℝ) ≤ (8*A)*(n : ℝ)^(1+α) by
    simpa only [Fintype.card_fin] using
      (extremalNumber_le_iff_of_nonneg (V := Fin n) F hnonneg).mpr (fun {G} _ => hhost G)
  intro G _ hfree
  by_cases hn : n = 0
  · subst n
    have he : G.edgeFinset.card ≤ 0 := by simpa using G.card_edgeFinset_le_card_choose_two
    have heR : (G.edgeFinset.card : ℝ) ≤ 0 := by exact_mod_cast he
    exact heR.trans hnonneg
  by_contra hnot
  have hdense : (8*A)*(n : ℝ)^(1+α) ≤ (G.edgeFinset.card : ℝ) := le_of_lt (lt_of_not_ge hnot)
  obtain ⟨S, d, hS, hd, hdegrees, hSden⟩ := hreg n G (8*A) (Nat.pos_of_ne_zero hn) (by positivity) hdense
  have hSfree := Regularization.free_induce G hfree S
  have hSbound := finite_almost_regular_bound hAupper (G.induce (S : Set (Fin n))) d hdegrees hSfree
  have hcard : Fintype.card (↑S : Set (Fin n)) = S.card := by simp
  rw [hcard] at hSbound
  have hScard : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hS
  have hpow : 0 < (S.card : ℝ)^(1+α) := Real.rpow_pos_of_pos hScard _
  nlinarith [mul_pos hA hpow]

/-- **Full conditional upper transfer.** The old core has a proper Boolean
bipartition and is connected. Its old extremal bound, the actual copy property,
and genuine path negligibility of the new target imply the exact new bound.
All clean counting, colouring, packing, orientation, power algebra, and
regularization used here are proved in the imported owned modules. -/
theorem conditional_upper_transfer {W T : Type*} {H : SimpleGraph W} {F : SimpleGraph T}
    {side : W → Bool} {ell : ℕ} (hell : 1 ≤ ell)
    (hH : H.Connected) (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y)
    (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hupper : HasUpper H (1+β))
    (hcopy : ApexSubdivision.CopyProperty F H side (ell-1))
    (hneg : PathNegligible F ell) :
    HasUpper F (1+1/((ell : ℝ)+1-β)) := by
  let α : ℝ := 1/((ell : ℝ)+1-β)
  have he : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have hden : 0 < (ell : ℝ)+1-β := by linarith
  have hα : 0 < α := one_div_pos.mpr hden
  have hα1 : α ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  apply hasUpper_of_almost_regular α hα hα1
  intro K hK
  exact conditional_almost_regular_upper hell hH hside β hβ hβ1 hupper hcopy hneg K hK

/-- There are no lengths `2 <= j <= 1`; the one-step transfer requires no
heavy-path theorem at all. -/
theorem pathNegligible_one {T : Type*} (F : SimpleGraph T) : PathNegligible F 1 := by
  intro K T hK hT
  refine ⟨fun _ => 1, 0, by decide, ?_⟩
  intro n G _ d hd hdeg hfree j hj hj1
  omega

/-- The `ell=1` transfer with no path-negligibility assumption. -/
theorem conditional_upper_transfer_one {W T : Type*} {H : SimpleGraph W} {F : SimpleGraph T}
    {side : W → Bool} (hH : H.Connected)
    (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y)
    (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hupper : HasUpper H (1+β)) (hcopy : ApexSubdivision.CopyProperty F H side 0) :
    HasUpper F (1+1/(2-β)) := by
  simpa only [Nat.cast_one, show (1 : ℝ)+1=2 from (by norm_num)] using conditional_upper_transfer (ell := 1) (by decide) hH hside β hβ hβ1
    hupper (by simpa using hcopy) (pathNegligible_one F)

/-- A contained target automatically has the required copy property. -/
theorem conditional_upper_transfer_of_contained {W T : Type*}
    {H : SimpleGraph W} {F : SimpleGraph T} {side : W → Bool} {ell : ℕ}
    (hell : 1 ≤ ell) (hH : H.Connected)
    (hside : ∀ ⦃x y⦄, H.Adj x y → side x ≠ side y)
    (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1) (hupper : HasUpper H (1+β))
    (hcontained : F ⊑ ApexSubdivision.graph H side (ell-1))
    (hneg : PathNegligible F ell) : HasUpper F (1+1/((ell : ℝ)+1-β)) :=
  conditional_upper_transfer hell hH hside β hβ hβ1 hupper
    (ApexSubdivision.copyProperty_of_contained F H side (ell-1) hcontained) hneg

end Erdos571.Upper
