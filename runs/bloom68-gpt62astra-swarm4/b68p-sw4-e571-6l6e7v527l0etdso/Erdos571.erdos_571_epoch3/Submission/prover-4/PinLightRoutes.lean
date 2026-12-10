import Submission.PinLRSelect
import Submission.PinLRFibers

/-! Extract a large family of routed paths from the light outcome of the path dichotomy. -/

open Finset Erdos571.UpperPathCount

namespace Erdos571.TwoPin

open LightRoutesAux

/-- Light augmented paths yield many routes with common poles, ordered colors,
distinct inner endpoint pairs, and no reuse of vertices at any midpoint slot. -/
theorem light_routes (s C L : ℕ) : ∃ B : ℕ, 0 < B ∧
    ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (d : ℕ),
      0 < d → Light G (s+1) d C L →
      ∃ R : Routes G s, d^(s+3) ≤ B * Fintype.card V * R.P.card := by
  classical
  let colorLoss := (s+4)^(s+4)
  let thinLoss := s * L^2 + L + 1
  refine ⟨(C+1) * colorLoss * thinLoss, by dsimp [colorLoss, thinLoss]; positivity, ?_⟩
  intro V _ _ G d hd hlight
  obtain ⟨P, hP, hmass, hseg⟩ := hlight
  obtain ⟨c, A, hAP, hcolors, hc⟩ := choose_color P (fun p hp => ((mem_pathSet G).mp (hP hp)).1)
  have hcolorCard : P.card ≤ colorLoss * A.card := by
    simpa only [colorLoss, Fintype.card_fin] using hc
  let n := Fintype.card V
  let poles (p : Fin (s+4) → V) := (p 0, p (Fin.last (s+3)))
  obtain ⟨⟨x, y⟩, Q, hQA, hxy, hz⟩ := choose_fiber A poles
  have hpairCard : A.card ≤ (n*n) * Q.card := by simpa only [n, Fintype.card_prod] using hz
  have hQP := hQA.trans hAP
  have hpoles (p) (hp : p ∈ Q) : p 0 = x ∧ p (Fin.last (s+3)) = y :=
    Prod.mk.inj (hxy p hp)
  obtain ⟨U, hU, hthin, hind⟩ := thin (R := Conflict) Q (fun _ _ => Conflict.symm)
    (fun p _ => card_conflicts_le hQP hpoles hseg p)
  have hcount : n * d^(s+3) ≤ n * (((C+1) * colorLoss * thinLoss) * n * U.card) := calc
    _ ≤ C * P.card := hmass
    _ ≤ (C+1) * (colorLoss * ((n*n) * (U.card * thinLoss))) :=
      Nat.mul_le_mul (Nat.le_succ C) (hcolorCard.trans (Nat.mul_le_mul_left _
        (hpairCard.trans (Nat.mul_le_mul_left _ hthin))))
    _ = _ := by ac_rfl
  have hfinal := Nat.le_of_mul_le_mul_left hcount (show 0 < n from Fintype.card_pos)
  have hne : U.Nonempty := by
    apply card_pos.mp
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.mul_zero] at hfinal
    exact (Nat.pow_pos hd).not_ge hfinal
  let R : Routes G s := {
    P := U
    nonempty := hne
    poleL := x
    poleR := y
    color := c
    hcolor := fun p hp => hcolors p (hQA (hU hp))
    hstart := fun p hp => (hpoles p (hU hp)).1
    hfinish := fun p hp => (hpoles p (hU hp)).2
    hadj := fun _ hp => ((mem_pathSet G).mp (hP (hQP (hU hp)))).2
    hends := by
      intro p hp q hq hl hr
      by_contra hne'
      exact hind hp hq hne' (.inl ⟨hl, hr⟩)
    hmid := by
      intro p hp q hq i he
      by_contra hne'
      exact hind hp hq hne' (.inr ⟨i, he⟩) }
  exact ⟨R, hfinal⟩

end Erdos571.TwoPin
