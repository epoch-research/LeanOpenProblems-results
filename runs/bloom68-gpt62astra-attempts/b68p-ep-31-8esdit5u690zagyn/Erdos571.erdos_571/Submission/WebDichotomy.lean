import Submission.WebPrune
import Submission.WebLight

/-! The central two-hub upper estimate in an almost regular host. -/
namespace Erdos571.Work

open WebCount

/-- For sufficiently large minimum degree, there is a full `s` by `s` web or a
web with at least `d^(k+3) / (C*n)` terminal pairs, in division-free form. -/
theorem web_dichotomy (k s K : ℕ) (hK : 1 ≤ K) (hs : 0 < s) :
    ∃ D C : ℕ, 0 < C ∧ ∀ (U : Type) [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] (d : ℕ),
    D ≤ d → 0 < Fintype.card U → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
    ∃ w : Web G k, w.Full s ∨ d^(k+3) ≤ C * Fintype.card U * w.pairs.card := by
  obtain ⟨D,B,F,hB,hF,h⟩ := light_families k s K hK (k+1) le_rfl
  let A := (k+4)^(k+4)*(F+k*(F*F))
  refine ⟨max 1 D,B*A,by dsimp [A]; positivity,?_⟩
  intro U _ G _ d hd hn hdeg
  by_cases hfull : ∃ w : Web G k, w.Full s
  · obtain ⟨w,hw⟩ := hfull; exact ⟨w,Or.inl hw⟩
  obtain ⟨S,hr,hc,hcap⟩ := h U G d (by omega) hn hdeg hfull
  have hdpos : 0 < d := by omega
  have hS : S.Nonempty := Finset.card_pos.mp (by
    by_contra! he; have ha := Nat.eq_zero_of_le_zero he
    rw [ha,Nat.mul_zero] at hc; exact (Nat.mul_pos hn (pow_pos hdpos _)).not_ge hc)
  obtain ⟨w,hw⟩ := light_lift k F S hS hr hcap
  refine ⟨w,Or.inr (Nat.le_of_mul_le_mul_left (c := Fintype.card U) ?_ hn)⟩
  calc Fintype.card U*d^(k+3) ≤ B*S.card := hc
       _ ≤ B*(Fintype.card U*Fintype.card U*A*w.pairs.card) := Nat.mul_le_mul_left B hw
       _ = _ := by ring

end Erdos571.Work
