import Submission.PowerCharts
import Submission.PowerAvoid
import Submission.PowerScales
import Mathlib.Data.Nat.Prime.Infinite

/-! # Extremal lower bound for a clean power

There are `a` nonroot vertices and `a+d` edges. Over the field with `q` elements,
the function graph of a good rule has `2 * q ^ (a+d)` vertices and `q ^ (a+2*d)`
edges. It avoids every sufficiently large clean power, by grid exclusion. -/

namespace Erdos571.Power
open SimpleGraph Filter

/-- Lower bound for powers of a loopless labelled template with independent roots.
The modulus and strand threshold are chosen before the host sizes. -/
theorem corePower_lower {r a d : ℕ} (ha : 0 < a) (l h : Fin (a+d) → Fin r ⊕ Fin a)
    (hne : ∀ e, l e ≠ h e) (hinj : Function.Injective (fun e => s(l e,h e)))
    (hind : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, h e = .inr u)) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, (∀ v, ∃ w, (corePower l h t).Adj v w) →
      Asymptotics.IsBigO atTop
        (fun n : ℕ => (n : ℝ) ^ (((a+2*d : ℕ) : ℝ)/((a+d : ℕ) : ℝ)))
        (fun n : ℕ => (extremalNumber n (corePower l h t) : ℝ)) := by
  classical
  let k := r*(a+d)+2
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes ((k*(a+d))^2*(a+2*d)+1)
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨D,hD⟩ := noGrid_exists r a d k p (by dsimp [k]; omega) (by omega)
  refine ⟨2*D^(a+d)+1, fun t ht hiso => ?_⟩
  apply isBigO_extremalNumber_of_power_scales (D := D) _ hiso ha hpr.two_le
  intro s hs hlarge
  let L := GaloisField p s
  let : Fintype L := Fintype.ofFinite L
  have hL : Fintype.card L = p ^ s := Fintype.card_eq_nat_card.trans (GaloisField.card _ _ hs)
  obtain ⟨f,hf⟩ := hD L (hL ▸ hlarge)
  have free := noGrid_free l h hne hinj hind ⟨0,ha⟩ f hf (by omega : 2*D^(a+d)<t)
  have bound := card_edgeFinset_le_extremalNumber free
  rw [CleanPowerCertificates.functionGraph_card] at bound
  have cardV : Fintype.card (Vec a d L) = (p^s)^(a+d) := by simp [Vec, Pos, hL]
  have cardW : Fintype.card (Tail d L) = (p^s)^d := by simp [Tail, hL]
  have cardB : Fintype.card (Head a L) = (p^s)^a := by simp [Head, hL]
  rw [Fintype.card_sum, Fintype.card_prod, cardV, cardW, cardB] at bound
  convert bound using 1
  · rw [show a+2*d = (a+d)+d by omega, pow_add]
  · rw [← pow_add, Nat.add_comm d a, two_mul]

end Erdos571.Power
