import Submission.IncidencePattern
import Submission.CoefficientAvoid

/-! # A deterministic rooted-power extremal lower bound -/

namespace Erdos571.PolyHost
open Fintype Function SimpleGraph Pattern Asymptotics Filter

theorem exists_power_lower {r a b : ℕ} (P : Pattern r a b) (ha : 0<a) (hab : a≤b)
    (hiso : ∀ v, ∃ e, P.src e = v ∨ P.dst e = v) :
    ∃ t : ℕ, (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a:ℝ)/b)) =O[atTop]
      (fun n ↦ (extremalNumber n (P.power (Fin t)) : ℝ)) := by
  classical
  let k := b*r + 1
  let E := k*b
  let D := b + (b-a)
  have hJ : card (Params r a b k) < a*E+k := by
    simp only [Params,Site,card_prod,card_sum,card_fin,E,add_mul]; dsimp [k]; ring_nf; omega
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (E*E*D+1)
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨N,T,hT⟩ := Lower.exists_coefficients_avoid (b := b) hJ (K := ZMod p) (D := D) (by rw [ZMod.card]; omega : E*E*D < card (ZMod p))
  use 2*(T+1)
  apply power_lower_of_no_layout P ha hab hiso (k := k) (p := p) (N := N) (by omega)
  intro F _ _ _ hF
  obtain ⟨c,hc⟩ := hT F hF
  use c
  intro v hv
  let inc : Fin T ↪ Fin (T+1) := Fin.castLEEmb (Nat.le_succ T)
  obtain ⟨emb,ji,hj⟩ := hc (inc.trans ⟨v,hv⟩)
  exact ⟨emb.trans inc,ji,hj⟩

end Erdos571.PolyHost
