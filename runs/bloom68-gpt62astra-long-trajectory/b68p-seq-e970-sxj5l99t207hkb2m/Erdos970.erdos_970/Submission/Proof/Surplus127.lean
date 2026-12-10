import Submission.Proof.Surplus127Raw
import Submission.Proof.Surplus127Grouping

/-! # Extraction (4)-(5), finite smoothed algebra on the Supply126 family

`Family.raw_to_retained` is the raw two-sided bridge, `Family.eight_box`
the explicit scheduled-radius lower bound for the signed original sum.
No group has yet been chosen; the CRT lift and all masks are shared.
-/
namespace Erdos970.Research.Surplus127
open Finset Supply126 ClassSmooth126 Real
noncomputable section
namespace Family
variable (F : Family)

/-- The exact parent with all group constants factored off. The moving
weight is finite, signed-frequency numerical times the **true** CRT character. -/
theorem parent_factor {a : Name} (ha : a ∈ F.names) (N b k p R d e : ℕ) (h : ℤ) :
    F.parent N b k p R d a e h = F.fixedCoeff d e (F.rest a) a.2.1 *
      (pole a.1 * ((slots F.S F.r a.2.2).map pole).prod) *
      (mode N b k R (p*m d e a*a.1*F.slotProd a) h).re := by
  exact congrArg (· * (mode N b k R (p*m d e a*a.1*F.slotProd a) h).re) (F.coeff_factor ha d e)

/-- With a `Fin r` presentation of the true designated slots, the public
pole factor is literally `ClassSmooth126.tariff` after normalization. -/
theorem parent_tariff {a : Name} (ha : a ∈ F.names) (u : Fin F.r → ℕ) (slots_eq : List.ofFn u = slots F.S F.r a.2.2)
    (N b k p R d e : ℕ) (h : ℤ) :
    F.parent N b k p R d a e h = (F.fixedCoeff d e (F.rest a) a.2.1 * 2^(F.r+1)) * tariff a.1 u *
      (mode N b k R (p*m d e a*a.1*F.slotProd a) h).re := by
  rw [F.parent_factor ha,← slots_eq,List.map_ofFn,Fin.prod_ofFn,tariff]; simp only [Function.comp_apply]; field_simp

/-- The conventional integer cutoff and eight-box window. Everything on the
right is evaluated on the original indices and with the *same* lift R.
`V=(log N)^α`, `W=(log N)^A` give a vanishing relative error by `fraction_limit`.
-/
theorem eight_box {p N : ℕ} {V ℓ K : ℝ} (t : F.Tests N p ⌊F.W^4⌋₊ (log N) V)
    (z : F.Z=⌊F.X/(log N)^10⌋₊) (hp : p.Prime) (above : F.cap < p) (E : Finset ℤ)
    (R : ℕ) (ρ : (s : ℕ) → ZMod s) (row : (R:ZMod p)=ρ p) (digits : ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (R:ZMod l)=ρ l)
    (hE : ∀ x ∈ E, 0≤x ∧ x<N) (hr : ∀ x ∈ E, (x:ZMod p)=ρ p)
    (avoid : ∀ x ∈ E, ∀ j ∈ F.J, ∀ l ∈ j.primeFactors, (x:ZMod l)≠ρ l) (hK : 0≤K) (hℓ : 0≤ℓ) :
    let L := log N; let τ := (N:ℝ)/p; let G := phiMass F.J
    1<τ → log τ/2+(K+2)*ℓ ≤ G → G ≤ log τ → 2*τ/log τ-K*ℓ*τ/(log τ)^2 ≤ E.card → 8/L^3 ≤ ℓ/log τ →
    τ*ℓ - F.X^2*fraction 8 L F.W V ≤ F.retainedSum N (radius N L) 8 ⌊F.W^4⌋₊ p R := by
  dsimp only; intro ht lo hi count budget
  apply F.retained_lower t (by decide : 1 ≤ 8) hp above R ρ row digits z
  exact raw_surplus 8 E F.J ρ (fun _ => F.sf) hE hr avoid hK hℓ t.hN t.hL ht lo hi count (by exact_mod_cast budget)

end Family
end
end Erdos970.Research.Surplus127
