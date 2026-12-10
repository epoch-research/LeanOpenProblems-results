import Submission.Upper.FourFrame
import Submission.Upper.FourMass

/-! Quantitative contradiction at a pivot. The amplification is selected
after the filter constants and mark-density denominator. Only the final raw
cutoff and degree threshold are still allowed to depend on it. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Hub Bounce Pool

private def loss (L Q : ℕ) := 2*((L*L)*(4*Q))
private def denom (k g : ℕ) := ((2*k)^g)^2

/-- A sufficient retained multiplicity, minus the exception and one hit
which will be paid separately. -/
def gain (C L B Q g : ℕ) := (denom (2*C) g * (loss L Q + B*(2*budget g)) + 1)*C

/-- Under freeness the surviving family itself costs at most `1/C` on the
`nD³` scale. -/
theorem retained_bound {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {h t D C L B s : ℕ} (a : Hubs h → ℕ) {cut : ℕ → ℕ} (bd : Counts cut 2 L)
    (deg : ∀ v, G.degree v ≤ D) (free : (Alg.cleanPower (template a 4) t).Free G)
    (U E : V → Finset V) (exc : ∀ b, (E b).card ≤ B) (cross : ∀ b z, z ∉ E b → (nbr (U b) G.Adj z).card ≤ B)
    (P : Finset (Path G)) (filt : ∀ p ∈ P, leaf p ∈ U (ray p)) (raw : ∀ p ∈ P, RichEnds G 3 s (leaf p) (pivot p))
    (light : ∀ p ∈ P, LightTo cut 2 p) (room : 4*(liftSize a 4 t+1)+1 < s)
    (pre : ∀ p ∈ P, D ≤ (2*C)*(binAt P initial (initial p)).card ∧ 2*width a t ≤ (binAt P initial (initial p)).card)
    (pack : ∀ p ∈ P, Packed (fun q ↦ q ∈ P ∧ ends q = ends p) (B+1+gain C L B (liftSize a 4 t+1) (width a t))) :
    C*P.card ≤ Fintype.card V*D^3 := by
  classical
  let g := width a t
  let Q := liftSize a 4 t+1
  let K := gain C L B Q g
  let m := budget g
  let p₀ := denom (2*C) g
  let fee := loss L Q + B*(2*m)
  by_contra! large
  obtain ⟨x,_,many⟩ := large_fiber P univ pivot (fun _ _ ↦ mem_univ _) (by simpa only [card_univ] using large)
  obtain ⟨A,hA,F,mass,read⟩ := marked_doubles (K := K) deg P x U E exc filt raw light pre pack
  obtain ⟨Z,cnt⟩ := ray_mass bd deg room x U E A hA cross F read
  have no : squareMass Z.centers Z.rays ≤ m*D^3 := le_of_not_gt fun he ↦ free (realize_mass a Z deg he (Nat.lt_succ_self _))
  have cap : F.card ≤ fee*D^3 := cnt.trans (by
    calc _ ≤ loss L Q*D^3 + B*(2*(m*D^3)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ no)) _
         _ = _ := by dsimp [fee]; ring)
  have hh : D^3 < C*(binAt P pivot x).card := many
  apply (Nat.mul_lt_mul_of_pos_left hh (Nat.succ_pos (p₀*fee))).not_ge
  calc (p₀*fee+1)*(C*(binAt P pivot x).card) = K*(binAt P pivot x).card := (Nat.mul_assoc ..).symm
       _ ≤ p₀*F.card := mass
       _ ≤ p₀*(fee*D^3) := Nat.mul_le_mul_left _ cap
       _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)

end Erdos571.Local.Four
