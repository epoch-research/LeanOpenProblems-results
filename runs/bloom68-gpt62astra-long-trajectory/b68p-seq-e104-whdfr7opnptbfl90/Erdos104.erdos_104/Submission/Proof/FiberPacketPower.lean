import Submission.Proof.PacketCurve

/-! # A numerical seven-packet and the quadratic gap
The sole power input is the checked finite-pool theorem with the proved
seven-corner classification. Neither its constant nor the size cutoff is a
hypothesis of the fixed-role count. -/
namespace Audit104.FiberPacket
noncomputable section
open Finset PacketStrata PacketStrata.Physical
open scoped Classical

/-- A simple physical packet. The list size bounds are separate (not on the
Cartesian product). The sites in the entire packet are distinct. -/
structure SevenPacket (E : Type) (n : ℕ) where
  rows : Finset E
  left : E → Fin 7 → ℂ
  right : E → Fin 7 → ℂ
  decor : E → ℂ
  hub : E → Fin 7 → ℂ
  left_le : (rows.image left).card ≤ n
  right_le : (rows.image right).card ≤ n
  decor_le : (rows.image decor).card ≤ n
  proper : ∀ e ∈ rows, Physical.Proper (pack (left e) (right e) (decor e) (hub e))
  simple : Set.InjOn (fun e ↦ (left e,right e)) rows
  global : Function.Injective (fun u : rows × Fin 7 ↦ hub u.1.val u.2)

private theorem checkedPower : ∃ C : ℕ, ∀ {E : Type} {n : ℕ} (P : SevenPacket E n),
    (P.rows.card : ℝ) ≤ C * mass 30 n := by
  obtain ⟨C,hC⟩ := numerical_power (0 : Fin 7) (unrestricted_of_corner PacketCurve.seven_corner)
  refine ⟨C,?_⟩; intro E n P
  apply hC P.rows P.left P.right P.decor P.hub n P.left_le P.right_le P.decor_le P.proper
  intro j i hi t ht eq
  exact congrArg (fun u : P.rows × Fin 7 ↦ u.1.val) (P.global (a₁ := (⟨i,hi⟩,j)) (a₂ := (⟨t,ht⟩,j)) eq)

/-- Absolute packet constant, chosen *before* all pools. -/
def powerConstant : ℕ := checkedPower.choose

theorem SevenPacket.bound {E : Type} {n : ℕ} (P : SevenPacket E n) :
    (P.rows.card : ℝ) ≤ powerConstant * mass 30 n := checkedPower.choose_spec P

/-- The positive saving in the checked exponent. -/
def saving : ℝ := 1 / (6*2^30)
theorem saving_pos : 0 < saving := by unfold saving; positivity

/-- Explicit relative to the one absolute finite-pool constant. The first
term pays for crossing sites; the second for the subquadratic packet bound. -/
def cutoff (d : ℝ) : ℕ := max (⌊2/d⌋₊+1) (⌊(4*(powerConstant : ℝ)/d^2)^(1/saving)⌋₊+1)

theorem quadratic_gap {d : ℝ} (hd : 0 < d) {n : ℕ} (hn : cutoff d ≤ n) :
    0 < d*n-1 ∧ (powerConstant : ℝ)*mass 30 n < (d*n-1)^2 := by
  have below {x : ℝ} (h : ⌊x⌋₊+1 ≤ n) : x < n := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast h)
  have hn₁ := below ((le_max_left ..).trans hn)
  have hn₂ := below ((le_max_right ..).trans hn)
  have hdn : 2 < (n:ℝ)*d := (div_lt_iff₀ hd).mp hn₁
  have pn : 0 < (n:ℝ) := (div_pos (by norm_num : (0:ℝ)<2) hd).trans hn₁
  let x := 4*(powerConstant : ℝ)/d^2
  have xp : 0 ≤ x := by dsimp [x]; positivity
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg xp (1/saving)) hn₂ saving_pos
  rw [← Real.rpow_mul xp,one_div_mul_cancel saving_pos.ne',Real.rpow_one] at hpow
  have pos := Real.rpow_pos_of_pos pn saving
  have hm : (powerConstant : ℝ) / (n:ℝ)^saving < d^2/4 := by
    apply (div_lt_iff₀ pos).mpr
    have h := (div_lt_iff₀ (sq_pos_of_pos hd)).mp hpow
    linarith only [h]
  have mass_eq : mass 30 n = (n:ℝ)^2 / (n:ℝ)^saving := by
    rw [mass,show rate 30 = 2-saving from rfl,Real.rpow_sub pn,Real.rpow_two]
  refine ⟨by linarith,?_⟩
  calc (powerConstant : ℝ)*mass 30 n = ((powerConstant : ℝ)/(n:ℝ)^saving)*(n:ℝ)^2 := by rw [mass_eq]; ring
       _ < (d^2/4)*(n:ℝ)^2 := mul_lt_mul_of_pos_right hm (sq_pos_of_pos pn)
       _ = (d*n/2)^2 := by ring
       _ ≤ (d*n-1)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _

end
end Audit104.FiberPacket
