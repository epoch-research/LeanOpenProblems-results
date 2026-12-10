import Submission.Transform
import Submission.Seed

/-!
## Generating all rational exponents

The density data of a template are the counts `u` of its nonroots and `e` of
its edges. For the degree exponent `b = 1-u/e`, replacing each edge by a path
with `k` intermediate vertices and adjoining the poles realizes `1/(k+2-b)`.
The negative continued fraction algorithm, starting with zero, generates all
rationals in `[0,1)` by these operations.
-/

namespace E571

def Witness (b : ℝ) : Prop := ∃ T : Shape,
  0 < Fintype.card T.U ∧ Fintype.card T.U ≤ Fintype.card T.E ∧
    1 - (Fintype.card T.U : ℝ) / Fintype.card T.E = b ∧ T.Good b

private theorem witness_zero : Witness 0 := by
  exact ⟨Shape.seed, by simp, by simp, by simp, Shape.seed_good⟩

private theorem witness_step {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (w : Witness b) (k : ℕ) :
    Witness (1/((k:ℝ)+2-b)) := by
  obtain ⟨T,hu,hue,hbT,good⟩ := w
  have he : 0 < Fintype.card T.E := hu.trans_le hue
  refine ⟨T.step k, ?_, ?_, ?_, T.step_good k b hb hb' good⟩
  · rw [T.step_card_U]; omega
  · rw [T.step_card_U,T.step_card_E,Nat.add_mul,Nat.one_mul]; omega
  · rw [T.step_card_U,T.step_card_E, ← hbT]
    push_cast
    have he' : 0 < (Fintype.card T.E : ℝ) := by exact_mod_cast he
    have hu' : 0 < (Fintype.card T.U : ℝ) := by exact_mod_cast hu
    have hp : 0 < (Fintype.card T.U : ℝ) + ((k:ℝ)+1)*(Fintype.card T.E:ℝ) := by positivity
    have hden : (k:ℝ)+2-(1-(Fintype.card T.U:ℝ)/Fintype.card T.E) =
        ((Fintype.card T.U:ℝ) + ((k:ℝ)+1)*Fintype.card T.E) / Fintype.card T.E := by
      field_simp; ring
    rw [hden, one_div_div, one_sub_div hp.ne']
    congr 1
    ring

/-- Numerator descent. The predecessor of `p/q` is `(ceil(q/p)*p-q)/p`. -/
theorem witness_fraction (p q : ℕ) (hpq : p < q) : Witness ((p:ℝ)/q) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases hz : p = 0
    · simpa [hz] using witness_zero
    have hp : 0 < p := Nat.pos_of_ne_zero hz
    have hq : 0 < q := hp.trans hpq
    let d := (q-1)/p
    let s := (q-1)%p
    let k := d-1
    let p₀ := p - (s+1)
    have hd : 0 < d := Nat.div_pos (by omega) hp
    have hs : s < p := Nat.mod_lt _ hp
    have hdv : p*d+s=q-1 := Nat.div_add_mod _ _
    have hk : k+2=d+1 := by dsimp [k]; omega
    have hp₀ : p₀ < p := by dsimp [p₀]; omega
    have he : p*(k+2)=q+p₀ := by rw [hk,Nat.mul_add,Nat.mul_one]; dsimp [p₀]; omega
    have he' : (p:ℝ) * ((k:ℝ)+2) = (q:ℝ)+(p₀:ℝ) := by exact_mod_cast he
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    have hb : 0 ≤ (p₀:ℝ)/p := by positivity
    have hlt : (p₀:ℝ)/p < 1 := (div_lt_one hp').mpr (by exact_mod_cast hp₀)
    have hn : 0 < (k:ℝ)+2-(p₀:ℝ)/p := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hval : 1/((k:ℝ)+2-(p₀:ℝ)/p) = (p:ℝ)/q := by
      apply (div_eq_div_iff hn.ne' hq'.ne').mpr
      rw [mul_sub, mul_div_cancel₀ _ hp'.ne']
      linarith
    rw [← hval]
    exact witness_step hb hlt (ih p₀ hp₀ p hp₀) k

/-- Each target `α` has a template whose powers have the correct upper bound,
and whose algebraic lower-bound exponent is also `α`. -/
theorem witness_rat (α : ℚ) (ha : 1 ≤ α) (ha' : α < 2) : Witness ((α:ℝ)-1) := by
  let x := α-1
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx' : x < 1 := by dsimp [x]; linarith
  let p := x.num.toNat
  let q := x.den
  have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hcast : (p:ℚ) = (x.num:ℚ) := by dsimp [p]; rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum]
  have hv : (p:ℚ)/q = x := by rw [hcast]; exact x.num_div_den
  have hq : (0:ℚ) < q := by exact_mod_cast x.den_pos
  have hlt : p < q := by rw [←hv, div_lt_one hq] at hx'; exact_mod_cast hx'
  have heq : (p:ℝ)/q = (α:ℝ)-1 := by
    simpa [x] using congrArg (fun z : ℚ => (z:ℝ)) hv
  rw [← heq]; exact witness_fraction p q hlt

end E571
