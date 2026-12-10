import Submission.BaseStar
import Submission.Transfer
import Submission.Extension

/-!
# Exponents of the iterated capped subdivisions

The new ratio `1 - a/b` is `1/(k+1-u)`, where `u` was the old ratio.
Inverting this operation gives a terminating Euclidean algorithm on rational
numbers between zero and one (the negative continued fraction algorithm).
-/
namespace Ex571

/-- `u` is the increment over the linear exponent, with compatible upper and lower parameters. -/
def Realized (u : ℝ) : Prop := ∃ T : Tpl, 0 < T.a ∧ T.a ≤ T.b ∧
  u = 1 - (T.a : ℝ) / T.b ∧ ∀ t : ℕ, 0 < t → Forces T t u

theorem zero_realized : Realized 0 := by
  obtain ⟨T, ha, hb, h⟩ := base_template
  exact ⟨T, by omega, by omega, by rw [ha, hb]; norm_num, h⟩

theorem realized_step {u : ℝ} (h : Realized u) (k : ℕ) (hk : 1 ≤ k) :
    Realized (1 / ((k : ℝ) + 1 - u)) := by
  obtain ⟨T, ha, hab, he, hT⟩ := h
  have hb := ha.trans_le hab
  have ha' : (0 : ℝ) < T.a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < T.b := by exact_mod_cast hb
  have hab' : (T.a : ℝ) ≤ T.b := by exact_mod_cast hab
  have hu : 0 ≤ u := by rw [he]; exact sub_nonneg.mpr ((div_le_one hb').mpr hab')
  have hu' : u < 1 := by rw [he]; linarith [div_pos ha' hb']
  obtain ⟨T', h'a, h'b, hf⟩ := extend_template T k hk u _ (capped_transfer k hk u hu hu') hT hb
  have hv : T'.a + T.b = T'.b := by
    rw [h'a, h'b, Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk, Nat.add_comm]
  refine ⟨T', by omega, by omega, ?_, hf⟩
  have hs : (T'.a : ℝ) + T.b = T'.b := by exact_mod_cast hv
  have hs' : (T'.b : ℝ) = k * (T.b : ℝ) + T.a := by exact_mod_cast h'b
  have hd : (T'.b : ℝ) ≠ 0 := by linarith [show (0 : ℝ) ≤ T'.a by positivity]
  have hx : (k : ℝ) + 1 - u = T'.b / (T.b : ℝ) := by
    rw [he, hs']; field_simp; ring
  rw [hx, div_div_eq_mul_div, one_mul]
  field_simp
  linarith

/-- For `p/q`, the immediately preceding increment is `r/p`, where
`k = floor((q-1)/p)` and `r = (k+1)*p - q`. In particular `r < p`. -/
theorem realized_fraction (q p : ℕ) (h : p < q) : Realized ((p : ℝ) / q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases h0 : p = 0
    · simpa [h0] using zero_realized
    have hp : 0 < p := Nat.pos_of_ne_zero h0
    let k := (q-1) / p
    let l := (q-1) % p
    let r := p-(l+1)
    have hmod : l < p := Nat.mod_lt _ hp
    have hk : 1 ≤ k := (Nat.le_div_iff_mul_le hp).mpr (by simp; omega)
    have hq : k*p+l+1 = q := by
      have hdiv := Nat.div_add_mod (q-1) p
      change p*k+l = q-1 at hdiv
      rw [mul_comm] at hdiv; omega
    have hrp : r < p := by dsimp [r]; omega
    have hqr : q + r = (k+1)*p := by dsimp [r]; rw [Nat.add_mul, one_mul]; omega
    have hqr' : (q : ℝ) + r = ((k : ℝ)+1)*p := by exact_mod_cast hqr
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast h0
    have he : (k : ℝ)+1-(r:ℝ)/p = q/(p:ℝ) := by field_simp; linarith
    simpa only [he, div_div_eq_mul_div, one_mul] using realized_step (ih p h r hrp) k hk

/-- Convert the rational increment to its nonnegative numerator and positive denominator. -/
theorem rational_realized (u : ℚ) (hu : 0 ≤ u) (hu' : u < 1) : Realized (u : ℝ) := by
  have hn : (u.num.toNat : ℤ) = u.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hu)
  have h : (u : ℝ) = (u.num.toNat : ℝ) / u.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hn.symm
  have hd : 0 < (u.den : ℝ) := by exact_mod_cast u.den_pos
  have hlt : (u.num.toNat : ℝ) / u.den < 1 := by rw [← h]; exact_mod_cast hu'
  have hlt' : u.num.toNat < u.den := by exact_mod_cast (div_lt_one hd).mp hlt
  rw [h]
  exact realized_fraction _ _ hlt'

end Ex571
