import Submission.ExpandUpper
import Submission.Seed

/-! # Generating all rational degree excesses

A rooted pattern with `a` private vertices and `b` edges is used at excess
`1-a/b`. Path replacement with `l` new vertices per edge changes these counts
to `(a+l*b, a+(l+1)*b)`. The inverse step on an excess `p/q > 0` has
denominator `p`, so the construction terminates.
-/

namespace E571
open Fintype

/-- Record exactly the data needed to match a clean power's lower bound. -/
def Certified (e : ℝ) : Prop :=
  ∃ F : Rooted, 0 < card F.Inn ∧ 0 < card F.E ∧ card F.Inn ≤ card F.E ∧
    e = 1 - (card F.Inn : ℝ) / (card F.E : ℝ) ∧ ∀ t : ℕ, 0 < t → Upper (F.power t) e

theorem certified_zero : Certified 0 :=
  ⟨seed, by simp, by simp, by simp, by simp, upper_seed⟩

/-- Realization is closed under the negative continued fraction step. -/
theorem certified_step {e : ℝ} (h : Certified e) (l : ℕ) :
    Certified (1/((l : ℝ)+2-e)) := by
  obtain ⟨F,hi,he,hab,rfl,hU⟩ := h
  let a : ℝ := card F.Inn
  let b : ℝ := card F.E
  have ha : 0 < a := Nat.cast_pos.mpr hi
  have hb : 0 < b := Nat.cast_pos.mpr he
  have hab' : a ≤ b := Nat.cast_le.mpr hab
  have h0 := sub_nonneg.mpr ((div_le_one₀ hb).2 hab')
  have h1 : 1 - a / b < 1 := by linarith [div_pos ha hb]
  have hd : 0 < a + ((l:ℝ)+1)*b := by positivity
  refine ⟨F.expand l, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Rooted.card_expand_inn]; omega
  · rw [Rooted.card_expand_edge]; omega
  · simp only [Rooted.card_expand_inn, Rooted.card_expand_edge, Nat.add_mul, one_mul]; omega
  · simp only [Rooted.card_expand_inn, Rooted.card_expand_edge, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    change 1 / ((l : ℝ) + 2 - (1-a/b)) = 1 - (a+(l:ℝ)*b)/(a+((l:ℝ)+1)*b)
    rw [show (l:ℝ)+2-(1-a/b) = (a+((l:ℝ)+1)*b)/b by field_simp [hb.ne']; ring, one_div_div]
    field_simp [hd.ne']; ring
  · intro t ht
    exact upper_expand F l t ht (card_pos_iff.mp he) _ h0 h1 (hU t ht)

/-- All proper fractions have a finite rooted construction. -/
theorem certified_fraction (p q : ℕ) (hpq : p < q) : Certified ((p : ℝ) / q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hp : p = 0
    · simpa [hp] using certified_zero
    have hp' : 0 < p := Nat.pos_of_ne_zero hp
    let m := (q-1)/p
    let s := (q-1)%p
    have hm : 0 < m := Nat.div_pos (by omega) hp'
    have hs : s < p := Nat.mod_lt _ hp'
    let l := m - 1
    let r := p-(s+1)
    have hl : l+1=m := by dsimp [l]; omega
    have hr : r<p := by dsimp [r]; omega
    have hm' : s + m*p = q-1 := by
      simpa only [m,s,Nat.mul_comm p] using Nat.mod_add_div (q-1) p
    have hrel : (l+2)*p = q+r := by
      rw [show (l+2)*p = m*p+p from by rw [←hl]; ring]
      dsimp [r]; omega
    have hrel' : ((l:ℝ)+2)*(p:ℝ) = (q:ℝ)+r := by exact_mod_cast hrel
    have hpr : (p:ℝ) ≠ 0 := by exact_mod_cast hp
    have heq : (l:ℝ)+2-(r:ℝ)/p = (q:ℝ)/p := by
      field_simp [hpr]; linarith
    simpa only [heq, one_div_div] using certified_step (ih p hpq r hr) l

/-- Pass from a rational to a numerator and positive denominator without
changing the real exponent. -/
theorem certified_rational (x : ℚ) (h0 : 0≤x) (h1 : x<1) : Certified (x : ℝ) := by
  let p := x.num.toNat
  let q := x.den
  have hnum : (p : ℤ) = x.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
  have hfrac : (p : ℚ) / q = x := by
    rw [show (p:ℚ) = (x.num:ℚ) by exact_mod_cast hnum]
    exact x.num_div_den
  have hq : 0 < (q:ℚ) := by exact_mod_cast x.den_pos
  have hpq : p < q := by exact_mod_cast (div_lt_one₀ hq).mp (hfrac.trans_lt h1)
  have hval : (p : ℝ) / q = (x:ℝ) := by simpa using congrArg (fun z : ℚ => (z : ℝ)) hfrac
  rw [← hval]; exact certified_fraction p q hpq

end E571
