import Submission.Transfer
import Submission.PowerRelation
import Submission.PowerAvoid
import Submission.PowerLower
import Submission.Assemble

/-! # Realizing rational excesses by powers of finite seeds

For a seed with `a` private vertices and `b` edges, the polynomial lower
bound has excess `1 - a / b` over the linear exponent.  The seed step with
`s` internal vertices per subdivided edge sends `a,b` to `a+s*b,(s+1)*b+a`.
The resulting excess is exactly `1 / (s+2-d)` for the old excess `d`.
The path-counting transfer gives the upper estimate at this *same* excess.

To generate `p/q` with `0 < p < q`, write `m = ⌈q/p⌉` and use the step with
`s = m-2` on `(m*p-q)/p`.  The denominator drops from `q` to `p` in the
inverse recursion, including when the new numerator is zero.
-/

namespace E571

private def Realizable (d : ℝ) : Prop :=
  ∃ P : Seed, 0 < Fintype.card P.I ∧ Lower.SizeOK P ∧
    d = 1 - (Fintype.card P.I : ℝ) / (Fintype.card P.E : ℝ) ∧
    ∀ t : ℕ, 0 < t → Upper (P.power t) d

private theorem realizable_zero : Realizable 0 := by
  refine ⟨edgeSeed, by simp, ?_, by simp, edgeSeed_upper⟩
  simp [Lower.SizeOK]

private theorem bounds_of_ratio (P : Seed) (ha : 0 < Fintype.card P.I) (hab : Lower.SizeOK P)
    {d : ℝ} (h : d = 1 - (Fintype.card P.I : ℝ) / (Fintype.card P.E : ℝ)) : 0 ≤ d ∧ d < 1 := by
  have hb : (0 : ℝ) < Fintype.card P.E := Nat.cast_pos.mpr (ha.trans_le hab)
  have hle : (Fintype.card P.I : ℝ) / Fintype.card P.E ≤ 1 :=
    (div_le_one hb).2 (Nat.cast_le.mpr hab)
  have hpos := div_pos (Nat.cast_pos (α := ℝ).mpr ha) hb
  constructor <;> linarith

private theorem realizable_step {d : ℝ} (h : Realizable d) (s : ℕ) :
    Realizable (1 / ((s : ℝ) + 2 - d)) := by
  obtain ⟨P, ha, hab, heq, hup⟩ := h
  obtain ⟨hd0, hd1⟩ := bounds_of_ratio P ha hab heq
  have hb := ha.trans_le hab
  let _ : Nonempty P.E := Fintype.card_pos_iff.mp hb
  refine ⟨stepSeed P s, ?_, ?_, ?_, fun t ht => step_upper P s t ht hd0 hd1 (hup t ht)⟩
  · rw [stepSeed_card_I]; omega
  · simp only [Lower.SizeOK, stepSeed_card_I, stepSeed_card_E, Nat.succ_mul]; omega
  · rw [stepSeed_card_I, stepSeed_card_E]
    push_cast
    let a : ℝ := Fintype.card P.I
    let b : ℝ := Fintype.card P.E
    change 1 / ((s : ℝ) + 2 - d) = 1 - (a + s*b) / ((s+1)*b+a)
    have hbr : 0 < b := Nat.cast_pos.mpr hb
    have har : 0 < a := Nat.cast_pos.mpr ha
    change d = 1 - a/b at heq
    have hmul : (1-d)*b = a := by rw [heq]; ring_nf; field_simp
    have ht : ((s : ℝ)+2-d)*b = ((s+1)*b+a) := by nlinarith only [hmul]
    have den₁ : ((s : ℝ) + 2 - d) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have den₂ : ((s : ℝ)+1)*b+a ≠ 0 := by positivity
    field_simp [den₁, den₂]
    nlinarith only [ht]

/-- Negative continued fraction recursion, without a coprimality hypothesis. -/
private theorem realizable_fraction (q : ℕ) : ∀ p : ℕ, p < q → Realizable ((p : ℝ) / q) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hpq
    by_cases hz : p = 0
    · simpa only [hz, Nat.cast_zero, zero_div] using realizable_zero
    have hp : 0 < p := Nat.pos_of_ne_zero hz
    let k := (q-1) / p
    let u := p-1 - ((q-1) % p)
    let s := k-1
    have hk : 0 < k := Nat.div_pos (by omega) hp
    have hu : u < p := by dsimp only [u]; omega
    have hrem := Nat.mod_lt (q-1) hp
    have hqdecomp : (q-1)%p + k*p = q-1 := by
      simpa only [k, Nat.mul_comm p] using Nat.mod_add_div (q-1) p
    have hquot : (s+2)*p = q+u := by
      rw [show s+2 = k+1 by dsimp only [s]; omega, Nat.succ_mul]
      dsimp only [u]; omega
    have hquot' : ((s : ℝ)+2)*p = (q:ℝ)+u := by exact_mod_cast hquot
    have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
    have hstep : (s : ℝ)+2-(u:ℝ)/p = (q:ℝ)/p := by
      apply (eq_div_iff hp'.ne').2
      rw [sub_mul, div_mul_cancel₀ _ hp'.ne', hquot']; ring
    simpa only [hstep, one_div_div] using realizable_step (ih p hpq u hu) s

/-- Combine the two bounds at one fixed power. -/
private theorem realize {α : ℚ} {d : ℝ} (had : (α : ℝ) = 1+d) (h : Realizable d) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨P, ha, hab, heq, hup⟩ := h
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp ha
  obtain ⟨R, hR, works⟩ := Lower.exists_power_relation P hab i₀
  obtain ⟨T, B, hT, hav⟩ := Lower.avoid_of_relation P hab i₀ R hR works
  have lo := Lower.lower_of_avoid P hab (ha.trans_le hab) T B hav
  have e : 2 - (Fintype.card P.I : ℝ) / Fintype.card P.E = 1+d := by linarith
  rw [e] at lo
  exact witness_of_bounds (P.power T) had (bounds_of_ratio P ha hab heq).1 (hup T hT) lo

theorem rational_exponents (α : ℚ) (h1 : 1 ≤ α) (h2 : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  let x := α-1
  have hx0 : 0 ≤ x := sub_nonneg.mpr h1
  have hx1 : x < 1 := by dsimp only [x]; linarith
  have hnum : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx0)
  have hfrac : ((x.num.toNat : ℕ) : ℝ) / x.den = (x : ℝ) := by rw [hnum, Rat.cast_def]
  have hpq : x.num.toNat < x.den := by
    have hc : (x : ℝ) < 1 := by exact_mod_cast hx1
    rw [← hfrac] at hc
    exact_mod_cast (div_lt_one (Nat.cast_pos (α := ℝ).mpr x.den_pos)).mp hc
  apply realize (d := (x : ℝ)) (by dsimp [x]; push_cast; ring)
  rw [← hfrac]
  exact realizable_fraction x.den x.num.toNat hpq

end E571
