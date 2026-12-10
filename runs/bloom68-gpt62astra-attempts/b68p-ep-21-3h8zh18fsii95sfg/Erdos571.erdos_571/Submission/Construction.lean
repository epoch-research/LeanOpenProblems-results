import Submission.Negligible
import Submission.Bank
import Submission.Link
import Submission.Regular
import Submission.Transform
import Submission.Coherence
import Submission.Zero

/-! # Generating exponents by two short spokes and subdivided bodies

In the transformation with `h` new interior vertices per edge, the excess
exponent (the power of `n` in the average degree) changes from `x` to
`1 / (h + 2 - x)`. This works for *every* choice of the root power. -/

namespace TurEx
open SimpleGraph

theorem Seed.transf_upper {T : Seed} (hT : T.Nice) (h t : ℕ) (ht : 0<t)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (hu : (T.power t).Upper x) :
    ((T.transf h).power t).Upper (1 / ((h:ℝ) + 2 - x)) := by
  have hd : 1 < (h:ℝ) + 2 - x := by linarith [Nat.cast_nonneg (α := ℝ) h]
  apply regular_upper _ _ (one_div_pos.mpr (by linarith)) ((div_lt_one (by linarith)).mpr hd)
  intro K hK
  obtain ⟨D, B, hB, hbank⟩ := routing_or_bank heavy_routes (T.power t) h K hK
  obtain ⟨C, hC, hroutes⟩ := bank_routes (T.power t) h K B hK hB x hx hx'
    (Seed.power_coherent hT ht) hu
  refine ⟨D, C, hC, ?_⟩
  intro W _ _ G _ d hD hdeg hlarge
  rcases hbank W G d hD hdeg with hr | ⟨A, hok, hsize, hbnd⟩
  · exact Seed.transf_occ t h hr.some
  · obtain ⟨r⟩ := hroutes W G d hdeg hlarge A hok hsize hbnd
    exact Seed.transf_occ t h r

/-- Uniform family of upper-bound witnesses. The two counts in the seed also
encode the exponent needed for polynomial incidence lower bounds. -/
def Generated (x : ℝ) : Prop := ∃ T : Seed, T.Nice ∧ 0 < T.a ∧ T.a ≤ T.b ∧
  x = 1 - (T.a : ℝ) / T.b ∧ ∀ t : ℕ, 0 < t → (T.power t).Upper x

theorem generated_zero : Generated 0 := by
  obtain ⟨T, hn, ha, hb, hu⟩ := seed_zero
  refine ⟨T, hn, ha, hb.ge, ?_, hu⟩
  have ha' : (T.a : ℝ) ≠ 0 := by positivity
  simp [hb, ha']

theorem generated_step {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hg : Generated x) (h : ℕ) :
    Generated (1 / ((h:ℝ) + 2 - x)) := by
  obtain ⟨T, hn, ha, hab, he, hu⟩ := hg
  refine ⟨T.transf h, Seed.transf_nice hn h, ?_, ?_, ?_, fun t ht ↦
    Seed.transf_upper hn h t ht x hx hx' (hu t ht)⟩
  · rw [Seed.transf_a]; omega
  · rw [Seed.transf_a, Seed.transf_b, Nat.add_mul, Nat.one_mul]; omega
  · have h1 : (T.a:ℝ) > 0 := by exact_mod_cast ha
    have h2 : (T.b:ℝ) > 0 := by exact_mod_cast ha.trans_le hab
    have hh := Nat.cast_nonneg (α := ℝ) h
    have h3 : 0 < (h + 1 : ℝ) * T.b + T.a := by positivity
    rw [Seed.transf_a, Seed.transf_b, he]
    push_cast
    have eqDen : (h:ℝ)+2-(1-(T.a:ℝ)/T.b) = ((h+1)*T.b+T.a) / T.b := by
      field_simp
      ring
    rw [eqDen, one_div_div]
    field_simp [h3.ne']
    ring

end TurEx
