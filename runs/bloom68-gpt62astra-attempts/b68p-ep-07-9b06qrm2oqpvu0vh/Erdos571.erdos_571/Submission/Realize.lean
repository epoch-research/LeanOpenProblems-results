import Submission.Iteration
import Submission.UpperEx
import Submission.PowerLower
import Submission.Endpoint

/-! # Singleton realizations

For the rational excess `α-1`, the iteration gives one colored pattern with counts
`a,b` and the upper estimate for all its powers. Choose a sufficiently large *fixed*
power of this same pattern for the lower estimate, then number its vertices.
-/

namespace Apex571
open Filter SimpleGraph Power571

theorem realize (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  rcases eq_or_lt_of_le h₁ with he | hpos
  · rw [← he]; exact Turan571Endpoint.at_one
  let x := α-1
  have hx : 0 < x := by dsimp [x]; linarith
  have hx₁ : x < 1 := by dsimp [x]; linarith
  let p := x.num.toNat
  let q := x.den
  have hn : 0 < x.num := Rat.num_pos.mpr hx
  have hp : 0 < p := by dsimp [p]; omega
  have hq : 0 < (q : ℚ) := by exact_mod_cast x.den_pos
  have hrat : (p : ℚ)/q = x := by
    rw [show (p : ℚ) = (x.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hn.le]
    exact Rat.num_div_den x
  have hpq : p < q := by rw [← hrat, div_lt_one hq] at hx₁; exact_mod_cast hx₁
  have har : (α : ℝ) = 1 + (p : ℝ) / q := by
    have H : α = 1 + (p : ℚ)/q := by rw [hrat]; dsimp [x]; ring
    simpa only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_natCast] using
      congrArg (fun v : ℚ => (v : ℝ)) H
  obtain ⟨r,a,b,P,co,ha,hab,hden,hupper⟩ := witness_ratio q p hpq
  have hbR : 0 < (b : ℝ) := by exact_mod_cast ha.trans_le hab
  have heR : (α : ℝ) = 2 - (a : ℝ)/b := by rw [har,hden]; ring
  have hablt : a < b := by
    apply lt_of_le_of_ne hab
    rintro rfl
    have hz := div_pos (by exact_mod_cast hp : 0 < (p : ℝ))
      (by exact_mod_cast x.den_pos : 0 < (q : ℝ))
    rw [div_self hbR.ne', sub_self] at hden
    linarith
  obtain ⟨t,ht,hlo⟩ := P.lower ha hablt
  have lower := hlo t le_rfl
  have upper := co.upper_ex t _ (hupper t ht)
  let e := Fintype.equivFin (PowerV r a t)
  let f := Iso.map e (P.power t)
  refine ⟨_, (P.power t).map e, (co.power_bipartite t).of_hom f.symm.toHom, ?_⟩
  simp only [← extremalNumber_congr_right f]
  constructor
  · simpa only [← har] using upper
  · simpa only [← heR] using lower

end Apex571
