import Submission.ShortRouteUpper
import Submission.ShortBase
import Submission.ShortTemplatePower
import Submission.ShortTemplateConnected
import Submission.PowerLower
import Submission.FiniteWitness

/-! # All rational exponents from the short-pole construction

The induction invariant stores the *actual* private-vertex and edge counts.
This lets the lower bound for disjoint rooted powers be applied to the very
same template as the upper bound. The upper bound is needed individually at
every positive (fixed) power; its constant is not required to be uniform.
-/

namespace Erdos571.ShortRational

open ShortTemplate Filter SimpleGraph

/-- An exact-count template with a connected old pattern at each positive
power. Both colors must occur among privates so neither future pole is isolated. -/
def Witness (a b : ℕ) : Prop :=
  ∃ (r : ℕ) (T : SimpleGraph (Vtx r a)) (side : Vtx r a → Bool),
    0 < r ∧ T.Preconnected ∧ (∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) ∧
    Function.Surjective (fun v : Fin a => side (.inr v)) ∧
    (∀ u, ∃ v, T.Adj u v) ∧ (∀ x y : Fin r, ¬ T.Adj (.inl x) (.inl y)) ∧
    Nat.card T.edgeSet = b ∧ ∀ t : ℕ, 0 < t →
      Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n (rootedPower T t) : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))

/-- Root the length-two path at an endpoint. -/
theorem base : Witness 2 2 := by
  refine ⟨1, ShortBase.T, ShortBase.side, by decide, (connected_starGraph _).preconnected,
    ShortBase.side_proper, ShortBase.side_private_surjective, ShortBase.noIsolates,
    ShortBase.noRootEdges, ShortBase.edgeCard, ?_⟩
  intro t _
  simpa only [show 2 - ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    using ShortBase.power_upper_linear t

private theorem gap_exp {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (2 : ℝ) - (a : ℝ) / b = 1 + ((b - a : ℕ) : ℝ) / b := by
  rw [Nat.cast_sub hab]
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast (ha.trans_le hab).ne'
  field_simp [hb]
  ring

/-- Long edge chains and short direct spokes implement every positive digit `L`.
On the old power the route supplies spokes at every branch; we retain just those
at old private vertices, as prescribed by `normGraph`. -/
theorem digit_closed : Reduction.NCDigitClosed Witness := by
  intro a b L ha hab hL hW
  obtain ⟨r, T, side, hr, hpre, hs, hp, hi, hroot, he, upper⟩ := hW
  have hnum : newA T L = a + (L - 1) * b := by simp only [newA, he]
  have hab' : a + (L - 1) * b ≤ L * b + a := by
    rw [Nat.add_comm (L * b) a]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.sub_le _ _)) _
  have hβ₀ : 0 ≤ ((b - a : ℕ) : ℝ) / (b : ℝ) := by positivity
  have hb : 0 < (b : ℝ) := by exact_mod_cast ha.trans_le hab
  have hβ₁ : ((b - a : ℕ) : ℝ) / (b : ℝ) < 1 := by
    rw [div_lt_one hb, Nat.cast_sub hab]
    have : 0 < (a : ℝ) := by exact_mod_cast ha
    linarith
  have hexp : (2 : ℝ) - (newA T L : ℝ) / (L * b + a : ℕ) =
      1 + 1 / ((L : ℝ) + 1 - ((b - a : ℕ) : ℝ) / b) := by
    rw [hnum, gap_exp (by omega) hab', Reduction.nc_digit_increment ha hab hL]
  rw [← hnum]
  refine ⟨r + 2, normGraph T L side, liftedSide T L side, by omega,
    normGraph_preconnected T L side hL hs hpre hp, liftedSide_proper T L side hs,
    liftedSide_private_surjective T L side hL hp, normGraph_noIsolates T L side hL hs hi hp,
    normGraph_noRootEdges T L side hroot, (normGraph_edgeCard T L side hs).trans (by rw [he]), ?_⟩
  intro t ht
  rw [hexp]
  have hu := upper t ht
  rw [gap_exp ha hab] at hu
  exact shortRouteUpper (rootedPower T t) (fun x => side (rootedPowerFold T t x))
    (rootedPower_preconnected T t hpre hr ht) (fun ⦃_ _⦄ huv => hs ((rootedPowerFold T t).map_adj huv))
    L hL hβ₀ hβ₁ hu (rootedPower (normGraph T L side) t)
    (fun G hroute => hroute.map (rootedPowerCopy T L side hs hroot hL))

/-- Each required exponent now has one *single* finite bipartite witness.
The chosen number of petals is fixed before `n` tends to infinity. -/
theorem rational_witness (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  obtain ⟨a, b, ha, hab, ⟨r, T, side, _, _, hs, _, hnon, hr, he, hu⟩, hα⟩ :=
    Reduction.of_nc_digits_two base digit_closed α h₁ h₂
  obtain ⟨t₀, hlow⟩ := rootedPower_lower_isBigO T ha hab he.ge hr hnon
  have hbip : T.IsBipartite := ⟨fun x => finTwoEquiv.symm (side x), fun huv =>
    finTwoEquiv.symm.injective.ne (hs huv)⟩
  apply fin_witness (rootedPower T (t₀+1)) (rootedPower_isBipartite hbip _)
  rw [hα]
  exact ⟨hu _ (Nat.succ_pos _), hlow _ (Nat.le_succ _)⟩

end Erdos571.ShortRational
