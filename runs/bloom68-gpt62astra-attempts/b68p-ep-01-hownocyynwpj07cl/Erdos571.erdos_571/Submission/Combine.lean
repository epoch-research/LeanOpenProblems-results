import Submission.Seed
import Submission.RootStep
import Submission.Regularize
import Submission.PathCounts
import Submission.Farm
import Submission.Broom
import Submission.Heavy
import Submission.Light
import Submission.Projection
import Submission.Eliminate
import Submission.Grid
import Submission.Lower
import Submission.Sizes

/-!
# Combining the construction

For a scheme with `a` nonroots and `b` edges, the degree exponent is `x = 1-a/b`.
Replacing each edge by a path with `m` internal vertices and adding the two (active)
rooted apices sends this exponent to `1/(m+2-x)`. The upper bound holds for every
fixed power of the new scheme; the algebraic lower bound selects one such power.
Negative continued fraction descent from `p/q` to a fraction with numerator less
than `p` proves that these operations, starting at zero, reach every rational in `[0,1)`.
-/

open SimpleGraph Filter Asymptotics
namespace Erdos571.Work

private def Realizable (x : ℝ) : Prop := ∃ F : Rooted,
  0 < a F ∧ a F ≤ b F ∧ 1 - (a F : ℝ) / b F = x ∧ GoodPowers F ∧
    ∀ t, 0 < t → Upper (powScheme F t).graph x

private theorem realizable_zero : Realizable 0 := by
  obtain ⟨F, ha, hb, hf, hu⟩ := seed
  exact ⟨F, by omega, by omega, by simp [ha, hb], hf, hu⟩

private theorem realizable_step {x : ℝ} (h : Realizable x) (m : ℕ) :
    Realizable (1 / ((m : ℝ)+2-x)) := by
  obtain ⟨F, ha, hab, hratio, hgood, hup⟩ := h
  have ha' : (0 : ℝ) < a F := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b F := by exact_mod_cast ha.trans_le hab
  have hfrac : (a F : ℝ) / b F ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hab)
  have hx : 0 ≤ x := by linarith
  have hX : x < 1 := by linarith [div_pos ha' hb']
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hden : 1 < (m : ℝ)+2-x := by linarith
  have hy : 0 < 1 / ((m : ℝ)+2-x) := by positivity
  have hY : 1 / ((m : ℝ)+2-x) < 1 := (div_lt_one (by linarith)).2 hden
  obtain ⟨D, haD, hbD, hgoodD, hsub⟩ := rootStep F m ha hgood
  have haD' : 0 < a D := by omega
  have hleD : a D ≤ b D := by rw [haD, hbD, Nat.add_mul]; omega
  have hbD' : (0 : ℝ) < b D := by exact_mod_cast haD'.trans_le hleD
  refine ⟨D, haD', hleD, ?_, hgoodD, ?_⟩
  · apply (eq_div_iff (show (m : ℝ)+2-x ≠ 0 by linarith)).2
    rw [← hratio]
    field_simp [hb'.ne', hbD'.ne']
    rw [haD, hbD]
    push_cast
    ring
  · intro t ht
    have proj := projection (light pathCounts (heavy (farm pathCounts) (broom pathCounts)))
    have reg := proj (powScheme F t) m hx hX (hgood t ht) (hup t ht)
    obtain ⟨C, hC, hUpper⟩ := regularization _ hy hY reg
    refine ⟨C, hC, fun n => ?_⟩
    have hmono := (hsub t ht).extremalNumber_le (n := n)
    exact le_trans (by exact_mod_cast hmono) (hUpper n)

/-- The reduction uses `m+2 = ceil(q/p)` and previous numerator `(m+2)*p-q`. -/
private theorem realizable_frac (p q : ℕ) (hpq : p < q) : Realizable ((p : ℝ)/q) := by
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases h0 : p = 0
    · simpa [h0] using realizable_zero
    have hp : 0 < p := Nat.pos_of_ne_zero h0
    let m := (q-1)/p-1
    let r := (p-1)-(q-1)%p
    have hv : 0 < (q-1)/p := Nat.div_pos (by omega) hp
    have hm : m + 1 = (q-1)/p := by dsimp [m]; omega
    have hrem := Nat.mod_lt (q-1) hp
    have hr : r < p := by dsimp [r]; omega
    have heq : (m+2)*p = q+r := calc
      (m+2)*p = ((q-1)/p)*p + p := by rw [show m+2 = (m+1)+1 by omega, hm, Nat.add_mul, Nat.one_mul]
      _ = q+r := by have := Nat.div_add_mod' (q-1) p; dsimp [r]; omega
    have heq' : ((m : ℝ)+2)*p = q+r := by exact_mod_cast heq
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hd : (m : ℝ)+2-(r : ℝ)/p = (q : ℝ)/p := by
      field_simp [hp'.ne']; linarith
    simpa only [hd, one_div, inv_div] using realizable_step (ih r hr p hr) m

private theorem Scheme.bipartite (J : Scheme) : J.graph.IsBipartite := by
  refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (J.side v)) ?_⟩
  rintro u v ⟨e, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ heq <;>
    simpa [J.src_side,J.dst_side] using finTwoEquiv.symm.injective heq

theorem rational_rate (α : ℚ) (hα : 1 ≤ α) (hα' : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  let r := α-1
  let p := r.num.toNat
  let q := r.den
  have hnon : 0 ≤ r := sub_nonneg.mpr hα
  have hn : (p : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hnon)
  have hrat : (p : ℚ)/q = r := by
    rw [← r.num_div_den, ← hn]; push_cast; rfl
  have hq : (0 : ℚ) < q := by exact_mod_cast r.den_pos
  have hpq : p < q := by
    have hh : (p : ℚ)/q < 1 := by rw [hrat]; dsimp [r]; linarith
    exact_mod_cast (div_lt_one hq).mp hh
  have hreal : (p : ℝ)/q = (α : ℝ)-1 := by
    simpa only [r, Rat.cast_div, Rat.cast_natCast, Rat.cast_sub, Rat.cast_one] using
      congrArg (fun z : ℚ => (z : ℝ)) hrat
  obtain ⟨F, ha, hab, heq, hgood, hupper⟩ := realizable_frac p q hpq
  obtain ⟨t, ht, k₀, hk⟩ := lowerFinite elimination grid interpolation F ha hab hgood
  let J := powScheme F t
  have hpow : 2 - (a F : ℝ)/b F = (α : ℝ) := by linarith
  have hlo := all_sizes J.graph (a F) (b F) ha hab k₀ hk
  rw [hpow] at hlo
  obtain ⟨C, _, hu⟩ := hupper t ht
  have hpow' : 1 + (p : ℝ)/q = (α : ℝ) := by linarith
  rw [hpow'] at hu
  refine ⟨Fintype.card J.V, J.graph.overFin rfl,
    Colorable.of_hom (J.graph.overFinIso rfl).symm.toHom J.bipartite, ?_⟩
  simp_rw [← extremalNumber_congr_right (J.graph.overFinIso rfl)]
  refine ⟨isBigO_iff.mpr ⟨C, Eventually.of_forall fun n => ?_⟩, hlo⟩
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hu n

end Erdos571.Work
